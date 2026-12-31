"""A zero-delay, one-event transition relation. Not an asynchronous pulse
catcher. Use the registered state from the prior accepted event as input.
No implicit arbitration or verification of environment legality.
"""
from payload import *
from tempfile import TemporaryDirectory
import subprocess,shutil,os

def name(n,t):return f'gather{n}_{t}'
def top(n,t,i):
    m=name(n,t)
    net=bank(n,t,i)
    need(len(net)==n)
    full=code(net,(1<<n)-1)
    eq=[]
    for j,(tag,mask)in enumerate(net):
        op='^'if tag=='x'else'|'
        eq.append(f"  assign step[{j}] = q[{j}] {op} (| (arrive & {n}'d{mask}));")
    # Under one-hot-or-none arrivals, reducing OR and XOR of the active
    # writers give the same event indication for that bit.
    return f'''module {m} #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [{n-1}:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [{n-1}:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [{n-1}:0] step;
{chr(10).join(eq)}
  assign valid = !sent && (q == {n}'d{full});
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == {n}'d{full});
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[{i}] ? payload : data);
endmodule
'''
def models():
    a=['''// Generated from the verified receive-before-barrier fragment by steps.py.
// This is a single event relation, NOT a pulse catcher or a delay model.
// Legal input: fresh ONE-HOT arrival; idle; take while valid; or common
// return after take. Each action occupies its own step. Caller holds state.
// Initially q, data and sent are zero. Payload is sampled on the selected input.
''']
    for n in (2,6,9):
        g=read(n);r=extract(g)
        for tag in prices(n):a.append(top(n,tag,r['selected']))
    return '\n'.join(a).encode('ascii')
def bench(n,t,bits,clear):
    sel=extract(read(n))['selected']
    net=bank(n,t,sel);q=1<<bits
    full=(1<<n)-1
    # Reference cut table, independently of the transition circuit.
    words=[code(net,s)for s in range(full+1)]
    table='\n'.join(f"    ref_q[{s}] = {n}'d{w};"for s,w in enumerate(words))
    return f'''module bench;
  localparam N={n}, W={bits}, MAX={full};
  reg [N-1:0] ref_q[0:MAX];
  reg [N-1:0] q, arrive;
  reg [W-1:0] data, payload;
  reg sent, take, reset_round;
  wire [N-1:0] next_q;
  wire [W-1:0] next_data, result;
  wire next_sent, valid, fire;
  integer s, i, u, z, total;
  {name(n,t)} #(.W(W),.CLEAR_ON_TAKE({clear})) dut(.*);
  task automatic check;
    input ok;
    begin
      if (ok !== 1'b1) $fatal(1,"mismatch s=%d i=%d u=%d z=%d q=%d",s,i,u,z,q);
      total=total+1;
    end
  endtask
  initial begin
{table}
    total=0;
    for (u=0;u<{q};u=u+1) begin
      for (s=0;s<=MAX;s=s+1) begin
        q=ref_q[s]; sent=0; take=0; reset_round=0; arrive=0;
        data = (s & (1 << {sel})) ? u : 0;
        payload=~u;
        #1;
        check(next_q==q && !next_sent && next_data==data && !fire &&
              valid==(s==MAX) && (!valid || result==u));
        for (i=0;i<N;i=i+1) if (!(s & (1 << i))) begin
          arrive=1 << i;
          z=s | arrive;
          payload=(i=={sel}) ? u : ~u;
          #1;
          check(next_q==ref_q[z] && !next_sent && !valid && fire==(z==MAX) &&
                next_data==((z & (1 << {sel})) ? u : 0));
        end
      end
      arrive=0; take=1; #1;
      check(valid && !fire && result==u && next_sent && next_q==q &&
            next_data==({clear} ? 0 : u));
      take=0; sent=1; data={clear} ? 0 : u; #1;
      check(!valid && !fire && next_sent && next_q==q && next_data==data);
      reset_round=1; #1;
      check(!valid && !fire && !next_sent && !next_q && !next_data);
    end
    $display("PASS %0d",total);
    $finish;
  end
endmodule
'''
RTL=HERE/'gather.steps.sv'
def run(widths=(1,2,8),sizes=(2,6,9)):
    need(RTL.read_bytes()==models())
    a=[]
    with TemporaryDirectory()as d:
        base=Path(d)
        # Using relative names in the child avoids narrow Win32 paths.
        (base/'g.sv').write_bytes(RTL.read_bytes())
        for n in sizes:
            for tag,bits,clear in product(prices(n),widths,range(2)):
                (base/'tb.sv').write_text(bench(n,tag,bits,clear),encoding='ascii',newline='\n')
                p=subprocess.run([os.getenv('IVERILOG','iverilog'),'-Wall','-g2012','-s','bench','-o','m','g.sv','tb.sv'],
                   cwd=base,capture_output=True,timeout=90)
                need(p.returncode==0 and not p.stderr,p.stderr[:300])
                p=subprocess.run([os.getenv('VVP','vvp'),'m'],cwd=base,capture_output=True,timeout=300)
                total=(1<<bits)*((1<<n)+(n<<(n-1))+3)
                need(p.returncode==0 and not p.stderr and p.stdout.splitlines()[0]==f'PASS {total}'.encode(),
                    n,tag,bits,clear,p.returncode,p.stdout[:300],p.stderr[:300])
                a.append([n,tag,bits,clear,total])
                print('PASS',a[-1],flush=True)
    return a
def fault():
    # Changing the selected channel, readiness test or sampling policy must fail.
    original=top(2,'pair',0)
    changes={'port':('arrive[0]','arrive[1]'),'held':('sent || take','sent'),
       'lamp':("q == 2'd2","q == 2'd3"),'new':('!sent && !valid','sent && !valid')}
    out={}
    with TemporaryDirectory()as d:
        base=Path(d)
        (base/'tb.sv').write_text(bench(2,'pair',1,0),encoding='ascii',newline='\n')
        for k,(old,new) in changes.items():
            z=original.replace(old,new)
            need(z!=original)
            (base/'g.sv').write_bytes(z.encode('ascii'))
            a=subprocess.run([os.getenv('IVERILOG','iverilog'),'-Wall','-g2012','-s','bench','-o','m','g.sv','tb.sv'],
                cwd=base,capture_output=True,timeout=60)
            need(a.returncode==0 and not a.stderr)
            a=subprocess.run([os.getenv('VVP','vvp'),'m'],cwd=base,capture_output=True,timeout=60)
            need(a.returncode!=0 and b'mismatch s='in a.stdout+a.stderr)
            out[k]='mismatch'
    return out
if __name__=='__main__':
    a=run()
    print(len(a),sum(z[-1]for z in a))
