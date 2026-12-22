"""Explicit display breaks and diagrams for the IEEE two-column edition."""
import re


# Require every selected display to occur once. Most just need a comma break.
SPLIT={
    'attainment':[],
    'main':[],
    'wires':[r'b=\lim_h M_h/h',r't(G)=\min_{\cov}',r'b(F)=q\left(1+',
             r'M(A)=2^{1+d}'],
    'memory':[r'r(AB)=r(A)r(B)'],
    'records':[r'K=|\operatorname{im}z|',r'u\ge\max(p,\lceil f/2'],
    'spectrum':[r'b(A)=\inf_k M_k(A)',r'M(T(C_5)^n)^{1/n}',r'B\le\EE B_{\rm child}+\log_2(du/k)'],
    'contexts':[r'b=\lim_k M_k/k',r'\lim_n\frac1n\log_2 M(C_n)'],
    'surplus':[r'b(A)=\lim_k M_k(A)',r'\lim_n\frac{M(AJ_n)}',
               r'|\mathrm{Events}(B_s)|',r'M(B)=2^p s^2+1'],
}
WRAP={
 'wires':{
    r'\frac{M(F)+q}':r"""
 \frac{M(F)+q}{2}\le b(F)=\iota(F)=q\beta \\
 {}\le\phi(F)\le\strict(F)\le M(F).""",
    r'q\ \ge\ \max_\pi':r"""
 q\ \ge\ \max_\pi
 \frac{\sum_{a,b}\pi_{a,b}ab}
      {\max\{\sum_{a,b}\pi_{a,b}a,\sum_{a,b}\pi_{a,b}b\}},\\
 \pi\text{ a probability vector on }\pts_0 .""",
    r'M_h=I_h=q\left[h+':r"""
 M_h=I_h=q(h+L_h),\\
 L_h=\min_{\substack{0\le r\le h\\r\in\mathbb Z}}
          \max\{(m-1)r,(n-1)(h-r)\}.""",
    r'1+\lambda\max\left\{0,1-\delta-':r"""
 1+\lambda\max\left\{0,1-\delta-
         h_*\left(\frac{\lambda}{d\,\ell(\delta)}\right)\right\}\\
 \le f_d(\lambda)\le 1+\min(d,\lambda).""",
 },
 'records':{
    r'E=V_\eps,\quad D=V_d,':r"""
 E=V_\eps,\quad D=V_d,\quad F=V_{cab}=V_{cba},\\
 U=K_{\rm set}\setminus(E\cup D),""",
    r'nd_*\ell(b)\le I':r"""
 nd_*\ell(b)\le I(J;D_*\mid V')\\
 {}\le I(J;Q',E\mid V')\le n(s+x_j+h(e)).""",
 },
 'spectrum':{
    r'F\preceq_* G \quad':r"""
 F\preceq_* G \quad\Longleftrightarrow\quad
 M_k(FC)\le M_k(GC)\\
 \text{for every object }C\text{ and every } k\ge1.""",
 },
 'contexts':{
    r'F\preceq G \quad':r"""
 F\preceq G \quad\Longleftrightarrow\quad M(FC)\le M(GC)\\
 \text{for every single-start background }C .""",
    r's_a(x)=s_a^0+\delta_a':r"""
 s_a(x)=s_a^0+\delta_a(x),\\
 v_{ab}(x)=v_{ab}^0+\delta_a(x)s_b^0\\
 {}+[b\text{ precedes }a\text{ in }x]\quad\bmod 3.""",
 },
 'surplus':{
    '\\begin{aligned}\n E&=':r"""
 E=[\eps],\quad R=[o],\quad G=[g],\quad A_i=[g v_i],\\
 B_0=G,\qquad B_{j+1}=[g a_j]\ (j<l-1),\\
 T_j=[o a_j],\qquad U_{ij}=[g v_i a_j]\ (i\ne j).""",
    r'v_{ab}(x)=v_{ab}^0+\delta_a':r"""
 v_{ab}(x)=v_{ab}^0+\delta_a(x)s_b^0\\
 {}+[b\text{ before }a\text{ in }x,\ a,b\in S(x)]\pmod3.""",
    r'(j,\alpha_0,\alpha_1),':r"""
 (j,\alpha_0,\alpha_1),\quad 1\le j\le p,\\
 \alpha_0,\alpha_1\text{ local names, possibly equal}.""",
 },
}


def custom(name,body):
    targets={s:None for s in SPLIT[name]}
    targets.update(WRAP.get(name,{}))
    seen=set()
    def display(m):
        s=m[1].strip()
        key=next((k for k in targets if s.startswith(k)),None)
        if key is None:return m[0]
        assert key not in seen,key
        seen.add(key)
        t=targets[key]
        if t is None:
            assert r'\qquad' in s
            t=s.replace(r'\qquad',r'\\')
        return '\\[\n\\begin{gathered}\n '+t.strip()+'\n\\end{gathered}\n\\]'
    body=re.sub(r'\\\[(.*?)\\\]',display,body,flags=re.S)
    assert not (targets.keys()-seen),(name,targets.keys()-seen)
    if name=='spectrum':
        body=body.replace(r'= n\log(1+\tau)+p\sum_i d_i',
                          r'\nonumber\\'+'\n &= '+r'n\log(1+\tau)+p\sum_i d_i')
    return final_columns(name,references(name,body))

def references(name,body):
    changes={
        'attainment':{'the eight sets above':r'the eight sets in Fig.~\ref{figure:attainment5}'},
        'main':{'on the previous page':'in Section IX',
                'The declarations below':r'The declarations in Table~\ref{table:main1}'},
        'records':{'the table on the next page':'the implementation in Section IV',
                   'on the preceding page':'in Section III',
                   'by the case split on page 4':'by the case split in Section IV'},
        'memory':{'on page 1':'in Section I'},
        'contexts':{'of the table below':r'of Table~\ref{table:contexts8}'},
        'wires':{'on the next page':'in Section XVII',
                 'The table below':r'Table~\ref{table:wires9}'},
    }
    for old,new in changes.get(name,{}).items():
        assert old in body,old
        body=body.replace(old,new)
    if name in ('records','contexts'):
        # Keep the short inline relations in the sentence that introduces them.
        inline=('r\\ge p(1-h','k\\ge(e+p)','a_{n+1}\\ge','K_w(SH)=',
                'K_1=2^r3^s',r'\frac{M(AC)}',r'q_i(r)_j=',r'a=x_{ti}',
                r'U(x)=V(y)',r'T(z)=U(z)',r'M(A^2)=16',r'z_{r,t}(x)=',
                r'(1-p/c)',r'M_k=I_k=\chi_k(G)',r'\liminf_n n')
        def small(m):
            if not m[1].strip().startswith(inline):return m[0]
            return ' $'+m[1].strip().replace(r'\qquad',r'\quad')+'$'
        body=re.sub(r'\n\\\[(.*?)\\\]',small,body,flags=re.S)
    return body


def draw_text(data,caption,prefix):
    before,after=data.split(prefix)
    desc=after.split(') {',1)[1].split('};',1)[0]
    return before+r'\end{tikzpicture}',caption+' '+desc.replace(r'\\',' ')


def artwork(name,i,data,caption):
    if (name,i)==('main',1):
        data=data.replace(r'.35\linewidth',r'.34\linewidth').replace(
            r'.60\linewidth',r'.63\linewidth')
    if (name,i)==('surplus',6):
        data=data.replace(r'@{}ll@{}',r'@{}p{.39\linewidth}p{.57\linewidth}@{}')
    if name=='wires':
        if i==0:
            data=data.replace('x=.98cm','x=.63cm').replace(
                r'xshift=\origin cm',r'xshift={.63*\origin cm}')
        if i==1:data=data.replace('x=1.14cm','x=.77cm').replace('inner sep=4pt','inner sep=3pt')
        if i==3:data=data.replace('x=1.15cm','x=.87cm')
        if i==5:
            data,extra=data.split(r'\node[align=left,text width=5.9cm,anchor=west]')
            caption+=' '+extra.split('\n',1)[1].split('};',1)[0].strip()[1:]
            data=data+r'\end{tikzpicture}'
        if i==10:data=data.replace('x=3.1cm','x=2.56cm')
        if i in (0,1,3,10):data=data.replace(r'font=\small',r'font=\footnotesize')

    pair=(name,i)
    if pair==('memory',0):
        data,caption=draw_text(data,caption,r'\node[anchor=west,align=left,text width=6.1cm]')
    if pair==('contexts',0):
        data,caption=draw_text(data,caption,r'\node[anchor=west,align=left,text width=6.7cm]')
    if pair==('spectrum',0):
        data,caption=draw_text(data,caption,r'\node[anchor=west,align=left,text width=9cm]')
    if pair==('spectrum',2):
        data=data.replace('x=1cm,y=1cm','x=.73cm,y=1cm').replace('inner sep=5pt','inner sep=3pt')
        data=data.replace(r'font=\small',r'font=\footnotesize')
    if pair==('spectrum',5):data=data.replace('x=8.4cm','x=6.1cm')
    if pair==('records',2):
        data=data.replace('x=.56cm,y=.71cm','x=.338cm,y=.57cm')
    if pair==('records',5):
        data,caption=draw_text(data,caption,r'\node[align=left,ink]')
    if pair in [('surplus',6),('main',1)]:
        data=data.replace(r'p{.',r'>{\raggedright\arraybackslash}p{.')
    return data,caption

def final_columns(name,body):
    begin={
        'attainment':'The projections of any legal history are accepted.',
        'main':'The context theorem formalizes',
        'surplus':'The twenty-event example uses',
        'wires':r'\section{What remains open}',
    }
    if name in begin:
        key=begin[name]
        assert body.count(key)==1,key
        body=body.replace(key,'\\balance\n'+key)
    if name=='records':
        body=(r'\setlength{\intextsep}{7pt plus 2pt minus 2pt}'+'\n'+
              r'\setlength{\textfloatsep}{10pt plus 2pt minus 2pt}'+'\n'+body)
    return body
