"""The sharp multi-start bound for Y and its sequential prefixes."""
from probes import square,words,alphabet


def block(k,t=0):
    assert k>=1 and t>=0
    h=''.join(chr(0x400+i) for i in range(t))
    L,D=square(h,'b','c')
    # Local 'a' in the note is the private marker '!'.
    small={'':[0],'!':[1],'b':[1],'!b':[1],'!c':[2],
           'bc':[2],'!bc':[2],'!cb':[2],'bc!':[2]}
    pair={'':[0,1],'!':[2,3],'b':[2,3],'!b':[4,2],'!c':[0,4],
          'bc':[0,4],'!bc':[2,0],'!cb':[2,0],'bc!':[2,3]}
    z={h[:j]:list(range(j*k,(j+1)*k)) for j in range(t)}
    for w in pair:
        z[h+w]=[k*t+5*i+q for i,table in enumerate([pair]*(k//2)+[small]*(k%2))
                for q in table[w]]
    assert set(z)==L
    G,U={},{}
    E=set(alphabet(L))
    for w,row in z.items():
        assert len(set(row))==len(row)==k
        for j,q in enumerate(row):
            for e in E-set(w):
                assert G.setdefault((e,q),w+e in L)==(w+e in L)
                if w+e in L:
                    assert U.setdefault((e,q),z[w+e][j])==z[w+e][j]
    for w,a,b in D:assert z[w+a+b]==z[w+b+a]
    assert set().union(*map(set,z.values()))==set(range(k*t+(5*k+1)//2))
    return z
