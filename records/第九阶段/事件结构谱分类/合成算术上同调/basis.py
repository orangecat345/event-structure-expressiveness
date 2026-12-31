"""Replay the fixed-width hidden-work experiment from WaitMerge.
Only the callback knows the target late-registration sets.
All tests and all eliminations are over integers, with no rank tolerance.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import argparse, json, sys

def need(ok, msg):
    if not ok:raise ValueError(msg)

def bits(x):
    while x:
        i=x&-x;yield i;x^=i

def powers(x):
    y=x
    while True:
        yield y
        if not y:break
        y=(y-1)&x

def masks(n,d):
    for k in range(min(n,d)+1):
        for t in combinations(range(n),k):yield sum(1<<i for i in t)

def price(n,rows):
    d=[sum(bool(x>>j&1) for x in rows) for j in range(n)]
    a=rows.count(0);m=len(rows)
    p=n+m+a+sum(max(1,j) for j in d)
    return dict(degrees=d,empty=a,external=p,including_self=p+n+m+1)

class Plan:
    """Unimodular evaluation on a known distinct set of binary points.
    The row T evaluates to 1[T & x == 0] on x. Split on the highest
    remaining varying bit, using the same priority at every subtree.
    """
    def __init__(self,P):
        need(P,'no points')
        self.P=set(P)
        self.pivot=0
        if len(self.P)==1:
            self.B=(0,)
            return
        var=0
        f=next(iter(self.P))
        for x in self.P:var|=x^f
        i=1<<(var.bit_length()-1)
        self.pivot=i
        L={x for x in self.P if not x&i}
        R={x^i for x in self.P if x&i}
        self.left=L;self.right=R
        self.total=Plan(L|R)
        self.both=Plan(L&R) if L&R else None
        double=self.both.B if self.both else ()
        need(set(double)<=set(self.total.B),'non-monotone basis')
        self.B=self.total.B+tuple(t|i for t in double)
        need(len(self.B)==len(self.P),'different matrix sizes')

    def invert(self,y):
        # y[T] is the unsigned sum of the entries whose points avoid T.
        i=self.pivot
        if not i:return {next(iter(self.P)):y[0]}
        z=self.total.invert(y)
        a=self.left-self.right
        if self.both:
            sub={t:y[t|i]-sum(z[j] for j in a if not t&j) for t in self.both.B}
            one=self.both.invert(sub)
        else:one={}
        x={j:z[j] if j in a else one[j] for j in self.left}
        x.update({j|i:z[j]-one.get(j,0) for j in self.right})
        return x

def width(n,m,low,high):
    need(all(type(t) is int for t in (n,m,low,high)) and 0<=low<=high<=n and
         1<=n<=256 and 1<=m,'invalid n, m or rank interval')
    return min(n-low,high,m.bit_length())

def recover(n,m,low,high,read,order=None):
    """At most n successive batches. If n,m are known, no empty query."""
    k=width(n,m,low,high)
    order=list(range(n)) if order is None else list(order)
    need(len(order)==n and set(order)==set(range(n)),'coordinate order')
    rows={0:m}
    batches=[]
    seen=0;peak=0;calls=0
    for j,col in enumerate(order):
        i=1<<col
        remaining=n-j
        fixed0=set();fixed1=set()
        for p,v in rows.items():
            w=p.bit_count()
            need(not (p&~seen) and v>0 and w<=high and low<=w+remaining,'prefix count')
            if w==high:fixed0.add(p)
            if w+remaining==low:fixed1.add(p)
        need(not fixed0&fixed1,'incompatible ranks')
        live=set(rows)-fixed0-fixed1
        zero={p:rows[p] for p in fixed0}
        zero.update({p:0 for p in fixed1})
        trace=[]
        if live:
            inv=Plan(live)
            need(len(inv.B)==len(live),'support')
            y={}
            for t in inv.B:
                s=t|i
                need(not s&~(seen|i) and s.bit_count()<=k and
                     (1<<t.bit_count())<=len(live),'probe budget')
                w=read(s)
                need(type(w) is int,'inexact observation')
                trace.append([s,w])
                y[t]=w-n+s.bit_count()-sum(rows[p] for p in fixed0 if not t&p)
                peak=max(peak,s.bit_count())
            zero.update(inv.invert(y))
            need(all(y[t]==sum(zero[p] for p in live if not p&t) for t in inv.B),
                 'bad inverse')
        nxt={}
        for p,v in rows.items():
            a=zero[p]
            need(0<=a<=v,'inconsistent split')
            if a:nxt[p]=a
            if v-a:nxt[p|i]=v-a
        calls+=len(trace)
        batches.append(dict(bit=col,population=len(rows),split=len(live),probes=trace))
        rows=nxt;seen|=i
    out=sorted(p for p,v in rows.items() for _ in range(v))
    need(len(out)==m and all(low<=p.bit_count()<=high for p in out),'wrong final rank')
    need(len({s for b in batches for s,_ in b['probes']})==calls<=
         sum(min(len(rows),1<<j) for j in range(n)),'call budget')
    need(all(w==n-s.bit_count()+sum(not p&s for p in out)
             for b in batches for s,w in b['probes']),'inconsistent final replay')
    return dict(n=n,m=m,low=low,high=high,order=order,minimum=k,peak=peak,
                used=calls,distinct=len(rows),late=out,price=price(n,out),batches=batches)

def sample(n,rows,low=0,high=None,order=None):
    high=n if high is None else high
    need(all(type(x) is int and 0<=x<(1<<n) and low<=x.bit_count()<=high
             for x in rows),'simulator outside promise')
    def ask(s):return n-s.bit_count()+sum(not t&s for t in rows)
    v=recover(n,len(rows),low,high,ask,order)
    need(v['late']==sorted(rows),'target disagreement')
    return v
