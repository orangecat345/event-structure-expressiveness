from shapes import *
import plans
from itertools import product,permutations,combinations
from functools import lru_cache
from collections import Counter
L=plans.L
orders=list(L.boxes(3))
def cover(m):return all(m&v for v in orders)
def sets3():
    letters=list(permutations(range(4)))
    points=[tuple(k>>(2*i)&3 for i in range(3))for k in L.bits(plans.star(3))]
    return {sum(1<<(x[a]+4*y[b]+16*z[c])for a,b,c in points)for x,y,z in product(letters,repeat=3)}
def layouts(n):
    for s in (E/'matrices.txt').read_bytes().splitlines():
        if s.startswith(b'G ')and int(s.split()[1])==n:yield tuple(map(int,s.split()[2:]))
def sumset(k):return sum(1<<(x+4*y+16*z)for x,y,z in product(range(3),repeat=3)if (x+y+z)%3==k)
N=sumset(0)
S=plans.star(3)^N
Y=sumset(1)|(1<<63)
Z=sumset(2)|(1<<63)
def split(t,k):
    for parts in combinations(L.bits(t),k):
        x=L.indices(parts);yield x,t^x
