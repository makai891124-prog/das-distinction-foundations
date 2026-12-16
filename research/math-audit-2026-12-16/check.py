"""Exact scalarized and two-key probes for LLMEmergenceMatrix."""
from fractions import Fraction as F
from itertools import product

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

pairs=list(product(range(-1,2),repeat=2))
checked=0
for s,k,q,v,lam,b in product(pairs,pairs,pairs,range(-1,2),range(1,4),range(-1,5)):
    e=v-dot(s,k)
    t=[F(lam*x+b*e*y,lam) for x,y in zip(s,k)]
    assert v-dot(t,k)==(1-F(b,lam)*dot(k,k))*e
    assert dot(t,q)-dot(s,q)==F(b,lam)*e*dot(k,q)
    checked+=1
assert 1-3*1==-2
# Initial state predicts the old key correctly. New key unit, old/new inner product 3/5.
g=F(9,25)
a=1/(1+g)
loss=lambda u:(1-u)**2+g*u*u
assert (a,loss(a),loss(1))==(F(25,34),F(9,34),g)
for t in range(-30,50):
    u=F(t,20)
    assert loss(u)-loss(a)==(1+g)*(u-a)**2
p=F(3,4)
assert p**4==F(81,256)<p
# Noisy score supports monotone acceptance despite falling latent value.
truth=[5,4,3]
observed=[5,6,7]
assert observed==sorted(observed) and truth[-1]<truth[0]
print("identity cases",checked,"optimal step",a,"loss",loss(a),"full-write loss",loss(1))
