"""Finite exact tests of the rational PL amalgamation construction.
Run with Python 3; no dependencies. Not a substitute for proof or Lean.
"""
from fractions import Fraction as Q
from bisect import bisect_right
from random import Random
from dataclasses import dataclass

Z, O = Q(0), Q(1)

@dataclass(frozen=True)
class PL:
    knots: tuple
    def __post_init__(self):
        assert self.knots[0][0] == Z and self.knots[-1][0] == O
        assert all(Z <= y <= O for _,y in self.knots)
        assert all(a[0] < b[0] for a,b in zip(self.knots,self.knots[1:]))
    def __call__(self,t):
        xs=[x for x,_ in self.knots]
        i=min(bisect_right(xs,t)-1,len(xs)-2)
        (a,u),(b,v)=self.knots[i:i+2]
        return u+(v-u)*(t-a)/(b-a)
    def compose(self,inner):
        cuts={x for x,_ in inner.knots}
        for (a,u),(b,v) in zip(inner.knots,inner.knots[1:]):
            if u!=v:
                for x,_ in self.knots:
                    if min(u,v)<x<max(u,v):
                        cuts.add(a+(b-a)*(x-u)/(v-u))
        return PL(tuple((t,self(inner(t))) for t in sorted(cuts)))
    def equal(self,other):
        return all(self(x)==other(x) for x in {x for x,_ in self.knots+other.knots})
    def branch(self):
        for i,(a,u) in enumerate(self.knots):
            if u not in (Z,O): continue
            for j in range(i+1,len(self.knots)):
                b,v=self.knots[j]
                vals=[y for _,y in self.knots[i:j+1]]
                if (u==Z and v==O and all(x<y for x,y in zip(vals,vals[1:]))) or (u==O and v==Z and all(x>y for x,y in zip(vals,vals[1:]))):
                    return i,j
        raise ValueError('no full branch')
    def section(self):
        i,j=self.branch()
        return PL(tuple(sorted((y,x) for x,y in self.knots[i:j+1])))

def affine(a=Z,b=O):
    return PL(((Z,a),(O,b)))

def concat(pieces):
    n=len(pieces); knots=[]
    for i,p in enumerate(pieces):
        for t,y in p.knots:
            x=(Q(i)+t)/n
            if knots and x==knots[-1][0]:
                assert y==knots[-1][1]
            else: knots.append((x,y))
    return PL(tuple(knots))

ID=affine()

def amalgamate(f,g):
    sf,sg=f.section(),g.section()
    assert f.compose(sf).equal(ID)
    assert g.compose(sg).equal(ID)
    # A(t)=(t,sg(f(t))), B(t)=(sf(g(t)),t)
    a2=affine(O,sf(Z)); b1=affine(sg(Z),Z)
    A=sg.compose(f); B=sf.compose(g)
    u=concat((ID,a2,B.compose(b1),B))
    v=concat((A,A.compose(a2),b1,ID))
    assert f.compose(u).equal(g.compose(v))
    # explicit affine full branches on first and last quarters
    assert u(Z)==Z and u(Q(1,4))==O
    assert v(Q(3,4))==Z and v(O)==O
    assert u.branch() and v.branch()
    return u,v

def random_map(rng):
    n=rng.randrange(3,10)
    vals=[Q(rng.randrange(0,17),16) for _ in range(n+1)]
    # Add a full branch, in either orientation, with possible additional PL knots elsewhere.
    j=rng.randrange(n)
    vals[j:j+2]=[Z,O] if rng.randrange(2) else [O,Z]
    return PL(tuple((Q(i,n),v) for i,v in enumerate(vals)))

def scalar_normalization(r, M):
    # Select a crossing from a global minimum to a maximum, reversing if needed.
    A=min(y for _,y in r.knots); B=max(y for _,y in r.knots)
    assert A<B
    low=[x for x,y in r.knots if y==A]
    high=[x for x,y in r.knots if y==B]
    if low[0]>high[-1]:
        r=r.compose(affine(O,Z))
        low=[x for x,y in r.knots if y==A]
        high=[x for x,y in r.knots if y==B]
    v=next(x for x in high if x>low[0]); u=max(x for x in low if x<v)
    def extrema(a,b):
        return [r(a),r(b)]+[y for x,y in r.knots if a<x<b]
    cuts={0:u,M:v}; bands={}
    bound=B
    for i in range(M,0,-1):
        if i<M:
            bound=min(bands[i+1][0],min(extrema(cuts[i],v)))
        assert bound>A
        alpha=A+(bound-A)/3; beta=A+2*(bound-A)/3
        bands[i]=(alpha,beta)
        if i>1:
            t=(u+cuts[i])/2
            while max(extrema(u,t))>=alpha: t=(u+t)/2
            cuts[i-1]=t
    def H(t):
        return sum((max(Z,min(O,(t-a)/(b-a))) for a,b in bands.values()),Z)/M
    Hpl=PL(tuple((t,H(t)) for t in sorted({Z,O}|{x for p in bands.values() for x in p})))
    transformed=Hpl.compose(r.compose(affine(u,v)))
    ell=PL(tuple(((cuts[i]-u)/(v-u),Q(i,M)) for i in range(M+1)))
    assert transformed(Z)==Z and transformed(O)==O
    error=max(abs(transformed(t)-ell(t)) for t in {x for x,_ in transformed.knots+ell.knots})
    assert error<=Q(1,M)
    return error

def main():
    rng=Random(4401)
    cases=[ID,affine(O,Z),PL(((Z,Z),(Q(1,3),Q(1,4)),(Q(2,3),O),(O,Q(1,2)))),PL(((Z,Z),(Q(1,2),O),(O,Z)))]
    for f in cases:
        for g in cases: amalgamate(f,g)
    print('16 deterministic pairs passed (including decreasing and multi-knot branches).')
    for _ in range(250):
        f,g=random_map(rng),random_map(rng)
        u,v=amalgamate(f,g)
        # Check closure under composition and sections of the new maps.
        comp=f.compose(g)
        assert comp.compose(comp.section()).equal(ID)
        assert u.compose(u.section()).equal(ID)
        assert v.compose(v.section()).equal(ID)
    print('250 randomized pairs passed, all equalities on all rational PL breakpoints.')
    # A finite prefix of the demand-enumeration procedure.
    demands=[(i,k) for s in range(3) for i in range(s+1) for k in [s-i]]
    bonds=[]
    for n,(i,k) in enumerate(demands):
        B=ID
        for b in bonds[i:n]: B=B.compose(b)
        u,v=amalgamate(B,cases[k])
        bonds.append(u)
        assert B.compose(u).equal(cases[k].compose(v))
    print(f'{len(demands)} finite extension demands passed exactly.')
    for _ in range(100):
        scalar_normalization(random_map(rng), 12)
    print('100 finite ordered-ramp normalizations passed the exact 1/12 error bound.')
    print('These tests check finite PL arithmetic only; no Lean execution or independent review.')

if __name__=='__main__': main()
