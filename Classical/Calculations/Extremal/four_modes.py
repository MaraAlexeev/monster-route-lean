# SPDX-License-Identifier: Apache-2.0
"""Exact checks for FourModes.md. Run with Python 3 and SymPy."""
from sympy import Matrix, Rational as Q, Poly, binomial, symbols, prod, factor
from equality import projection, D

h = symbols('h')


def highest(n):
    """Zero mode on a highest vector, using ordered words in negative Virasoro modes."""
    _, coeff = projection(n, 0)
    return D*sum(Q(value)*prod((a-1)*h+sum(word[i+1:]) for i,a in enumerate(word))
                 for word, value in coeff.items())


def check():
    grades = (4, 6, 8, 10)
    rows = Matrix([[n-3, binomial(n-2, 2)+1, binomial(n-1, 3)+int(n==4)]
                   for n in grades])
    target = Matrix([highest(n)-D*h/6 for n in grades])
    annihilator = Matrix([[-92,45,-10,1]])
    assert annihilator*rows == Matrix([[0,0,0]])
    F = factor((annihilator*target)[0])
    G = factor(target[1]-3*target[0])
    assert F == h*(h-2)*(h-3)*(h-4)*(7*h-27)/60
    assert G == 2*h*(62*h*h-217*h+187)
    assert Poly(F,h).gcd(Poly(G,h)).monic().as_expr() == h
    assert F.subs(h,1) != 0
    print('Elimination polynomial:', F)
    print('Bottom test:', G)
    xyz = rows[:3,:].inv()*target[:3,:]
    assert xyz[1].subs(h,3)==564 and xyz[2].subs(h,4)==54
    for n,j,expected in [(4,0,Q(11,852)), (4,2,Q(11,82)), (5,3,Q(17,141)),
                         (6,0,Q(124,D)), (6,2,Q(60,6929)), (6,4,Q(1,9))]:
        actual = projection(n,j)[1][(2,)*((n-j)//2)]
        print('Pure L(-2) coefficient:',n,j,actual)
        assert actual == expected
    assert D+1+842609326 == 842806210
    assert 1+196884+21296876+842806210 == 864299971


if __name__ == '__main__':
    assert __debug__
    check()
