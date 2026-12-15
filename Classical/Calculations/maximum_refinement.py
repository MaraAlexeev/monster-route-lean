# SPDX-License-Identifier: Apache-2.0
"""Check the sharper bound in SixthAudit, section 6."""
import maximum_gap as m
Q = m.Q
lo, hi = Q(2589, 500), Q(26, 5)
def charge(u):
    return lo + (hi-lo)*u
def score(u,h):
    c = charge(u)
    return c*(24-c)*(m.pair(m.B,m.row(c,h))-Q(217,2)+500*(1-h))
def marginal(u,h):
    c = charge(u)
    v = m.row(c,h)
    return c*(24-c)*(942-Q(3,1000)*v[0]-(400*v[4]-280*v[2]+49*v[1])/338)
F = m.m.mul([0,1],[-m.r,1],[-m.r,1],[-m.s,1],[-m.s,1])
E = Q(229,125)
m.grid("score", score, 5,6)
m.grid("marginal", marginal, 5,5)
m.grid("mass", lambda u,_: m.pair(m.m.moments(charge(u)),F)/m.A-12663, 5)
m.grid("slack", lambda u,_: E-m.m.bound(charge(u)), 7)
H = E/(m.A*Q(127,100))
assert H == Q(257625,15367)
assert Q(217,2)-(500*H+360*942*E)/12663 > Q(58776,1000)
assert 8/lo*(Q(9,4)+Q(3,2*12663))*H < Q(58282,1000)
