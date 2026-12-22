"""Exact arithmetic companion to One_Round_Submodular_Maximization.tex.

Run with Python 3.9 or later. No third-party packages are required.
This checks the scalar comparisons in the proof and the graph's linear
identities. It does not verify the stochastic or optimization arguments.
"""
from fractions import Fraction as F


def check(name, gap):
    if not isinstance(gap, (int, F)) or gap <= 0:
        raise ArithmeticError((name, gap))
    print(f"  {name:48s}  positive gap {float(gap):.9g}")


# L = sqrt(39) - 6 and h = 1/2 + 1/(2L).
lo, hi = F("0.244997998398"), F("0.244997998399")
check("L lower endpoint", 39 - (lo+6)**2)
check("L upper endpoint", (hi+6)**2 - 39)
h, H = F("2.5408"), F("2.5409")
k, K = h-1, H-1
check("h lower endpoint", F(1,2) + 1/(2*hi) - h)
check("h upper endpoint", H - F(1,2) - 1/(2*lo))
reserve = F(21,1000)
check("Positive W requires a central pivot", F(3,10)**2 - F(1,12))
check("Diagonal correction by completing the square",
      F(".98")*lo-F(".24")-(F(".04")*hi)**2/(4*F(".96")))
check("Shared immediate-stop probability", 2*reserve-F(".04"))

# The balance construction uses only the bounds h < true h < H and k < true k < K.
atom = (1-reserve)*(F(1,2) - 1/(12*k)+(k-F(".2"))/(10*H*F("1.2")**2))
check("Lower atom exceeds 3-h", atom-(3-h))
check("Endpoint slope of f_* below two", 2-F(4,3)-1/k)
x = [F(4,5)+F(2*j+1,80) for j in range(8)]
mid = sum(3*k*t/(4*(1-t/4)*(H-t)) for t in x)/8
check("Eight midpoint lower bound", mid-F(".822"))
check("Mass available at one after reservation", (1-reserve)*F(".11")-4*reserve)
check("ODE comparison on [0,1]",2*h-4-1)
check("Mean comparison", F(".54")**2/4-F(".46")**2/3)
check("Mean threshold", F(".46")-(2-k))
check("Density floor on [c,1]",1/(2*H)-F(".196"))
check("Density floor below c",(1-reserve)/4-F(".196"))

x = F(".75")
for c,d,bound in [(x*x,F(".65"),F(".984")),
                  (F(".65"),F(".70"),F(".993")),
                  (F(".70"),x,F(".970"))]:
    D = (1-(c/x)**2)/(1-c)**2
    cap = F(1,3)+x*D/(2*(h-x))+reserve/(1-d)**2
    check(f"Cap below 0.75 for c up to {d}",bound-cap)
c=F(".4")
cap=(1-(x-c)**2/(x*(1-c)**2))/3+(1+c)/(2*k*(1-c))+reserve/(1-c)**2
check("Cap above 0.75 for c at most 0.4",1-cap)
check("Monotone upper region",1-(1+K/2)*(1-c*c)/F("1.5"))
check("Reserve above 0.25",F(".196")-F(".804")*F(".75")/(2*(k+F(".25")))-reserve)
check("B(x) upper estimate",F(".25")-F(16,15)/(2*(h-F(".25"))))
check("Density lower estimate",F(".08")-F(16,15)*(F(4,15)-1/(2*H)))
check("Local immediate-stop term",F(".038")-reserve/F(".75")**2)
check("Active mass decreases",1-F(1,3)-F(".25")**2-F(".038")-F(".402"))
check("Linear improvement near zero",(1-reserve)/4/(K+F(".25"))-F(".13"))
check("Reserve at 0.2",F(".13")*F(".2")-reserve)

# Affine orientation formulas. The four vertices suffice on the ordered simplex.
for i in range(4):
    x,y,z = [-1]*i+[1]*(3-i)
    s1,s2,s3 = x-4*y+3*z-2,5*(z-x)-2,-3*x+4*y-z-2
    check(f"Orientation inside [0,1], vertex {i}",1-hi*max(abs(s1),abs(s2),abs(s3))/2)
    if s1 != x+z-2*(2*y+1-z) or s2+s3 != 4*(y+z)-8*x-4:
        raise ArithmeticError("conditional bias identities")
print("All exact comparisons passed.")
