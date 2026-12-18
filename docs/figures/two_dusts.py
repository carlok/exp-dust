"""Draws two_dusts.svg: Moebius images of rho, and periodic points of exp. Python standard library only.
The PNG is made with: rsvg-convert -w 1000 two_dusts.svg -o two_dusts.png"""
import cmath,math,itertools
X0,X1,Y0,Y1=-2.0,5.0,-7.0,7.0
W,H,G,M=400,800,60,70
rho=complex(0.3181315052047641,1.3372357014306894)
inw=lambda z:X0<=z.real<=X1 and Y0<=z.imag<=Y1
# dust 1: Moebius images (a rho+b)/(c rho+d), integers up to N in absolute value
N=8; A=set()
for c in range(0,N+1):
    for d in range(-N,N+1):
        if math.gcd(c,d)!=1 or (c==0 and d!=1): continue
        for a in range(-N,N+1):
            for b in range(-N,N+1):
                if a*d-b*c==0: continue
                z=(a*rho+b)/(c*rho+d)
                if inw(z): A.add((round(z.real,3),round(z.imag,3)))
# dust 2: periodic points of exp, period p <= 5, from a spread of branches of log
B=set(); bad=0; worst=0.0
big=[0]+[e*k for k in (1,2,3,5,9,20,60,300,3000,10**5,10**8,10**12) for e in (1,-1)]
small=[0]+[e*k for k in (1,2,5,20,300,10**6) for e in (1,-1)]
for p in range(1,6):
    D=big if p<=4 else small
    for first in (-1,0,1):
        for rest in itertools.product(D,repeat=p-1):
            s=(first,)+rest              # z lies in strip s[0], exp z in strip s[1], ...
            for z0 in ((1+1j,1-1j) if not any(s) else (1+1j,)):
                z=z0
                for _ in range(300):
                    y=z
                    for k in reversed(s): z=cmath.log(z)+2j*math.pi*k
                    if abs(z-y)<1e-13: break
                if abs(z-y)>1e-10: bad+=1; continue
                if p<=3 and max(map(abs,s))<=9:
                    w=z
                    for _ in range(p): w=cmath.exp(w)
                    worst=max(worst,abs(w-z))
                if inw(z): B.add((round(z.real,2),round(z.imag,2)))
print(len(A),len(B),"unconverged",bad,"worst forward residual",worst)
def pts(P,ox,col):
    sx=W/(X1-X0); sy=H/(Y1-Y0)
    d="".join(f"M{ox+(x-X0)*sx:.1f} {M+(Y1-y)*sy:.1f}h0" for x,y in sorted(P))
    return f'<path d="{d}" stroke="{col}" stroke-width="1.7" stroke-linecap="round" fill="none" opacity=".75"/>'
def frame(ox,t1,t2):
    sx=W/(X1-X0); sy=H/(Y1-Y0); o=f'<rect x="{ox}" y="{M}" width="{W}" height="{H}" fill="#fff" stroke="#c9c9c9"/>'
    o+=f'<line x1="{ox-X0*sx:.1f}" x2="{ox-X0*sx:.1f}" y1="{M}" y2="{M+H}" stroke="#e2e2e2"/><line x1="{ox}" x2="{ox+W}" y1="{M+Y1*sy:.1f}" y2="{M+Y1*sy:.1f}" stroke="#e2e2e2"/>'
    for v in (0,2,4): o+=f'<text x="{ox+(v-X0)*sx:.1f}" y="{M+H+18}" text-anchor="middle" class="t">{v}</text>'
    for v in (-6,-3,0,3,6): o+=f'<text x="{ox-8}" y="{M+(Y1-v)*sy+4:.1f}" text-anchor="end" class="t">{v}</text>'
    return o+f'<text x="{ox}" y="28" class="h">{t1}</text><text x="{ox}" y="50" class="s">{t2}</text>'
def mark(ox):
    x=ox+(rho.real-X0)*W/(X1-X0); y=M+(Y1-rho.imag)*H/(Y1-Y0)
    return f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6" fill="none" stroke="#111" stroke-width="1.6"/><text x="{x+10:.1f}" y="{y+5:.1f}" class="h" stroke="#fff" stroke-width="4" paint-order="stroke">ϱ</text>'
o1=40; o2=40+W+G; TW=o2+W+20; TH=M+H+35
svg=f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {TW} {TH}" width="{TW}" height="{TH}" role="img" aria-label="Two dense clouds of transcendental numbers containing the fixed point of exp"><style>.h{{font:600 17px Georgia,serif;fill:#1c1c1c}}.s{{font:14px Georgia,serif;fill:#555}}.t{{font:12px Georgia,serif;fill:#777}}</style><rect width="{TW}" height="{TH}" fill="#fdfcf9"/>'
svg+=frame(o1,"Möbius dust","images of ϱ under (az + b)/(cz + d)")+pts(A,o1,"#2f6f8f")+mark(o1)
svg+=frame(o2,"Exponential dust","periodic points of exp")+pts(B,o2,"#b1532c")+mark(o2)+"</svg>"
open("two_dusts.svg","w").write(svg); print(len(svg)//1024,"KB")
