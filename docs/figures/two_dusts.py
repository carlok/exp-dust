"""Draws two_dusts.svg: Moebius images of rho, and periodic points of exp, in the palette of the
explorer at https://carlok.github.io/exp-dust/. Python standard library only.
The PNG is made with: rsvg-convert -w 1680 two_dusts.svg -o two_dusts.png"""
import cmath, math, itertools, random, os

# window: square, both axes at the same scale, a little more than one strip of exp
X0, X1, Y0, Y1 = -2.9, 3.9, -3.4, 3.4
S = 452                                   # panel side in px
GAP, PADX, TOP, BOT = 46, 34, 74, 52
INK, SOFT, LINE, PAPER = "#15203b", "#56617a", "#cfd6e2", "#f2f5f9"
MOB, EXP, GOLD, TICK = "#1463b8", "#c41f5b", "#9a6a0d", "#7b869c"
rho = complex(0.3181315052047641, 1.3372357014306894)
inw = lambda z: X0 <= z.real <= X1 and Y0 <= z.imag <= Y1

# dust 1: Moebius images (a rho + b) / (c rho + d), integer coefficients
N = 9
A = set()
for c in range(0, N + 1):
    for d in range(-N, N + 1):
        if math.gcd(c, d) != 1 or (c == 0 and d != 1):
            continue
        for a in range(-N, N + 1):
            for b in range(-N, N + 1):
                if a * d - b * c == 0:
                    continue
                z = (a * rho + b) / (c * rho + d)
                if inw(z):
                    A.add((round(z.real, 3), round(z.imag, 3)))

# dust 2: periodic points of exp, one per branch sequence, by inverse iteration.
# z = log(w) + 2*pi*i*k1 with w the next point of the cycle, so Re z = log|w|: for z to fall in
# the window the second index must be small, |k2| <= 7, while the later ones may be anything.
B = set(); bad = 0; worst = 0.0
far = [0] + [e * k for k in (1, 2, 3, 4, 5, 7, 10, 16, 30, 70, 200, 900, 5000, 10**5, 10**8)
             for e in (1, -1)]

def fixpoint(s):
    """the point of the cycle of exp with branch sequence s, or None if it did not converge"""
    global bad, worst
    z = 1 + 1j if any(s) else 1 - 1j
    for _ in range(200):
        y = z
        for k in reversed(s):
            z = cmath.log(z) + 2j * math.pi * k
        if abs(z - y) < 1e-13:
            break
    if abs(z - y) > 1e-10:
        bad += 1
        return None
    if len(s) <= 3 and max(map(abs, s)) <= 10:
        w = z
        for _ in range(len(s)):
            w = cmath.exp(w)
        worst = max(worst, abs(w - z))
    return z

def keep(s):
    z = fixpoint(s)
    if z is not None and inw(z):
        B.add((round(z.real, 4), round(z.imag, 4)))

for first in (-1, 0, 1):
    keep((first,))
    for k2 in range(-7, 8):                 # periods 2 and 3, enumerated
        keep((first, k2))
        for k3 in far:
            keep((first, k2, k3))

for m in range(1, 17):                      # high periods that shadow the fixed point: a repelling
    for k in (1, -1, 2, -2, 3, -3, 4, -4, 6, -6,   # fixed point is a limit of periodic points
              10, -10, 25, -25, 100, -100, 3000, -3000):
        keep((0,) * m + (k,))
        for k2 in (0, 1, -1, 2, -2, 5, -5):
            keep((0,) * m + (k, k2))

B.add((round(rho.real, 4), round(rho.imag, 4)))        # the two fixed points of exp in the window
B.add((round(rho.real, 4), round(-rho.imag, 4)))

rng = random.Random(7)                      # periods 4 to 8, a reproducible sample
for _ in range(120000):
    q = rng.randint(4, 8)
    s = [rng.choice((-1, 0, 1)), rng.randint(-7, 7)]
    s += [rng.choice(far) for _ in range(q - 2)]
    keep(tuple(s))

print(len(A), "Moebius,", len(B), "exponential, unconverged", bad, "worst residual", worst)

sc = S / (X1 - X0)
px = lambda ox, x: ox + (x - X0) * sc
py = lambda y: TOP + (Y1 - y) * sc

def panel(ox, title, what, fact, col):
    o = (f'<rect x="{ox}" y="{TOP}" width="{S}" height="{S}" rx="10" fill="#fff" stroke="{LINE}"/>'
         f'<clipPath id="c{ox}"><rect x="{ox}" y="{TOP}" width="{S}" height="{S}" rx="10"/></clipPath>')
    o += f'<g clip-path="url(#c{ox})">'
    o += (f'<line x1="{px(ox,0):.1f}" x2="{px(ox,0):.1f}" y1="{TOP}" y2="{TOP+S}" stroke="#b9c2d2"/>'
          f'<line x1="{ox}" x2="{ox+S}" y1="{py(0):.1f}" y2="{py(0):.1f}" stroke="#b9c2d2"/>')
    o += (f'<circle cx="{px(ox,0):.1f}" cy="{py(0):.1f}" r="{sc:.1f}" fill="none" '
          f'stroke="{GOLD}" stroke-width="1.5" opacity=".85"/>')
    halo = ' stroke="#fff" stroke-width="3.5" paint-order="stroke"'
    for v in (-2, -1, 1, 2, 3):
        o += f'<text x="{px(ox,v):.1f}" y="{py(0)+16:.1f}" text-anchor="middle" class="t"{halo}>{v}</text>'.replace(">-", ">−")
    for v in (-3, -2, -1, 1, 2, 3):
        o += f'<text x="{px(ox,0)+5:.1f}" y="{py(v)-4:.1f}" class="t"{halo}>{v}i</text>'.replace(">-", ">−")
    o += f'<text x="{px(ox,-1.62):.1f}" y="{py(-1.35):.1f}" class="g" text-anchor="middle"{halo}>|z| = 1</text>'
    return o, (f'</g><text x="{ox}" y="{TOP-44}" class="h">{title}</text>'
               f'<text x="{ox}" y="{TOP-25}" class="s">{what}</text>'
               f'<text x="{ox}" y="{TOP-7}" class="f" fill="{col}">{fact}</text>')

def pts(P, ox, col):
    d = "".join(f"M{px(ox,x):.1f} {py(y):.1f}h0" for x, y in sorted(P))
    return (f'<path d="{d}" stroke="{col}" stroke-width="1.9" stroke-linecap="round" '
            f'fill="none" opacity=".66"/>')

def mark(ox):
    x, y = px(ox, rho.real), py(rho.imag)
    return (f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6.5" fill="none" stroke="#fff" stroke-width="5"/>'
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6.5" fill="none" stroke="{INK}" stroke-width="2.2"/>'
            f'<text x="{x+11:.1f}" y="{y+6:.1f}" class="r" stroke="#fff" stroke-width="5" '
            f'paint-order="stroke">ϱ</text>')

o1 = PADX
o2 = PADX + S + GAP
TW, TH = o2 + S + PADX, TOP + S + BOT
F = '"Avenir Next","Segoe UI",Helvetica,Arial,sans-serif'
svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {TW} {TH}" width="{TW}" height="{TH}" '
       f'role="img" aria-label="Two dense clouds of transcendental numbers, both containing the fixed '
       f'point of the exponential"><style>'
       f'.h{{font:700 19px {F};fill:{INK}}}.s{{font:14px {F};fill:{SOFT}}}.f{{font:600 14px {F}}}'
       f'.t{{font:12px {F};fill:{TICK}}}.g{{font:600 12.5px {F};fill:{GOLD}}}'
       f'.r{{font:italic 700 21px "STIX Two Math","Cambria Math",Georgia,serif;fill:{INK}}}'
       f'.c{{font:13px {F};fill:{SOFT}}}</style><rect width="{TW}" height="{TH}" fill="{PAPER}"/>')
g1, t1 = panel(o1, "Möbius dust", "images of ϱ under (az + b) / (cz + d)",
               "any two points satisfy a polynomial equation", MOB)
g2, t2 = panel(o2, "Exponential dust", "periodic points of exp, periods 1 to 18",
               "no finite subset does, under Schanuel’s conjecture", EXP)
svg += g1 + pts(A, o1, MOB) + mark(o1) + t1
svg += g2 + pts(B, o2, EXP) + mark(o2) + t2
svg += (f'<text x="{o1}" y="{TH-28}" class="c">Same window and same scale in both panels, '
        f'and ϱ = −W<tspan dy="4" font-size="10">−1</tspan><tspan dy="-4">(−1)</tspan> lies in both '
        f'clouds.</text>'
        f'<text x="{o1}" y="{TH-10}" class="c">Each cloud is dense in the plane; what is drawn is a '
        f'finite sample, and at these periods the points of exp still sit on the hairs of the Julia '
        f'set.</text></svg>')
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "two_dusts.svg"), "w").write(svg)
print(len(svg) // 1024, "KB of SVG")
