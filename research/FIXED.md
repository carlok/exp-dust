# Fixed points of w ↦ λw + Q(eʷ): which ones are tied together (2026-12-20)

Proved in Lean (`ExpDust/FixedPoints.lean`), unrefereed. SC = Schanuel's conjecture. Written by Claude (Anthropic).

Setting: λ algebraic, Q ∈ Q̄[X] with D = deg Q ≥ 1, f(w) = λw + Q(eʷ). A fixed point is a solution of
(1 − λ)z = Q(e^z). By `Linear.cycles_algebraicIndependent_iff`, under SC, fixed points z_1, …, z_n are
algebraically independent with π exactly when 2πi, z_1, …, z_n are ℚ-linearly independent. So the question is
which linear relations occur.

## λ = 1: the relations are those of the roots of Q

The fixed points are the logarithms of the non-zero roots of Q; there are none when Q = cX^D. If z is a fixed
point, so is z + 2πi, so relations always occur when there is one. A family of fixed points is ℚ-linearly independent with 2πi exactly when the corresponding roots
e^{z_j} are multiplicatively independent: an integer relation Σ a_j z_j ∈ 2πiℤ is the same as ∏ e^{a_j z_j} = 1.
This needs no conjecture, and it is not in Lean.
The counterexample in DUST.md, `w + (eʷ − α)(eʷ − α²)`, is of this kind.

## λ ≠ 1: no relations

**Theorem (SC).** Let λ ≠ 1. Pairwise distinct non-zero fixed points z_1, …, z_n of f are, together with 2πi,
linearly independent over ℚ. Hence π, z_1, …, z_n are algebraically independent over ℚ.

0 is a fixed point exactly when Q(1) = 0, and it is the only algebraic one (Hermite–Lindemann).

*Proof.* Suppose not. Take a ℚ-basis of the span of 2πi, z_1, …, z_n containing 2πi, made of 2πi and some of the
z_j, say z_1, …, z_r. Some fixed point z outside the basis lies in the span: Nz = a_0·2πi + Σ a_k z_k with
integers a_k and N ≥ 1. Put T = 2πi, t_k = e^{z_k/N}, ζ = e^{2πi a_0/N}.

1. *Independence.* SC for the ℚ-independent numbers 2πi, z_1/N, …, z_r/N gives transcendence degree at least
   r + 1 for ℚ(T, z_k, t_k). Since λ ≠ 1, z_k = Q(t_k^N)/(1 − λ) is algebraic over ℚ(t_k). So T, t_1, …, t_r
   are algebraically independent.
2. *The identity.* e^z = ζ·∏ t_k^{a_k}, and the fixed-point equations for z and for the z_k give
   (1 − λ)·a_0·T + Σ a_k Q(t_k^N) = N·Q(ζ ∏ t_k^{a_k}).
3. *a_0 = 0.* Everything but the first term is algebraic over ℚ(t), and T is not. λ ≠ 1, so a_0 = 0 and ζ = 1.
4. *One variable at a time.* Fix k with a_k ≠ 0. Over the field F of algebraic functions of the other t_l, the
   identity reads a_k Q(s^N) + c = N·Q(M s^{a_k}) at s = t_k, with c ∈ F and M = ∏_{l≠k} t_l^{a_l} ∈ F^×. Since
   t_k is transcendental over F, it is an identity of Laurent polynomials in s.
   - If a_k < 0, the left side has the positive power s^{ND} with coefficient a_k q_D ≠ 0, and the right side has
     none. Impossible.
   - If a_k > 0, both sides are polynomials in s, of degrees ND (top coefficient a_k q_D ≠ 0) and a_k D (top
     coefficient N q_D M^{D} ≠ 0); the constant c changes neither, since ND, a_k D ≥ 1. So a_k = N. Comparing the top coefficients, N q_D = N q_D M^D,
     so M^D = 1. That is a monomial relation between independent numbers, so a_l = 0 for l ≠ k.
5. *Conclusion.* Either every a_k is zero, and z = 0, or exactly one is non-zero, a_k = N, and z = z_k. Both are
   excluded. ∎

So for fixed points the dust question has a complete answer under SC (without π it is Marker's Theorem 3.3, see below): relations occur exactly when λ = 1, and
then they are the multiplicative relations among the roots of Q. For λ = 0 and Q = κX this is the fixed-point
case of `Family.cycles_pi_algebraicIndependent`.

## Sources read, and what they say

- **Marker, "A remark on Zilber's pseudoexponentiation"**, J. Symbolic Logic 71 (2006) 791–798, read in the
  preprint of 24 February 2005 (Isaac Newton Institute NI05008; the published version was seen only through its
  first page, so the numbering below is the preprint's). Theorem 3.3: under SC, if p ∈ Q̄[X, Y] is *primitive*
  (irreducible, depends on both variables, p(mX, Y^m) irreducible for every m ≠ 0) and z_1, …, z_n are non-zero
  zeros of p(z, e^z) with z_i ≠ ±z_j, then z_1, …, z_n are algebraically independent. In the general-case
  section he notes that degree one in X forces primitivity. Our p = (1 − λ)X − Q(Y) has degree one in X when
  λ ≠ 1, and z ≠ −w is automatic for it (Q(u) + Q(1/u) = 0 has no transcendental solution u when Q is not
  constant). **So the theorem above without π is Marker's Theorem 3.3 for this p.** What is added here: 2πi and π
  in the family; the case λ = 1, where p does not depend on X and Marker's hypothesis fails; a different proof
  (one variable at a time, by degree and leading coefficient, where Marker uses curve components and the
  discreteness of the zeros); and the Lean proof.
- Krapp, *Schanuel's Conjecture and Exponential Fields*, Oxford dissertation (Mansfield College, supervisor
  J. Pila, 19 March 2015; errata version of 30 June 2015, on his Konstanz page). Theorem 3.26 is Marker's
  primitive case. After the proof of his Theorem 2.8 (p. 34) he applies it to p = X − q(Y): under SC,
  z − q(e^z) has infinitely many algebraically independent zeros, and e^z infinitely many independent fixed
  points. With the degree-one remark in that proof, this is our theorem without π, for q = Q/(1 − λ).
- Pellarin, "On a variant of Schanuel conjecture for the Carlitz exponential", J. Théor. Nombres Bordeaux 29
  (2017) 845–873, introduction (arXiv:1610.04048v2, p. 2): after Marker's Theorem 1.6 he notes that, under SC,
  any finite set of distinct fixed points of the exponential is algebraically independent over ℚ. That is the case
  λ = 0, Q = X, without π, stated without proof.
- Mantova, arXiv:1402.0685, §2.1: under SC, the solutions in a finitely generated field span a finite-dimensional
  ℚ-space, and the problem becomes rational solutions of p(q·b, exp(q·b)) = 0. Our step 2 is that reduction.
- Günaydin–Martin-Pizarro, arXiv:1003.4948: infinitely many algebraically independent solutions for complex
  coefficients, extending Marker's Theorem 1.6.

Two blind referees (2026-12-20) found the proof correct, scored it 2/5 for routineness, and found the
statements with 2πi and π in none of the sources they opened (Marker, Krapp, Pellarin, Mantova,
Günaydin–Martin-Pizarro, D'Aquino–Fornasiero–Terzo, Kirby, Zilber, Shkop, Marques–Sondow, and others). The
wording of step 4 and of the λ = 1 section follows their notes.

## In Lean

`ExpDust/FixedPoints.lean`: `fixedPoints_linearIndependent` (the theorem) and `fixedPoints_algebraicIndependent`
(with π, through `Linear.cycles_of_linearIndependent`). Both depend on `propext`, `Classical.choice` and
`Quot.sound` only. Step 4 runs over the field `F = Q̄(t_l : l ≠ k)` inside ℂ, where `t_k` is transcendental; the
case `a_k < 0` multiplies by `s^{rD}` and compares degrees.

## Next

- Period two and beyond: done in [PERIODIC.md](PERIODIC.md), by a counting argument that also gives this
  theorem again.
