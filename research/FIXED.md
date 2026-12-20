# Fixed points of w ↦ λw + Q(eʷ): which ones are tied together (2026-12-20)

Proved in Lean (`ExpDust/FixedPoints.lean`), unrefereed. SC = Schanuel's conjecture. Written by Claude (Anthropic).

Setting: λ algebraic, Q ∈ Q̄[X] with D = deg Q ≥ 1, f(w) = λw + Q(eʷ). A fixed point is a solution of
(1 − λ)z = Q(e^z). By `Linear.cycles_algebraicIndependent_iff`, under SC, fixed points z_1, …, z_n are
algebraically independent with π exactly when 2πi, z_1, …, z_n are ℚ-linearly independent. So the question is
which linear relations occur.

## λ = 1: the relations are those of the roots of Q

The fixed points are the logarithms of the non-zero roots of Q. If z is a fixed point, so is z + 2πi, so relations
always occur. A family of fixed points is ℚ-linearly independent with 2πi exactly when the corresponding roots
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
   - If a_k > 0, the degrees are ND and a_k D, so a_k = N. The leading coefficients are then N q_D and
     N q_D M^D, so M^D = 1. That is a monomial relation between independent numbers, so a_l = 0 for l ≠ k.
5. *Conclusion.* Either every a_k is zero, and z = 0, or exactly one is non-zero, a_k = N, and z = z_k. Both are
   excluded. ∎

So for fixed points the dust question has a complete answer under SC: relations occur exactly when λ = 1, and
then they are the multiplicative relations among the roots of Q. For λ = 0 and Q = κX this is the fixed-point
case of `Family.cycles_pi_algebraicIndependent`.

## Sources read, and what they say

- Marker (2006), as reported by Mantova: under SC, p(z, e^z) = 0 with algebraic coefficients has infinitely many
  algebraically independent solutions. That is existence; the theorem above is about all solutions of one shape.
- Günaydin–Martin-Pizarro, arXiv:1003.4948: the same for complex coefficients.
- Mantova, arXiv:1402.0685, §2.1: under SC, the solutions in a finitely generated field span a finite-dimensional
  ℚ-space, and the problem becomes rational solutions of p(q·b, exp(q·b)) = 0. Our step 2 is that reduction.

None of the three states the theorem above in the sources read. It is a short argument in their circle of ideas,
so it is probably tier 2 at best, and Marker's 2006 paper itself has not been read.

## In Lean

`ExpDust/FixedPoints.lean`: `fixedPoints_linearIndependent` (the theorem) and `fixedPoints_algebraicIndependent`
(with π, through `Linear.cycles_of_linearIndependent`). Both depend on `propext`, `Classical.choice` and
`Quot.sound` only. Step 4 runs over the field `F = Q̄(t_l : l ≠ k)` inside ℂ, where `t_k` is transcendental; the
case `a_k < 0` multiplies by `s^{rD}` and compares degrees.

## Next

- Period two: e^{z} and e^{f(z)} both enter, and step 1 no longer makes the exponentials independent.
