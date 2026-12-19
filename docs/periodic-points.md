# Periodic points of exp, and some questions of Michael Bickford

Let ϱ = −W₋₁(−1) = 0.31813… + 1.33723… i be the fixed point of exp with 0 < Im ϱ < π, where W₋₁ is the branch
of the Lambert function with W₀(−1) = −0.31813… + 1.33723… i. Every solution of eᶻ = z is −W_k(−1) for some
integer k, since the equation is (−z)e^{−z} = −1. Michael Bickford's paper
[arXiv:2606.01668](https://arxiv.org/abs/2606.01668) studies ϱ and ends with open questions. This page answers
three of them: the one on the equation exp(z) − log(z) = 2πin (section 1) without any conjecture, and the ones on
Im(ϱ)/π and on the gap 1 − Re(ϱ)·π (sections 2 and 4) under Schanuel's conjecture (SC). Section 6 answers a
question he asked by mail.

Anthropic's Claude agents, through Claude Code, wrote the proofs, the Lean code and this page. Lean checks the
proofs. Remarks marked "by hand" are not in Lean. No human referee has read this page.

**What is already in print.** Theorem 1 is, after a change of strips, a result of Devaney and Krych (1984). Theorem 4
is Lin's (1983). For fixed points, as opposed to cycles, Theorem 2 without π is recorded by Waldschmidt. We did not
find the statement for cycles, or Theorem 3, in the sources we read; that does not mean that they are new.

## 1. The equation exp(z) − log(z) = 2πin (no conjecture needed)

*Source.* R. L. Devaney and M. Krych, *Dynamics of exp(z)*, Ergodic Theory Dynam. Systems 4 (1984), 35–52, §4: every
repeating sequence of non-zero integers is the itinerary of exactly one periodic point of exp. They cut the plane at the
even multiples of π; we cut at the odd ones. A solution with Im z in strip m has the sequence (m + 1, n + 1) in their
notation if m ≥ 0, and (m, n) if m ≤ −1. The proof below is direct.

Here log is the principal logarithm. This is the paper's question on the "full spectrum".

**Theorem 1.** Let n ≥ 1. For every integer m there is exactly one solution with (2m − 1)π < Im z ≤ (2m + 1)π.

So the solution is unique in the strip −π < Im z ≤ π, and there are infinitely many in the whole plane.

*Proof.* Put w = log(z) + 2πin, so that the equation says exp(z) = w. Since Im w > −π + 2πn ≥ π, we get |w| > π,
hence Re z = log|w| > log π > 1. In the strip numbered m, the equation is the same as z = F(z), where
F(z) = log(w) + 2πim. The map F sends the half-plane D = {Re z ≥ log π} into itself, and on D
|F′(z)| = 1/(|w||z|) < 1/3. So F is a contraction of D and has exactly one fixed point. ∎

**Example.** For n = 1 the solution in the paper is 1.94283 + 1.44378i. The second fixed point of exp,
2.06228 + 7.58863i, is another one: there exp(z) = z and log(z) = z − 2πi.

**The levels.** For the solution z_n in −π < Im z ≤ π, the level E_n = |exp(z_n)| is always greater than 2πn (in Lean).
Numerically E_n − 2πn is 0.695 for n = 1, 0.301 for n = 28 and 0.100 for n = 10⁶. By hand,
E_n² = (log|z_n|)² + (2πn + arg z_n)² and arg z_n → 0, so E_n − 2πn → 0.

Lean: [`existsUnique_strip`, `existsUnique_principal`, `infinite_solutions`, `two_pi_mul_lt_norm_exp`](../ExpDust/Spectrum.lean).

## 2. These solutions are points of period two

If exp(z) = log(z) + 2πin, then exp(exp(z)) = z. So every solution, for every n, is a periodic point of exp.

**Theorem 2 (SC).** All periodic points of exp, together with π, are algebraically independent over ℚ: no finite
number of them satisfies a nonzero polynomial equation with rational coefficients. In particular this holds for
ϱ, for its conjugate, and for all solutions in section 1.

So ϱ, its conjugate and π are algebraically independent, and Im(ϱ)/π is transcendental, hence irrational.

Lean: [`exp_exp_eq`, `solutions_pi_algebraicIndependent`](../ExpDust/Spectrum.lean),
[`periodicPoints_pi_algebraicIndependent`, `fixedPoint_im_div_pi_transcendental`](https://github.com/carlok/diaz-modulus-lean/blob/master/Diaz/ExpDynamicsMod.lean).

For fixed points alone, the statement is recorded in M. Waldschmidt, *Variations on Schanuel's conjecture*, slides, 3 January 2025, slide 10: "Schanuel's Conjecture implies
that z₁, …, z_n are algebraically independent", on a slide whose open problem, due to Federico Pellarin, asks whether
distinct fixed points of exp are ℚ-linearly independent. Theorem 2 adds the longer cycles, the maps κ·exp and π; and
it answers Pellarin's question under SC, since algebraic independence implies linear independence.

## 3. All the maps κ·exp at once

**Theorem 3 (SC).** Take every map κ·exp with κ ≠ 0 algebraic, and all the periodic points of all of them. Together
with π, they are algebraically independent over ℚ. In particular, two different maps of this kind never share a
periodic point.

*Idea of the proof.* By SC a ℚ-basis of the span of the points and iπ is algebraically independent, so each point is a
rational linear form in independent variables. Two proportional points must be equal, by comparing degrees after
taking exponentials. An integer relation between the points becomes, after taking exponentials, a multiplicative
relation between non-proportional linear forms, which unique factorisation excludes. Then SC applies once more. ∎

Lean: [`cycles_pi_algebraicIndependent`, `periodicPoints_pi_algebraicIndependent`,
`periodicPoint_unique_param`](../ExpDust/Family.lean).

## 4. Does the gap δ = 1 − Re(ϱ)·π have a closed form?

Let L be the smallest algebraically closed field of complex numbers that is closed under exp and log. It contains every
number that can be written with rational numbers, algebraic operations (roots of polynomials included), exp and log,
so a number outside L has no closed form in a wide sense.

**Theorem 4 (SC; F.-C. Lin 1983).** Let f(x, y) be an irreducible polynomial with algebraic coefficients that involves
both variables. If f(a, e^a) = 0 and a ≠ 0, then a is not in L.

The statement is quoted from T. Y. Chow, *What is a closed-form number?*,
[arXiv:math/9805045](https://arxiv.org/abs/math/9805045), Theorem 1. We have not seen Lin's paper; the proof is ours.

*Proof.* Every element of L is algebraic over a tower: numbers a₁, a₂, …, each outside the ℚ-span V of the previous ones,
where at each step a_i or e^{a_i} is algebraic over what the previous steps generate. So a tower with n steps generates
a field of transcendence degree at most n, and by SC exactly n. Suppose a is algebraic over a tower, and take the
shortest one. By hypothesis e^a is algebraic over it too, so by SC a lies in the ℚ-span of the a_i: a = v + q·a_n with
v ∈ V. If a_n is algebraic over the first n − 1 steps, so is a. If e^{a_n} is, so is e^a, and hence a, because a and
e^a are algebraic over each other. Either way a shorter tower was enough. With n = 0 we would get a = 0. ∎

**Corollary (SC).** For every fixed point z of exp, none of z, Re z, Im z and 1 − Re(z)·π is in L.

*Proof.* Theorem 4 with f = x − y gives z ∉ L. If a = Re z were in L, then (Im z)² = e^{2a} − a² would be too, hence
Im z and z. If b = Im z were in L, then e^{Re z} = b/sin b would be too, hence Re z. Finally π ∈ L. ∎

Lean: [`lin`, `fixedPoint_not_mem`, `fixedPoint_re_not_mem`, `fixedPoint_im_not_mem`,
`fixedPoint_gap_not_mem`](../ExpDust/NoClosedForm.lean).

## 5. Two dusts

![Two clouds of points that contain ϱ: its images under Möbius maps, and the periodic points of exp](figures/two_dusts.png)

ϱ belongs to two countable sets that are both dense in the plane.

**Möbius dust.** All numbers (aϱ + b)/(cϱ + d) with a, b, c, d rational and ad ≠ bc. It is dense because ϱ is not real,
so the numbers aϱ + b already are. Every point is transcendental, with no conjecture: if ϱ were algebraic, then
e^ϱ = ϱ would contradict the Hermite–Lindemann theorem. But any two of its points satisfy a polynomial equation with
rational coefficients, of the form c·xy + d·y = a·x + b. In this sense the whole cloud contains one transcendental
number. Lean: [`fixedPoint_moebiusOrbit`, `moebiusOrbit_relation`](../ExpDust/MoebiusDust.lean).

**Exponential dust.** All periodic points of exp. They are dense in the plane: conjectured by Fatou in 1926, proved by
Misiurewicz in 1981; there is an elementary account by Shen and Rempe-Gillen,
[arXiv:1408.1129](https://arxiv.org/abs/1408.1129). Under SC, no finite number of its points satisfies any polynomial
equation with rational coefficients, not even with π added (Theorem 2).

Between the two, the lattice of all products ϱ^m·ϱ̄^n in Bickford's paper has transcendence degree 2 under SC.

The picture shows a finite part of each set: coefficients up to 8 on the left, periods up to 5 and a limited
choice of branches of log on the right ([script](figures/two_dusts.py)).

**Towers.** A third construction starts from an algebraic number x ≠ 0 and repeats the two maps v ↦ e^v and
v ↦ e^{iv}. Under SC all the numbers obtained are algebraically independent
([`fork_algebraicIndependent`](https://github.com/carlok/diaz-modulus-lean/blob/master/Diaz/ExpDynamics.lean)). We do not know whether this set is dense.

## 6. The multiplier in exp(z) = λz

Michael Bickford asked us by mail which real λ gives a solution of exp(z) = λz with Re(z)·π = 1 on the branch
near ϱ, and guessed that this λ is transcendental. The question and the guess are his; this section is here with
his permission.

**Theorem 6 (SC).** Let λ be real, exp(z) = λz, Re(z)·π = 1 and y = Im(z) ≠ 0. Then λ, π and y are algebraically
independent over ℚ. In particular λ is transcendental.

*Proof.* Since λ is real, z̄ is a solution too. Real and imaginary parts give e^{1/π} cos y = λ/π and
e^{1/π} sin y = λy, so tan y = πy and λ = π·e^{1/π}·cos y. The numbers z, z̄ and iπ are linearly independent over
ℚ: in a relation az + bz̄ + ciπ = 0 the real part gives b = −a and the imaginary part 2ay + cπ = 0; if a ≠ 0, then y
is a non-zero rational multiple of π, so tan y is algebraic while πy is not. The exponentials of z, z̄ and iπ are
λz, λz̄ and −1, so SC gives transcendence degree at least 3 for ℚ(z, z̄, iπ, λ). That field is algebraic over
ℚ(λ, π, y), because z = 1/π + iy. ∎

On the branch near ϱ, y = 1.3370838759713… and λ = 1.00025582512977…; these digits are numerical, not in Lean.
More generally, for every real algebraic λ ≠ 0 and every non-real solution z of exp(z) = λz, the numbers z, z̄
and π are algebraically independent under SC: z and z̄ are distinct fixed points of κ·exp with κ = 1/λ, so
Theorem 3 applies.

Lean: [`multiplier_eq`, `multiplier_algebraicIndependent`, `multiplier_transcendental`,
`solution_conj_pi_algebraicIndependent`](../ExpDust/Multiplier.lean).
