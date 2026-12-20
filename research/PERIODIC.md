# Periodic points of w ↦ λw + Q(eʷ): which ones are tied together

2026-12-20. Proved in Lean (`ExpDust/Periodic.lean`). Two blind referees: correct, routine 2/5 (below).

**Setting.** λ ∈ Q̄, Q ∈ Q̄[X] with D = deg Q ≥ 1, f(w) = λw + Q(eʷ), T = 2πi. As in [FIXED.md](FIXED.md),
under SC the question is which ℚ-linear relations hold among periodic points and T.

## The theorem

**Theorem (SC).** Let S be a finite set of periodic points of f, and suppose λⁿ ≠ 1 for the period n of each
point of S. Then the non-zero points of S, together with 2πi, are ℚ-linearly independent. Hence, with π, they
are algebraically independent over ℚ.

In particular:
- if λ is not a root of unity (λ = 0 included), all non-zero periodic points of f, with 2πi, are ℚ-linearly
  independent, and with π algebraically independent;
- points of period 1 and 2 behave this way as soon as λ ≠ ±1;
- for fixed points this is the theorem of FIXED.md (λ ≠ 1), with a shorter proof.

## The relations when λⁿ = 1

- λ = 1: f(w + 2πi) = f(w) + 2πi, so z and z + 2πi lie on cycles of the same length, for every period.
  There is a relation even without 2πi: z − 2(z + 2πi) + (z + 4πi) = 0.
- λ = −1: f(w + 2πik) = f(w) − 2πik. If z is a fixed point, {z + 2πik, z − 2πik} is a 2-cycle for every
  k ≠ 0, and its two points differ by 4πik. Fixed points exist: 2z = Q(e^z) has infinitely many solutions
  (Marker, Corollary 2.4, since 2X − Q(Y) is irreducible and depends on both variables). More generally a
  2-cycle {z, u} gives the 2-cycles {z + 2πik, u − 2πik}. Four period-2 points give a relation without 2πi:
  (z + 2πi) + (z − 2πi) − (z + 4πi) − (z − 4πi) = 0. One 2-cycle {z ± 2πik} alone has none, since z and
  2πi are independent by the theorem at λ = −1, n = 1.
- λ a root of unity of order m ≥ 3, cycles of length divisible by m: open here. The proof below fails, and
  no relation is visible: a translation by c would need e^{λc} to be a root of unity, and λc ∉ 2πiℚ.

## Proof

Close S under f; it stays finite and every point still satisfies λⁿ ≠ 1 for its period. Let S* = S ∖ {0}.

1. *Telescoping.* If fⁿ(w) = w, induction on m gives f^m(w) − λ^m w = Σ_{k<m} λ^{m−1−k} Q(e^{f^k(w)}). At
   m = n: (1 − λⁿ) w = Σ_{k<n} λ^{n−1−k} Q(e^{f^k(w)}). So w lies in the field generated over Q̄ by the
   exponentials of its own cycle.
2. *Coordinates.* Take a ℚ-basis {T} ∪ B of span_ℚ(S ∪ {T}) with B ⊆ S*. Write Nw = a_w T + Σ_{b∈B} α_w(b) b
   with integers, N ≥ 1, and put t_b = e^{b/N}. Then e^w = ζ_w t^{α_w} with ζ_w a root of unity.
3. *Schanuel.* By step 1 every b ∈ B is algebraic over ℚ(t). SC for T, b/N (b ∈ B) gives trdeg ℚ(T, t) ≥ 1 + |B|,
   so T and the t_b are algebraically independent.
4. *No 2πi.* a_w T = Nw − Σ α_w(b) b is algebraic over ℚ(t) by step 1, and T is not, so a_w = 0 for every w.
   So e^w = t^{α_w}, and w ↦ α_w is injective on S, with α_w = 0 only for w = 0.
5. *Count.* Put E_w = Q(e^w) − Q(0) for w ∈ S*. As a number, E_w = f(w) − λw − Q(0) lies in the Q̄-span of
   {1} ∪ B, which has dimension at most 1 + |B|.
6. *Independence.* The numbers 1 and E_w (w ∈ S*) are Q̄-linearly independent. Suppose c + Σ c_w E_w = 0 with
   c_w not all zero. Each E_w = Σ_{j=1}^{D} q_j t^{jα_w} is a Laurent polynomial in t, and t is algebraically
   independent over Q̄, so the identity is formal. Among the w with c_w ≠ 0 pick w* with |α_{w*}|₁ largest. The
   monomial t^{Dα_{w*}} occurs in E_w only if jα_w = Dα_{w*} with 1 ≤ j ≤ D; then
   D|α_{w*}|₁ = j|α_w|₁ ≤ j|α_{w*}|₁ forces j = D and α_w = α_{w*}, so w = w*. It does not occur in the constant
   c. Its coefficient c_{w*} q_D is therefore 0, which is absurd. So all c_w = 0, and then c = 0.
7. By steps 5 and 6, |S*| + 1 ≤ |B| + 1. As B ⊆ S*, B = S*, and {T} ∪ S* is the basis. The statement with π
   follows by SC once more (ExpDust/Linear.lean), since e^w is a root of Q(X) − (f(w) − λw). ∎

## In Lean

`ExpDust/Periodic.lean`, with `fmap lam Q w = lam * w + Q.eval (exp w)`:
- `periodic_linearIndependent`, `periodic_algebraicIndependent`: the theorem, for a finite family closed under
  the map up to 0 (`hcl`), each point with some n such that f^[n] z = z and λⁿ ≠ 1 (`hper`);
- `periodTwo_linearIndependent`, `periodTwo_algebraicIndependent`: points of period 1 or 2, λ ≠ ±1;
- `periodicPoints_linearIndepOn`, `periodicPoints_pi_algebraicIndependent`: all non-zero periodic points, λ not
  a root of unity;
- `two_pi_I_not_mem_nonzeroPeriodicPoints`, `pi_not_mem_nonzeroPeriodicPoints`: neither is periodic;
- `fmap_one_add`, `fmap_neg_one_swap`: the relations at λ = ±1, no conjecture.

Step 6 is `expPoly_linearIndependent`: the identity is multiplied by a monomial t^{L·1} so that every exponent is
non-negative, and the coefficient of the shifted t^{Dα_{w*}} is read off in `MvPolynomial`. Step 7 uses
`linearIndependent_le_span'`. All depend on `propext`, `Classical.choice` and `Quot.sound` only.

## Sources

Searched 2026-12-20 for periodic points and cycles under SC: nothing found beyond what FIXED.md lists. The
fixed-point case is Marker 2006, Theorem 3.3 without π. Theorem A of diaz-modulus-lean (exp, every period) and
ExpDust/Family.lean (κeʷ + c) are the cases λ = 0, D = 1.

For period two of eʷ, D'Aquino–Fornasiero–Terzo, Trans. AMS 370 (2018), arXiv:1602.02016, Theorem 4.1
(existence of a generic solution of p(z, e^{e^z}) = 0, under SC) contains, in Case 1 of its proof, the step
"w and eʷ ℚ-independent ⇒ trdeg(w, eʷ) = 2" for the equation e^{e^w} = w; it does not state the result for
2-cycles, nor anything with π or 2πi. Their 2021 paper (Israel J. Math., arXiv:1909.10241) gives, under SC,
existence of n-cycles with algebraically independent points when λⁿ ≠ 1 (the cycle variety has dominant
projections); the theorem here is about every cycle. Both checked at the source.

## Referees

Two blind referees (2026-12-20) found the proof correct
and all Lean statements faithful, and scored it 2/5: each step is a standard SC move, and the affine shape of f
makes it easier than Marker's Theorem 3.3. Found in print: only the fixed points of eᶻ without π or 2πi
(Pellarin, JTNB 29 (2017) p. 846; Waldschmidt, slides "On Schanuel's conjecture, elliptic and quasi-elliptic
functions", 2025, slide 10). Not found in the sources they opened: the theorem for general periods and general
λ, Q, and the forms with 2πi and π. Their notes are in: the λ = ±1 relations without 2πi, the maximum in step 6
taken over the w with c_w ≠ 0, and the by-products 2πi ∉ S and π ∉ S (`two_pi_I_not_mem_nonzeroPeriodicPoints`,
`pi_not_mem_nonzeroPeriodicPoints`).
