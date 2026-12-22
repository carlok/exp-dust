module

public import ExpDust.FixedPoints

/-! # Periodic points of `w ↦ λ·w + Q(exp w)`

Take `λ` algebraic and `Q` non-constant with algebraic coefficients. Under Schanuel's conjecture:

* `periodic_linearIndependent`, `periodic_algebraicIndependent`: a finite family of non-zero periodic points,
  closed under the map up to `0`, each of a period `n` with `λ^n ≠ 1`, is `ℚ`-linearly independent together
  with `2πi`, and algebraically independent together with `π`.
* `periodTwo_linearIndependent`, `periodTwo_algebraicIndependent`: the case of points of period one or two,
  for `λ ≠ ±1`.
* `periodicPoints_linearIndepOn`, `periodicPoints_pi_algebraicIndependent`: if `λ` is not a root of unity
  (`λ = 0` included), all non-zero periodic points at once; `two_pi_I_not_mem_nonzeroPeriodicPoints` and
  `pi_not_mem_nonzeroPeriodicPoints` say that `2πi` and `π` are not among them, so neither `insert` is idle.

The hypothesis `λ^n ≠ 1` is needed for `λ = ±1`, with no conjecture: `fmap_one_add` (for `λ = 1`, `z` and
`z + 2πi` are periodic together) and `fmap_neg_one_swap` (for `λ = −1`, a fixed point `z` gives the two-cycle
`{z + 2πik, z − 2πik}`). For roots of unity of order at least three the question is left open.

The proof: by telescoping, a point of period `n` with `λ^n ≠ 1` is algebraic over the exponentials of its
cycle; Schanuel's conjecture then makes `2πi` and the exponentials `t` of a basis algebraically independent,
which removes `2πi` from every coordinate; finally the numbers `Q(t^α) − Q(0)` are linearly independent over
`Q̄` for distinct exponent vectors `α` (`expPoly_linearIndependent`), and they lie in a space of dimension
one more than the basis, so the basis is everything. The fixed points of `ExpDust.FixedPoints` are the case
`n = 1`. Proof by hand: `research/PERIODIC.md`.

Written by Claude (Anthropic). -/

public section

open Complex Set Polynomial Diaz Diaz.Consequences Diaz.Consequences.ModTwoPiI

namespace ExpDust.Periodic

/-- The map `w ↦ λ·w + Q(exp w)`. -/
@[expose] noncomputable def fmap (lam : ℂ) (Q : ℂ[X]) (w : ℂ) : ℂ := lam * w + Q.eval (exp w)

/-- A root of a nonzero polynomial whose coefficients are algebraic over `A` is algebraic over `A`. -/
private theorem isAlgebraic_of_root {A : Subalgebra ℚ ℂ} {p : Polynomial ℂ} (hp : p ≠ 0)
    (hco : ∀ n, IsAlgebraic A (p.coeff n)) {x : ℂ} (hx : p.eval x = 0) : IsAlgebraic A x := by
  let B : Subalgebra A ℂ := Subalgebra.algebraicClosure A ℂ
  have hmem : ∀ n, p.coeff n ∈ B := fun n => hco n
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (f := algebraMap B ℂ) p).mp
    ((Polynomial.lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨p.coeff n, hmem n⟩, rfl⟩)
  have hB : IsAlgebraic B x := by
    refine ⟨q, ?_, ?_⟩
    · rintro rfl; exact hp (by rw [← hq, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq]; exact hx
  exact hB.restrictScalars A

private theorem range_elim {κ : Type*} (c : ℂ) (w : κ → ℂ) :
    range (fun o : Option κ => o.elim c w) = insert c (range w) := by
  ext x
  simp only [mem_range, mem_insert_iff, Option.exists, Option.elim_none, Option.elim_some]
  constructor
  · rintro (h | ⟨k, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨k, h⟩
  · rintro (h | ⟨k, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨k, h⟩

/-- Clearing denominators in a finite family of rationals. -/
private theorem exists_common_den {α : Type*} [Fintype α] (q : α → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ a : α → ℤ, ∀ i, (N : ℚ) * q i = a i := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).pos,
    fun i => (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), fun i => ?_⟩
  push_cast
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ((q j).den : ℚ)) (Finset.mem_univ i),
    ← Rat.mul_den_eq_num]
  ring

private theorem alg_zpow {R : Type*} [CommRing R] [Algebra R ℂ] [NoZeroDivisors R] {x : ℂ}
    (hx : IsAlgebraic R x) (n : ℤ) : IsAlgebraic R (x ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hx.pow n
  · rw [zpow_negSucc]; exact (hx.pow _).inv

private theorem alg_eval {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra R ℂ] [IsScalarTower ℚ R ℂ]
    [NoZeroDivisors R] [Nontrivial R] (hinj : Function.Injective (algebraMap ℚ R)) {Q : ℂ[X]}
    (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) {x : ℂ} (hx : IsAlgebraic R x) : IsAlgebraic R (Q.eval x) := by
  rw [eval_eq_sum_range]
  refine Finset.sum_induction _ (IsAlgebraic R) (fun _ _ ha hb => ha.add hb) isAlgebraic_zero
    fun i _ => ((hQ i).extendScalars hinj).mul (hx.pow i)

/-- **Telescoping.** `f^m(w) − λ^m·w` is algebraic over anything the exponentials of the orbit are. -/
private theorem iterate_sub_alg {s : Set ℂ} {lam : ℂ} {Q : ℂ[X]} (hlam : IsAlgebraic ℚ lam)
    (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) {w : ℂ}
    (hexp : ∀ k, IsAlgebraic (Algebra.adjoin ℚ s) (exp ((fmap lam Q)^[k] w))) (m : ℕ) :
    IsAlgebraic (Algebra.adjoin ℚ s) ((fmap lam Q)^[m] w - lam ^ m * w) := by
  induction m with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, sub_self]; exact isAlgebraic_zero
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h : fmap lam Q ((fmap lam Q)^[m] w) - lam ^ (m + 1) * w =
        lam * ((fmap lam Q)^[m] w - lam ^ m * w) + Q.eval (exp ((fmap lam Q)^[m] w)) := by
      simp only [fmap]; ring
    rw [h]
    exact ((Fork.alg_ofQ hlam).mul ih).add (alg_eval (algebraMap ℚ _).injective hQ (hexp m))

/-- A periodic point of period `n`, with `λ^n ≠ 1`, is algebraic over the exponentials of its orbit. -/
private theorem periodic_alg {s : Set ℂ} {lam : ℂ} {Q : ℂ[X]} (hlam : IsAlgebraic ℚ lam)
    (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) {w : ℂ} {n : ℕ} (hn : (fmap lam Q)^[n] w = w)
    (hln : lam ^ n ≠ 1) (hexp : ∀ k, IsAlgebraic (Algebra.adjoin ℚ s) (exp ((fmap lam Q)^[k] w))) :
    IsAlgebraic (Algebra.adjoin ℚ s) w := by
  have h := iterate_sub_alg hlam hQ hexp n
  rw [hn, show w - lam ^ n * w = (1 - lam ^ n) * w by ring] at h
  have h1 : (1 : ℂ) - lam ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm hln)
  have := (Fork.alg_ofQ (s := s) (isAlgebraic_one.sub (hlam.pow n)).inv).mul h
  rwa [inv_mul_cancel_left₀ h1] at this

/-- **The exponential polynomials are independent.** For distinct non-zero exponent vectors `α i`, the numbers
`1` and `∑_{j ≤ D} c_j (t^{α i})^{j+1}` are linearly independent over `K` when `t` is algebraically independent
over `K` and `c_D ≠ 0`. -/
private theorem expPoly_linearIndependent {κ ι : Type*} [Fintype κ] [Fintype ι]
    {K : IntermediateField ℚ ℂ} {t : κ → ℂ} (ht : AlgebraicIndependent K t)
    (α : ι → κ → ℤ) (hinj : Function.Injective α) (hne : ∀ i, α i ≠ 0) (D : ℕ) (c : ℕ → K)
    (hc : c D ≠ 0) :
    LinearIndependent K (fun o : Option ι => o.elim 1
      (fun i => ∑ j ∈ Finset.range (D + 1), (c j : ℂ) * (∏ k, t k ^ α i k) ^ (j + 1))) := by
  classical
  have ht0 : ∀ k, t k ≠ 0 := fun k => ht.ne_zero k
  set ν : ι → ℤ := fun i => ∑ k, |α i k| with hν
  have hν0 : ∀ i, 0 ≤ ν i := fun i => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hle : ∀ i k, |α i k| ≤ ν i := fun i k =>
    Finset.single_le_sum (f := fun k => |α i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have hνpos : ∀ i, 0 < ν i := by
    intro i
    rcases (hν0 i).lt_or_eq with h | h
    · exact h
    · exfalso; apply hne i; funext k
      have h1 := hle i k
      rw [← h] at h1
      exact abs_nonpos_iff.mp h1
  set L : ℤ := (D + 1) * ∑ i, ν i with hL
  have hνL : ∀ i, ν i ≤ ∑ i, ν i := fun i =>
    Finset.single_le_sum (f := ν) (fun _ _ => hν0 _) (Finset.mem_univ i)
  have hpos : ∀ i k (j : ℕ), j ≤ D → 0 ≤ ((j : ℤ) + 1) * α i k + L := by
    intro i k j hj
    have h1 := hle i k
    have h2 := hνL i
    have h3 := neg_abs_le (α i k)
    have h4 : ((j : ℤ) + 1) ≤ D + 1 := by exact_mod_cast Nat.succ_le_succ hj
    have h5 : (0 : ℤ) ≤ (j : ℤ) + 1 := by positivity
    have h6 := abs_nonneg (α i k)
    nlinarith
  -- exponents, shifted to be non-negative
  let e : ι → ℕ → (κ →₀ ℕ) := fun i j =>
    Finsupp.equivFunOnFinite.symm (fun k => (((j : ℤ) + 1) * α i k + L).toNat)
  let e0 : κ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => L.toNat)
  have he : ∀ i i' j j', j ≤ D → j' ≤ D → e i j = e i' j' →
      ∀ k, ((j : ℤ) + 1) * α i k = ((j' : ℤ) + 1) * α i' k := by
    intro i i' j j' hj hj' h k
    have h1 : (((j : ℤ) + 1) * α i k + L).toNat = (((j' : ℤ) + 1) * α i' k + L).toNat :=
      DFunLike.congr_fun h k
    have h2 := hpos i k j hj
    have h3 := hpos i' k j' hj'
    omega
  have he0 : ∀ i j, j ≤ D → e i j ≠ e0 := by
    intro i j hj h
    apply hne i; funext k
    have h1 : (((j : ℤ) + 1) * α i k + L).toNat = L.toNat := DFunLike.congr_fun h k
    have h2 := hpos i k j hj
    have hL0 : 0 ≤ L := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hν0 i)
    have h3 : ((j : ℤ) + 1) * α i k = 0 := by omega
    have h4 : ((j : ℤ) + 1) ≠ 0 := by positivity
    simpa using (mul_eq_zero.mp h3).resolve_left h4

  have hL0 : 0 ≤ L := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hν0 i)
  have hmon : ∀ (m : κ →₀ ℕ) (a : K),
      MvPolynomial.aeval t (MvPolynomial.monomial m a) = (a : ℂ) * ∏ k, t k ^ m k := by
    intro m a
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
    · rfl
    · intro k; exact pow_zero _
  set M : ℂ := ∏ k, t k ^ L with hM
  have hval : ∀ i j, j ≤ D → ∏ k, t k ^ (e i j k) = (∏ k, t k ^ α i k) ^ (j + 1) * M := by
    intro i j hj
    rw [hM, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    show t k ^ (((j : ℤ) + 1) * α i k + L).toNat = _
    rw [← zpow_natCast, Int.toNat_of_nonneg (hpos i k j hj), zpow_add₀ (ht0 k),
      ← zpow_natCast (t k ^ α i k), ← zpow_mul]
    congr 2; push_cast; ring
  have hval0 : ∏ k, t k ^ (e0 k) = M := by
    rw [hM]
    refine Finset.prod_congr rfl fun k _ => ?_
    show t k ^ L.toNat = _
    rw [← zpow_natCast, Int.toNat_of_nonneg hL0]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ o, g o • (fun o : Option ι => o.elim 1
      (fun i => ∑ j ∈ Finset.range (D + 1), (c j : ℂ) * (∏ k, t k ^ α i k) ^ (j + 1))) o =
      (g none : ℂ) + ∑ i, ∑ j ∈ Finset.range (D + 1),
        ((g (some i) : ℂ) * (c j : ℂ)) * (∏ k, t k ^ α i k) ^ (j + 1) := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Algebra.smul_def, IntermediateField.algebraMap_apply,
      mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let Pol : MvPolynomial κ K := MvPolynomial.monomial e0 (g none) +
    ∑ i, ∑ j ∈ Finset.range (D + 1), MvPolynomial.monomial (e i j) (g (some i) * c j)
  have haeval : MvPolynomial.aeval t Pol = M * ∑ o, g o • (fun o : Option ι => o.elim 1
      (fun i => ∑ j ∈ Finset.range (D + 1), (c j : ℂ) * (∏ k, t k ^ α i k) ^ (j + 1))) o := by
    rw [hsum]
    simp only [Pol, map_add, map_sum, hmon, hval0]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hval i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      push_cast; ring
  have hPol : Pol = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp ht
    rw [haeval, hg, mul_zero, map_zero]
  have hsome : ∀ i, g (some i) = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0⟩ := hcon
    set s := Finset.univ.filter (fun i => g (some i) ≠ 0) with hs
    obtain ⟨i₁, hi₁s, hmax⟩ := s.exists_max_image ν ⟨i0, by simp [hs, hi0]⟩
    have hg₁ : g (some i₁) ≠ 0 := (Finset.mem_filter.mp hi₁s).2
    have claim : ∀ i j, j ≤ D → g (some i) ≠ 0 → e i j = e i₁ D → i = i₁ ∧ j = D := by
      intro i j hj hgi h
      have hk := he i i₁ j D hj le_rfl h
      have hj0 : (0 : ℤ) ≤ (j : ℤ) + 1 := by positivity
      have hD0 : (0 : ℤ) ≤ (D : ℤ) + 1 := by positivity
      have hn : ((j : ℤ) + 1) * ν i = ((D : ℤ) + 1) * ν i₁ := by
        simp only [hν, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← abs_of_nonneg hj0, ← abs_mul, hk k, abs_mul, abs_of_nonneg hD0]
      have hmx := hmax i (by simp [hs, hgi])
      have hp := hνpos i₁
      have hjle : (j : ℤ) ≤ D := by exact_mod_cast hj
      have hprod := mul_nonneg hj0 (sub_nonneg.mpr hmx)
      have hDj : (D : ℤ) ≤ j := by nlinarith
      have hjD : j = D := by omega
      refine ⟨hinj (funext fun k => ?_), hjD⟩
      have h4 : ((D : ℤ) + 1) ≠ 0 := by positivity
      have := hk k
      rw [hjD] at this
      exact mul_left_cancel₀ h4 this
    have hcoef : Pol.coeff (e i₁ D) = g (some i₁) * c D := by
      have hadd : ∀ (p q : MvPolynomial κ K) m, (p + q).coeff m = p.coeff m + q.coeff m := fun p q m => by simp
      simp only [Pol, hadd, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [ite_eq_right (fun h => he0 i₁ D le_rfl h), zero_add, Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single D]
        · rw [ite_eq_left rfl]
        · intro j hj hjD
          refine ite_eq_right fun h => ?_
          exact hjD (claim i₁ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hg₁ h.symm).2
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j hj => ?_
        by_cases hgi : g (some i) = 0
        · simp [hgi]
        · refine ite_eq_right fun h => ?_
          exact hi (claim i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hgi h.symm).1
      · intro h; exact absurd (Finset.mem_univ i₁) h
    have hz : g (some i₁) * c D = 0 := by rw [← hcoef, hPol]; rfl
    exact mul_ne_zero hg₁ hc hz
  intro o
  rcases o with _ | i
  · rw [hsum] at hg
    simp only [hsome, ZeroMemClass.coe_zero, zero_mul, Finset.sum_const_zero, add_zero] at hg
    exact_mod_cast hg
  · exact hsome i

variable {lam : ℂ} {Q : ℂ[X]}

/-- **The count.** If the periodic points `z i` lie in the span of `2πi` and of an independent subfamily `w` of
them, there are no more of them than of the `w k`. -/
private theorem core (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (z : ι → ℂ) (hinj : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hper : ∀ i, ∃ n, (fmap lam Q)^[n] (z i) = z i ∧ lam ^ n ≠ 1)
    (hcl : ∀ i m, (fmap lam Q)^[m] (z i) = 0 ∨ ∃ j, (fmap lam Q)^[m] (z i) = z j)
    (w : κ → ℂ) (hwz : ∀ k, ∃ i, w k = z i)
    (hli : LinearIndependent ℚ (fun o : Option κ => o.elim (2 * Real.pi * I) w))
    (hspan : ∀ i, z i ∈ Submodule.span ℚ (insert (2 * Real.pi * I) (range w))) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  set c : ℂ := 2 * Real.pi * I with hc_def
  -- integer coordinates
  have hcoord : ∀ i, ∃ q : Option κ → ℚ, z i = q none • c + ∑ k, q (some k) • w k := by
    intro i
    obtain ⟨q0, y, hy, hzy⟩ := Submodule.mem_span_insert.mp (hspan i)
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
    exact ⟨fun o => o.elim q0 q, by rw [hzy, ← hq]; rfl⟩
  choose q hq using hcoord
  obtain ⟨N, hN, a, ha⟩ := exists_common_den (fun p : ι × Option κ => q p.1 p.2)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNz : ∀ i, (N : ℂ) * z i = a (i, none) * c + ∑ k, (a (i, some k) : ℂ) * w k := by
    intro i
    have h0 : (N : ℂ) * (q i none : ℂ) = a (i, none) := by exact_mod_cast ha (i, none)
    rw [hq i, mul_add, Rat.smul_def, ← mul_assoc, h0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (N : ℂ) * (q i (some k) : ℂ) = a (i, some k) := by exact_mod_cast ha (i, some k)
    rw [Rat.smul_def, ← mul_assoc, h1]
  -- the exponentials `t k = exp (w k / N)`
  set t : κ → ℂ := fun k => exp (w k / N) with ht_def
  set ζ : ι → ℂ := fun i => exp (c / N) ^ (a (i, none)) with hζ
  have hez : ∀ i, exp (z i) = ζ i * ∏ k, t k ^ a (i, some k) := by
    intro i
    have h : z i = (a (i, none) : ℂ) * (c / N) + ∑ k, (a (i, some k) : ℂ) * (w k / N) := by
      apply mul_left_cancel₀ hN0
      rw [hNz, mul_add, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
    rw [h, exp_add, exp_intCast_mul, exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun k _ => exp_intCast_mul _ _
  have hζalg : ∀ i, IsAlgebraic ℚ (ζ i) := fun i => by
    refine alg_zpow (IsAlgebraic.of_pow hN ?_) _
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hN0, hc_def, exp_two_pi_mul_I]; exact isAlgebraic_one
  have hexpS : ∀ s : Set ℂ, (∀ k, t k ∈ s) → ∀ i, IsAlgebraic (Algebra.adjoin ℚ s) (exp (z i)) := by
    intro s hs i
    rw [hez i]
    refine (Fork.alg_ofQ (hζalg i)).mul ?_
    exact Finset.prod_induction _ (IsAlgebraic _) (fun _ _ ha hb => ha.mul hb) isAlgebraic_one
      fun k _ => alg_zpow (Fork.alg_mem (hs k)) _
  have hzS : ∀ s : Set ℂ, (∀ k, t k ∈ s) → ∀ i, IsAlgebraic (Algebra.adjoin ℚ s) (z i) := by
    intro s hs i
    obtain ⟨n, hn, hln⟩ := hper i
    refine periodic_alg hlam hQ hn hln fun m => ?_
    rcases hcl i m with h | ⟨j, h⟩
    · rw [h, exp_zero]; exact isAlgebraic_one
    · rw [h]; exact hexpS s hs j
  -- Schanuel: `2πi` and the `t k` are algebraically independent
  set x : Option κ → ℂ := fun o => o.elim c (fun k => w k / N) with hx_def
  set yv : Option κ → ℂ := fun o => o.elim c t with hyv_def
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let u : Option κ → ℚˣ := fun o => o.elim 1 (fun _ => Units.mk0 (N : ℚ)⁻¹ (inv_ne_zero hNq))
  have hxu : x = u • (fun o : Option κ => o.elim c w) := by
    funext o
    rcases o with _ | k
    · simp [hx_def, u]
    · show w k / N = (u (some k)) • w k
      rw [Units.smul_def]
      show w k / N = ((N : ℚ)⁻¹ : ℚ) • w k
      rw [Rat.smul_def]; push_cast; ring
  have hlix : LinearIndependent ℚ x := hxu ▸ hli.units_smul u
  have hind : AlgebraicIndependent ℚ yv := by
    refine schanuel_fintype hS x yv hlix (fun o => ?_) (fun o => ?_)
    · rcases o with _ | k
      · exact Fork.alg_mem ⟨none, rfl⟩
      · show IsAlgebraic _ (w k / N)
        obtain ⟨i, hi⟩ := hwz k
        rw [hi, div_eq_mul_inv]
        exact (hzS (range yv) (fun k => ⟨some k, rfl⟩) i).mul (Fork.alg_ofQ (isAlgebraic_natCast (R := ℚ) N).inv)
    · rcases o with _ | k
      · show IsAlgebraic _ (exp c)
        rw [hc_def, exp_two_pi_mul_I]; exact isAlgebraic_one
      · exact Fork.alg_mem ⟨some k, rfl⟩
  obtain ⟨ht, hcT⟩ := AlgebraicIndependent.option_iff.mp hind
  -- no `2πi` in the coordinates
  have hst : ∀ k, t k ∈ range t := fun k => ⟨k, rfl⟩
  have ha0 : ∀ i, a (i, none) = 0 := by
    intro i
    by_contra h0
    have h0' : (a (i, none) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h0
    apply hcT
    have hc' : c = (a (i, none) : ℂ)⁻¹ * ((N : ℂ) * z i - ∑ k, (a (i, some k) : ℂ) * w k) := by
      rw [hNz i, add_sub_cancel_right, inv_mul_cancel_left₀ h0']
    rw [hc']
    refine (Fork.alg_ofQ (isAlgebraic_intCast _).inv).mul
      (((Fork.alg_ofQ (isAlgebraic_natCast _)).mul (hzS _ hst i)).sub ?_)
    refine Finset.sum_induction _ (IsAlgebraic _) (fun _ _ ha hb => ha.add hb) isAlgebraic_zero
      fun k _ => (Fork.alg_ofQ (isAlgebraic_intCast _)).mul ?_
    obtain ⟨j, hj⟩ := hwz k
    rw [hj]; exact hzS _ hst j
  set α : ι → κ → ℤ := fun i k => a (i, some k) with hα
  have hNz' : ∀ i, (N : ℂ) * z i = ∑ k, (α i k : ℂ) * w k := fun i => by
    rw [hNz i, ha0 i]; simp [hα]
  have hez' : ∀ i, exp (z i) = ∏ k, t k ^ α i k := fun i => by
    rw [hez i]; simp [hζ, ha0 i, hα]
  have hαinj : Function.Injective α := by
    intro i j h
    apply hinj
    apply mul_left_cancel₀ hN0
    rw [hNz' i, hNz' j, h]
  have hαne : ∀ i, α i ≠ 0 := by
    intro i h
    apply hz0 i
    have h1 := hNz' i
    rw [h] at h1
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hN0
  -- the count, over the algebraic numbers
  let K : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ
  have htK : AlgebraicIndependent K t := ht.algebraicClosure
  have hK : ∀ y : ℂ, IsAlgebraic ℚ y → y ∈ K := fun y hy => mem_algebraicClosure_iff.mpr hy
  set D := Q.natDegree - 1 with hD
  have hD1 : D + 1 = Q.natDegree := by omega
  let cK : ℕ → K := fun j => ⟨Q.coeff (j + 1), hK _ (hQ _)⟩
  have hcK : cK D ≠ 0 := by
    intro h
    have h1 : Q.coeff (D + 1) = 0 := congrArg Subtype.val h
    rw [hD1] at h1
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQd
    exact hQ0 (Polynomial.leadingCoeff_eq_zero.mp h1)
  have hliE := expPoly_linearIndependent htK α hαinj hαne D cK hcK
  set v : Option ι → ℂ := fun o => o.elim 1
    (fun i => ∑ j ∈ Finset.range (D + 1), (cK j : ℂ) * (∏ k, t k ^ α i k) ^ (j + 1)) with hv_def
  set uw : Option κ → ℂ := fun o => o.elim 1 w with huw
  have hv : ∀ i, v (some i) = Q.eval (exp (z i)) - Q.coeff 0 := by
    intro i
    show ∑ j ∈ Finset.range (D + 1), (cK j : ℂ) * (∏ k, t k ^ α i k) ^ (j + 1) = _
    conv_rhs => rw [eval_eq_sum_range, ← hD1, Finset.sum_range_succ']
    rw [hez']
    simp [cK]
  have hsmul : ∀ (y : ℂ), IsAlgebraic ℚ y → ∀ p ∈ Submodule.span K (range uw),
      y * p ∈ Submodule.span K (range uw) := by
    intro y hy p hp
    have : y * p = (⟨y, hK y hy⟩ : K) • p := by rw [Algebra.smul_def]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hp
  have hzspan : ∀ j, z j ∈ Submodule.span K (range uw) := by
    intro j
    have h : z j = ∑ k, ((α j k : ℂ) / N) * w k := by
      apply mul_left_cancel₀ hN0
      rw [hNz' j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
    rw [h]
    refine Submodule.sum_mem _ fun k _ => hsmul _ ?_ _ (Submodule.subset_span ⟨some k, rfl⟩)
    rw [div_eq_mul_inv]; exact (isAlgebraic_intCast _).mul (isAlgebraic_natCast _).inv
  have h1span : (1 : ℂ) ∈ Submodule.span K (range uw) := Submodule.subset_span ⟨none, rfl⟩
  have hEspan : range v ⊆ Submodule.span K (range uw) := by
    rintro _ ⟨o, rfl⟩
    rcases o with _ | i
    · exact h1span
    · rw [hv i]
      have hf : Q.eval (exp (z i)) = fmap lam Q (z i) - lam * z i := by simp only [fmap]; ring
      have hfz : fmap lam Q (z i) ∈ Submodule.span K (range uw) := by
        rcases hcl i 1 with h | ⟨j, h⟩
        · rw [Function.iterate_one] at h; rw [h]; exact Submodule.zero_mem _
        · rw [Function.iterate_one] at h; rw [h]; exact hzspan j
      rw [hf, show Q.coeff 0 = Q.coeff 0 * 1 by ring]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ hfz (hsmul _ hlam _ (hzspan i)))
        (hsmul _ (hQ 0) _ h1span)
  have hcard := linearIndependent_le_span' v hliE (range uw) hEspan
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_option] at hcard
  have h2 : Fintype.card (range uw) ≤ Fintype.card (Option κ) := Fintype.card_range_le uw
  rw [Fintype.card_option] at h2
  omega

/-- **Periodic points.** Under Schanuel's conjecture, a finite family of non-zero periodic points of
`w ↦ λ·w + Q(exp w)`, closed under the map up to `0`, each of a period `n` with `λ^n ≠ 1`, is `ℚ`-linearly
independent together with `2πi`. -/
theorem periodic_linearIndependent (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hinj : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hper : ∀ i, ∃ n, (fmap lam Q)^[n] (z i) = z i ∧ lam ^ n ≠ 1)
    (hcl : ∀ i m, (fmap lam Q)^[m] (z i) = 0 ∨ ∃ j, (fmap lam Q)^[m] (z i) = z j) :
    LinearIndependent ℚ (fun o : Option ι => o.elim (2 * Real.pi * I) z) := by
  classical
  set c : ℂ := 2 * Real.pi * I with hc_def
  have hc0 : c ≠ 0 := two_pi_I_ne_zero
  have hsc : LinearIndepOn ℚ id ({c} : Set ℂ) := by
    rw [linearIndepOn_singleton_iff]; exact hc0
  obtain ⟨b, hbt, hcb, htb, hb⟩ := exists_linearIndepOn_id_extension hsc
    (Set.singleton_subset_iff.mpr (mem_insert c (range z)))
  have hbfin : b.Finite := (Set.toFinite (insert c (range z))).subset hbt
  let sB : Set ℂ := {x | x ∈ b ∧ x ≠ c}
  have hsB : sB.Finite := hbfin.subset fun x hx => hx.1
  let κ := ↥sB
  have : Fintype κ := hsB.fintype
  let w : κ → ℂ := Subtype.val
  have hwz : ∀ k, ∃ i, w k = z i := by
    intro k
    rcases hbt k.2.1 with h | ⟨i, hi⟩
    · exact absurd h k.2.2
    · exact ⟨i, hi.symm⟩
  have hcw : c ∉ range w := by rintro ⟨k, hk⟩; exact k.2.2 hk
  have hrw : insert c (range w) = b := by
    ext x
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact hcb rfl
      · exact k.2.1
    · intro hx
      by_cases h : x = c
      · exact Or.inl h
      · exact Or.inr ⟨⟨x, hx, h⟩, rfl⟩
  have hinjE : Function.Injective (fun o : Option κ => o.elim c w) := by
    rintro (_ | a) (_ | b') h
    · rfl
    · exact absurd ⟨b', h.symm⟩ hcw
    · exact absurd ⟨a, h⟩ hcw
    · exact congrArg some (Subtype.ext h)
  have hli : LinearIndependent ℚ (fun o : Option κ => o.elim c w) :=
    (linearIndepOn_id_range_iff hinjE).mp (by rw [range_elim, hrw]; exact hb)
  have hspan : ∀ i, z i ∈ Submodule.span ℚ (insert c (range w)) := fun i => by
    rw [hrw]; exact htb (mem_insert_of_mem _ ⟨i, rfl⟩)
  have hcard := core hS hlam hQ hQd z hinj hz0 hper hcl w hwz hli hspan
  -- every `z i` is some `w k`
  choose g hg using hwz
  have hginj : Function.Injective g := fun k k' h => Subtype.ext (show w k = w k' by rw [hg k, hg k', h])
  have hgbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hginj, le_antisymm (Fintype.card_le_of_injective g hginj) hcard⟩
  have hzw : range z = range w := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := hgbij.2 i
      exact ⟨k, by rw [hg k, hk]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨g k, (hg k).symm⟩
  have hcz : c ∉ range z := hzw ▸ hcw
  have hinjZ : Function.Injective (fun o : Option ι => o.elim c z) := by
    rintro (_ | a) (_ | b') h
    · rfl
    · exact absurd ⟨b', h.symm⟩ hcz
    · exact absurd ⟨a, h⟩ hcz
    · exact congrArg some (hinj h)
  exact (linearIndepOn_id_range_iff hinjZ).mp (by rw [range_elim, hzw, hrw]; exact hb)

/-- **With `π`.** The same family, together with `π`, is algebraically independent over `ℚ`. -/
theorem periodic_algebraicIndependent (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hinj : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hper : ∀ i, ∃ n, (fmap lam Q)^[n] (z i) = z i ∧ lam ^ n ≠ 1)
    (hcl : ∀ i m, (fmap lam Q)^[m] (z i) = 0 ∨ ∃ j, (fmap lam Q)^[m] (z i) = z j) :
    AlgebraicIndependent ℚ (withPi z) := by
  refine Linear.algebraicIndependent_of_linearIndependent hS z
    (periodic_linearIndependent hS hlam hQ hQd z hinj hz0 hper hcl) fun i => ?_
  have hfz : IsAlgebraic (Algebra.adjoin ℚ (range (withPi z))) (fmap lam Q (z i)) := by
    rcases hcl i 1 with h | ⟨j, h⟩
    · rw [Function.iterate_one] at h; rw [h]; exact isAlgebraic_zero
    · rw [Function.iterate_one] at h; rw [h]; exact Fork.alg_mem ⟨some j, rfl⟩
  have hzi : IsAlgebraic (Algebra.adjoin ℚ (range (withPi z))) (z i) := Fork.alg_mem ⟨some i, rfl⟩
  refine isAlgebraic_of_root (p := Q - Polynomial.C (fmap lam Q (z i) - lam * z i)) ?_ ?_ ?_
  · intro h0
    have h1 : Q = Polynomial.C (fmap lam Q (z i) - lam * z i) := sub_eq_zero.mp h0
    have h2 := hQd
    rw [h1, Polynomial.natDegree_C] at h2
    exact absurd h2 (lt_irrefl 0)
  · intro n
    by_cases hn : n = 0
    · subst hn
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero]
      exact (Fork.alg_ofQ (hQ 0)).sub (hfz.sub ((Fork.alg_ofQ hlam).mul hzi))
    · have hc0 : (Polynomial.C (fmap lam Q (z i) - lam * z i) : Polynomial ℂ).coeff n = 0 := by
        simp [Polynomial.coeff_C, hn]
      rw [Polynomial.coeff_sub, hc0, sub_zero]
      exact Fork.alg_ofQ (hQ n)
  · rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    simp only [fmap]; ring

private theorem periodTwo_hyps {ι : Type*} (hlam1 : lam ≠ 1) (hlam2 : lam ≠ -1) (z : ι → ℂ)
    (h2 : ∀ i, fmap lam Q (fmap lam Q (z i)) = z i)
    (hcl : ∀ i, fmap lam Q (z i) = 0 ∨ ∃ j, fmap lam Q (z i) = z j) :
    (∀ i, ∃ n, (fmap lam Q)^[n] (z i) = z i ∧ lam ^ n ≠ 1) ∧
      (∀ i m, (fmap lam Q)^[m] (z i) = 0 ∨ ∃ j, (fmap lam Q)^[m] (z i) = z j) := by
  have hsq : lam ^ 2 ≠ 1 := by
    intro h
    have h' : (lam - 1) * (lam + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact hlam1 (by linear_combination h1)
    · exact hlam2 (by linear_combination h1)
  have hit : ∀ i m, (fmap lam Q)^[m] (z i) = z i ∨ (fmap lam Q)^[m] (z i) = fmap lam Q (z i) := by
    intro i m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · rw [h]; exact Or.inr rfl
      · rw [h, h2]; exact Or.inl rfl
  refine ⟨fun i => ⟨2, h2 i, hsq⟩, fun i m => ?_⟩
  rcases hit i m with h | h
  · exact Or.inr ⟨i, h⟩
  · rw [h]; exact hcl i

/-- **Period two.** For `λ ≠ ±1`, non-zero points of period one or two, closed under the map up to `0`, are
`ℚ`-linearly independent together with `2πi`. -/
theorem periodTwo_linearIndependent (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hlam1 : lam ≠ 1) (hlam2 : lam ≠ -1) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree)
    {ι : Type*} [Fintype ι] (z : ι → ℂ) (hinj : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (h2 : ∀ i, fmap lam Q (fmap lam Q (z i)) = z i)
    (hcl : ∀ i, fmap lam Q (z i) = 0 ∨ ∃ j, fmap lam Q (z i) = z j) :
    LinearIndependent ℚ (fun o : Option ι => o.elim (2 * Real.pi * I) z) :=
  have h := periodTwo_hyps hlam1 hlam2 z h2 hcl
  periodic_linearIndependent hS hlam hQ hQd z hinj hz0 h.1 h.2

/-- **Period two, with `π`.** -/
theorem periodTwo_algebraicIndependent (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hlam1 : lam ≠ 1) (hlam2 : lam ≠ -1) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree)
    {ι : Type*} [Fintype ι] (z : ι → ℂ) (hinj : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (h2 : ∀ i, fmap lam Q (fmap lam Q (z i)) = z i)
    (hcl : ∀ i, fmap lam Q (z i) = 0 ∨ ∃ j, fmap lam Q (z i) = z j) :
    AlgebraicIndependent ℚ (withPi z) :=
  have h := periodTwo_hyps hlam1 hlam2 z h2 hcl
  periodic_algebraicIndependent hS hlam hQ hQd z hinj hz0 h.1 h.2

/-- **`λ = 1`: translates.** `w ↦ w + Q(exp w)` commutes with `w ↦ w + 2πik`, so `z` and `z + 2πik` are
periodic together, with the same period, and are `ℚ`-linearly dependent with `2πi`. No conjecture. -/
theorem fmap_one_add (Q : ℂ[X]) (w : ℂ) (k : ℤ) :
    fmap 1 Q (w + k * (2 * Real.pi * I)) = fmap 1 Q w + k * (2 * Real.pi * I) := by
  simp only [fmap, exp_add, exp_int_mul_two_pi_mul_I, mul_one, one_mul]; ring

/-- **`λ = −1`: two-cycles from a fixed point.** If `z` is fixed by `w ↦ −w + Q(exp w)`, the map exchanges
`z + 2πik` and `z − 2πik`. For `k ≠ 0` this is a two-cycle whose points differ by `4πik`. No conjecture. -/
theorem fmap_neg_one_swap {z : ℂ} (hz : fmap (-1) Q z = z) (k : ℤ) :
    fmap (-1) Q (z + k * (2 * Real.pi * I)) = z - k * (2 * Real.pi * I) ∧
      fmap (-1) Q (z - k * (2 * Real.pi * I)) = z + k * (2 * Real.pi * I) := by
  have hexp : ∀ s : ℤ, exp (z + s * (2 * Real.pi * I)) = exp z := fun s => by
    rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hQz : Q.eval (exp z) = 2 * z := by simp only [fmap] at hz; linear_combination hz
  have hm : z - k * (2 * Real.pi * I) = z + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  constructor
  · simp only [fmap]; rw [hexp, hQz]; ring
  · rw [hm]; simp only [fmap]; rw [hexp, hQz]; push_cast; ring

/-- The non-zero periodic points of `w ↦ λ·w + Q(exp w)`. -/
@[expose] def nonzeroPeriodicPoints (lam : ℂ) (Q : ℂ[X]) : Set ℂ :=
  {w | w ≠ 0 ∧ ∃ n, 0 < n ∧ (fmap lam Q)^[n] w = w}

/-- A finite set of non-zero periodic points sits in a finite one closed under the map up to `0`. -/
private theorem closure_finite {t : Set ℂ} (ht : t.Finite) (htP : t ⊆ nonzeroPeriodicPoints lam Q) :
    ∃ U : Set ℂ, U.Finite ∧ t ⊆ U ∧ U ⊆ nonzeroPeriodicPoints lam Q ∧
      ∀ x ∈ U, ∀ m, (fmap lam Q)^[m] x = 0 ∨ (fmap lam Q)^[m] x ∈ U := by
  classical
  set f := fmap lam Q
  have hn : ∀ w ∈ t, ∃ n, 0 < n ∧ f^[n] w = w := fun w hw => (htP hw).2
  choose! n hn0 hnw using hn
  refine ⟨{x | x ≠ 0 ∧ ∃ w ∈ t, ∃ m, f^[m] w = x}, ?_, ?_, ?_, ?_⟩
  · refine (ht.biUnion fun w _ => (Finset.range (n w)).finite_toSet.image (fun m => f^[m] w)).subset ?_
    rintro x ⟨_, w, hw, m, rfl⟩
    refine Set.mem_biUnion hw ⟨m % n w, Finset.mem_range.mpr (Nat.mod_lt _ (hn0 w hw)), ?_⟩
    exact (show Function.IsPeriodicPt f (n w) w from hnw w hw).iterate_mod_apply m
  · intro w hw
    exact ⟨(htP hw).1, w, hw, 0, rfl⟩
  · rintro x ⟨hx0, w, hw, m, rfl⟩
    refine ⟨hx0, n w, hn0 w hw, ?_⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hnw w hw]
  · rintro x ⟨_, w, hw, m, rfl⟩ m'
    rw [← Function.iterate_add_apply]
    by_cases h : f^[m' + m] w = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, w, hw, m' + m, rfl⟩

/-- **All periodic points.** If `λ` is not a root of unity, all non-zero periodic points of
`w ↦ λ·w + Q(exp w)`, together with `2πi`, are `ℚ`-linearly independent. -/
theorem periodicPoints_linearIndepOn (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hroot : ∀ n, 0 < n → lam ^ n ≠ 1) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) :
    LinearIndepOn ℚ id (insert (2 * Real.pi * I) (nonzeroPeriodicPoints lam Q)) := by
  classical
  refine linearIndepOn_of_finite _ fun t ht htf => ?_
  obtain ⟨U, hUf, htU, hUP, hUcl⟩ := closure_finite (lam := lam) (Q := Q) (htf.sdiff (s := t) (t := {2 * Real.pi * I}))
    (fun x hx => (ht hx.1).resolve_left hx.2)
  have : Fintype U := hUf.fintype
  have hli := periodic_linearIndependent hS hlam hQ hQd (fun x : U => (x : ℂ)) Subtype.val_injective
    (fun x => (hUP x.2).1)
    (fun x => by
      obtain ⟨n, hn0, hn⟩ := (hUP x.2).2
      exact ⟨n, hn, hroot n hn0⟩)
    (fun x m => by
      rcases hUcl x x.2 m with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨_, h⟩, rfl⟩)
  have hon := (linearIndepOn_id_range_iff hli.injective).mpr hli
  rw [range_elim, Subtype.range_coe] at hon
  refine hon.mono fun x hx => ?_
  by_cases h : x = 2 * Real.pi * I
  · exact Or.inl h
  · exact Or.inr (htU ⟨hx, h⟩)

/-- **All periodic points, with `π`.** If `λ` is not a root of unity, `π` and all non-zero periodic points
of `w ↦ λ·w + Q(exp w)` are algebraically independent over `ℚ`. -/
theorem periodicPoints_pi_algebraicIndependent (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hroot : ∀ n, 0 < n → lam ^ n ≠ 1) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) :
    AlgebraicIndependent ℚ ((↑) : ↥(insert (Real.pi : ℂ) (nonzeroPeriodicPoints lam Q)) → ℂ) := by
  classical
  refine algebraicIndependent_of_finite _ fun t ht htf => ?_
  obtain ⟨U, hUf, htU, hUP, hUcl⟩ := closure_finite (lam := lam) (Q := Q) (htf.sdiff (s := t) (t := {(Real.pi : ℂ)}))
    (fun x hx => (ht hx.1).resolve_left hx.2)
  have : Fintype U := hUf.fintype
  have hai := periodic_algebraicIndependent hS hlam hQ hQd (fun x : U => (x : ℂ)) Subtype.val_injective
    (fun x => (hUP x.2).1)
    (fun x => by
      obtain ⟨n, hn0, hn⟩ := (hUP x.2).2
      exact ⟨n, hn, hroot n hn0⟩)
    (fun x m => by
      rcases hUcl x x.2 m with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨_, h⟩, rfl⟩)
  have hr := hai.to_subtype_range
  have hrange : range (withPi (fun x : U => (x : ℂ))) = insert (Real.pi : ℂ) U := by
    rw [show withPi (fun x : U => (x : ℂ)) = fun o : Option U => o.elim (Real.pi : ℂ) (fun x : U => (x : ℂ))
      from rfl, range_elim, Subtype.range_coe]
  rw [hrange] at hr
  refine hr.mono fun x hx => ?_
  by_cases h : x = (Real.pi : ℂ)
  · exact Or.inl h
  · exact Or.inr (htU ⟨hx, h⟩)

/-- `2πi` is not a periodic point, when `λ` is not a root of unity. -/
theorem two_pi_I_not_mem_nonzeroPeriodicPoints (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hroot : ∀ n, 0 < n → lam ^ n ≠ 1) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) :
    (2 * Real.pi * I : ℂ) ∉ nonzeroPeriodicPoints lam Q := by
  classical
  intro hmem
  obtain ⟨U, hUf, htU, hUP, hUcl⟩ := closure_finite (lam := lam) (Q := Q) (Set.finite_singleton _)
    (Set.singleton_subset_iff.mpr hmem)
  have : Fintype U := hUf.fintype
  have hli := periodic_linearIndependent hS hlam hQ hQd (fun x : U => (x : ℂ)) Subtype.val_injective
    (fun x => (hUP x.2).1)
    (fun x => by
      obtain ⟨n, hn0, hn⟩ := (hUP x.2).2
      exact ⟨n, hn, hroot n hn0⟩)
    (fun x m => by
      rcases hUcl x x.2 m with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨_, h⟩, rfl⟩)
  have h := hli.injective (a₁ := none) (a₂ := some ⟨_, htU rfl⟩) rfl
  exact absurd h (by simp)

/-- `π` is not a periodic point, when `λ` is not a root of unity. -/
theorem pi_not_mem_nonzeroPeriodicPoints (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hroot : ∀ n, 0 < n → lam ^ n ≠ 1) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) :
    (Real.pi : ℂ) ∉ nonzeroPeriodicPoints lam Q := by
  classical
  intro hmem
  obtain ⟨U, hUf, htU, hUP, hUcl⟩ := closure_finite (lam := lam) (Q := Q) (Set.finite_singleton _)
    (Set.singleton_subset_iff.mpr hmem)
  have : Fintype U := hUf.fintype
  have hai := periodic_algebraicIndependent hS hlam hQ hQd (fun x : U => (x : ℂ)) Subtype.val_injective
    (fun x => (hUP x.2).1)
    (fun x => by
      obtain ⟨n, hn0, hn⟩ := (hUP x.2).2
      exact ⟨n, hn, hroot n hn0⟩)
    (fun x m => by
      rcases hUcl x x.2 m with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨_, h⟩, rfl⟩)
  have h := hai.injective (a₁ := none) (a₂ := some ⟨_, htU rfl⟩) rfl
  exact absurd h (by simp)

end ExpDust.Periodic
