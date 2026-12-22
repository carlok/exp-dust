module

public import ExpDust.Linear

/-! # Fixed points of `w ↦ λ·w + Q(exp w)`: which ones are tied together

Under Schanuel's conjecture, for algebraic `λ ≠ 1` and non-constant `Q` with algebraic coefficients, distinct
non-zero fixed points are `ℚ`-linearly independent together with `2πi` (`fixedPoints_linearIndependent`), hence
algebraically independent together with `π` (`fixedPoints_algebraicIndependent`). For `λ = 1` this fails: `z` and
`z + 2πi` are both fixed. Without `π` and `2πi`, the case `λ ≠ 1` is Theorem 3.3 of D. Marker, "A remark on
Zilber's pseudoexponentiation", J. Symbolic Logic 71 (2006), numbered as in the 2005 preprint, applied to
`p = (1 − λ)X − Q(Y)`; the proof here is different. Proof and sources: `research/FIXED.md`.

Written by Claude (Anthropic). -/

public section

open Complex Set Polynomial Diaz Diaz.Consequences Diaz.Consequences.ModTwoPiI

namespace ExpDust.FixedPoints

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

/-- Algebraically independent numbers satisfy no monomial relation. -/
private theorem zpow_prod_eq_one {κ : Type*} [Fintype κ] {t : κ → ℂ} (ht : AlgebraicIndependent ℚ t)
    {e : κ → ℤ} (h : ∏ k, t k ^ e k = 1) : e = 0 := by
  classical
  have ht0 : ∀ k, t k ≠ 0 := fun k => ht.ne_zero k
  set ep : κ → ℕ := fun k => (e k).toNat
  set en : κ → ℕ := fun k => (-e k).toNat
  have hsplit : ∀ k, t k ^ e k = t k ^ ep k / t k ^ en k := fun k => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (ht0 k)]
    congr 1; simp only [ep, en]; omega
  have heq : ∏ k, t k ^ ep k = ∏ k, t k ^ en k := by
    have hne : ∏ k, t k ^ en k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (ht0 k)
    rw [Finset.prod_congr rfl fun k _ => hsplit k, Finset.prod_div_distrib, div_eq_one_iff_eq hne] at h
    exact h
  let fp : κ →₀ ℕ := Finsupp.equivFunOnFinite.symm ep
  let fn : κ →₀ ℕ := Finsupp.equivFunOnFinite.symm en
  have hval : ∀ f : κ →₀ ℕ, MvPolynomial.aeval t (MvPolynomial.monomial f (1 : ℚ)) = ∏ k, t k ^ f k := by
    intro f
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype]
    intro k; exact pow_zero _
  have hmon : MvPolynomial.monomial fp (1 : ℚ) = MvPolynomial.monomial fn 1 := by
    apply algebraicIndependent_iff_injective_aeval.mp ht
    rw [hval, hval]; exact heq
  have hf : fp = fn := MvPolynomial.monomial_left_injective one_ne_zero hmon
  funext k
  have h1 : ep k = en k := DFunLike.congr_fun hf k
  simp only [ep, en] at h1
  simp only [Pi.zero_apply]; omega

/-- **One variable.** If `s` is transcendental over `F`, an identity `a·P(s^N) + c = N·P(M·s^a)` with `a ≠ 0`
forces `a = N` and `M ^ deg P = 1`. -/
private theorem one_var {F : Type*} [Field F] [CharZero F] [Algebra F ℂ] {s : ℂ} (hs : Transcendental F s)
    (hs0 : s ≠ 0) {P : F[X]} (hP : 0 < P.natDegree) {N : ℕ} (hN : 0 < N) {a : ℤ} (ha : a ≠ 0) {c M : F}
    (hM : M ≠ 0)
    (h : (a : ℂ) * aeval (s ^ N) P + algebraMap F ℂ c = N * aeval (algebraMap F ℂ M * s ^ a) P) :
    a = N ∧ M ^ P.natDegree = 1 := by
  set d := P.natDegree with hd
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)
  have haF : (a : F) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have zero_of (p : F[X]) (hp : aeval s p = 0) : p = 0 := (transcendental_iff.mp hs) p hp
  -- the left side as a polynomial
  set p1 : F[X] := C (a : F) * P.comp (X ^ N) + C c with hp1
  have hcomp1 : (P.comp (X ^ N)).natDegree = d * N := by
    rw [natDegree_comp, natDegree_X_pow]
  have hdeg1' : (C (a : F) * P.comp (X ^ N)).natDegree = d * N := by
    rw [natDegree_C_mul haF, hcomp1]
  have hdeg1 : p1.natDegree = d * N := by rw [hp1, natDegree_add_C, hdeg1']
  have hpos : 0 < d * N := Nat.mul_pos hP hN
  have hev1 : aeval s p1 = (a : ℂ) * aeval (s ^ N) P + algebraMap F ℂ c := by
    simp [hp1, aeval_comp]
  rcases lt_or_gt_of_ne ha with hneg | hpos'
  · -- `a < 0`: the right side has no positive powers of `s`
    exfalso
    obtain ⟨r, hr⟩ : ∃ r : ℕ, a = -(r : ℤ) := ⟨(-a).toNat, by omega⟩
    have hr0 : 0 < r := by omega
    set R : F[X] := ∑ i ∈ Finset.range (d + 1), C (P.coeff i * M ^ i) * X ^ (r * (d - i)) with hR
    have hRdeg : R.natDegree ≤ r * d := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hRev : aeval s R = s ^ (r * d) * aeval (algebraMap F ℂ M * s ^ a) P := by
      rw [aeval_eq_sum_range (x := algebraMap F ℂ M * s ^ a), Finset.mul_sum, hR, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, Algebra.smul_def, hr, zpow_neg, zpow_natCast,
        mul_pow, inv_pow, ← pow_mul]
      have hsr : s ^ (r * d) = s ^ (r * (d - i)) * s ^ (r * i) := by
        rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hi']
      rw [hsr]
      field_simp
    set p : F[X] := X ^ (r * d) * p1 - C (N : F) * R with hp
    have hpev : aeval s p = 0 := by
      rw [hp, map_sub, map_mul, map_mul, aeval_X_pow, hev1, h, aeval_C, hRev, map_natCast]
      ring
    have hdegX : (X ^ (r * d) * p1).natDegree = r * d + d * N := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (ne_zero_of_natDegree_gt (hdeg1 ▸ hpos)),
        natDegree_X_pow, hdeg1]
    have hlt : (C (N : F) * R).natDegree < (X ^ (r * d) * p1).natDegree := by
      rw [hdegX]
      exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans hRdeg) (by omega)
    have hpdeg : p.natDegree = r * d + d * N := by
      rw [hp, natDegree_sub_eq_left_of_natDegree_lt hlt, hdegX]
    rw [zero_of p hpev, natDegree_zero] at hpdeg
    omega
  · -- `a > 0`: compare degrees, then leading coefficients
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = m := ⟨a.toNat, by omega⟩
    have hm0 : m ≠ 0 := by exact_mod_cast ha
    set p2 : F[X] := C (N : F) * P.comp (C M * X ^ m) with hp2
    have hq : (C M * X ^ m : F[X]).natDegree = m := natDegree_C_mul_X_pow _ _ hM
    have hdeg2 : p2.natDegree = d * m := by rw [hp2, natDegree_C_mul hNF, natDegree_comp, hq]
    have hev2 : aeval s p2 = N * aeval (algebraMap F ℂ M * s ^ (m : ℤ)) P := by
      simp [hp2, aeval_comp, zpow_natCast]
    have h12 : p1 = p2 := by
      have := zero_of (p1 - p2) (by rw [map_sub, hev1, hev2, h, sub_self])
      exact sub_eq_zero.mp this
    have hmN : m = N := by
      have := hdeg1.symm.trans (h12 ▸ hdeg2)
      exact (Nat.eq_of_mul_eq_mul_left hP this).symm
    refine ⟨by rw [hmN], ?_⟩
    have hlc1 : p1.leadingCoeff = (m : F) * P.leadingCoeff := by
      rw [hp1, leadingCoeff_add_of_degree_lt', leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp
        (by rw [natDegree_X_pow]; exact hN.ne'), leadingCoeff_X_pow, one_pow, mul_one]
      · push_cast; rfl
      · refine lt_of_le_of_lt (degree_C_le) ?_
        rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (hdeg1' ▸ hpos)), hdeg1']
        exact_mod_cast hpos
    have hlc2 : p2.leadingCoeff = (N : F) * (P.leadingCoeff * M ^ d) := by
      rw [hp2, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hq]; exact hm0),
        leadingCoeff_C_mul_X_pow]
    have := hlc1.symm.trans (h12 ▸ hlc2)
    rw [hmN] at this
    have hNl : (N : F) * P.leadingCoeff ≠ 0 := mul_ne_zero hNF hlc
    have : (N : F) * P.leadingCoeff * M ^ d = (N : F) * P.leadingCoeff * 1 := by
      rw [mul_one]; linear_combination -this
    exact mul_left_cancel₀ hNl this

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

private theorem eval_mem {K : Type*} [Field K] [Algebra K ℂ] (F : IntermediateField K ℂ) {Q : ℂ[X]}
    (hQ : ∀ n, Q.coeff n ∈ F) {x : ℂ} (hx : x ∈ F) : Q.eval x ∈ F := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hQ i) (pow_mem hx i)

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

private theorem elim_injective {κ : Type*} {c : ℂ} {w : κ → ℂ} (hw : Function.Injective w)
    (hc : c ∉ range w) : Function.Injective (fun o : Option κ => o.elim c w) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd ⟨b, h.symm⟩ hc
  · exact absurd ⟨a, h⟩ hc
  · exact congrArg some (hw h)

variable {lam : ℂ} {Q : ℂ[X]}

/-- **The key step.** A fixed point in the `ℚ`-span of `2πi` and of independent fixed points is `0` or one of
them, when `λ ≠ 1`. -/
private theorem key (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam) (hlam1 : lam ≠ 1)
    (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) {κ : Type*} [Fintype κ] (w : κ → ℂ)
    (hw : ∀ k, lam * w k + Q.eval (exp (w k)) = w k)
    (hli : LinearIndependent ℚ (fun o : Option κ => o.elim (2 * Real.pi * I) w)) {z : ℂ}
    (hz : lam * z + Q.eval (exp z) = z)
    (hmem : z ∈ Submodule.span ℚ (insert (2 * Real.pi * I) (range w))) : z = 0 ∨ ∃ k, z = w k := by
  classical
  set c : ℂ := 2 * Real.pi * I with hc_def
  have hl1 : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
  have hfw : ∀ k, (1 - lam) * w k = Q.eval (exp (w k)) := fun k => by linear_combination (-1 : ℂ) * hw k
  have hfz : (1 - lam) * z = Q.eval (exp z) := by linear_combination (-1 : ℂ) * hz
  -- integer coefficients
  obtain ⟨q0, y, hy, hzy⟩ := Submodule.mem_span_insert.mp hmem
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
  obtain ⟨N, hN, a, ha⟩ := exists_common_den (fun o : Option κ => o.elim q0 q)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ha0 : (N : ℂ) * q0 = a none := by exact_mod_cast ha none
  have hak : ∀ k, (N : ℂ) * q k = a (some k) := fun k => by exact_mod_cast ha (some k)
  have hNz : (N : ℂ) * z = a none * c + ∑ k, (a (some k) : ℂ) * w k := by
    rw [hzy, ← hq, Rat.smul_def, mul_add, ← mul_assoc, ha0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Rat.smul_def, ← mul_assoc, hak]
  -- the exponentials `t k = exp (w k / N)`
  set t : κ → ℂ := fun k => exp (w k / N) with ht_def
  have htN : ∀ k, t k ^ N = exp (w k) := fun k => by
    rw [ht_def, ← exp_natCast_mul, mul_div_cancel₀ _ hN0]
  have hwt : ∀ k, w k = (1 - lam)⁻¹ * Q.eval (t k ^ N) := fun k => by
    rw [htN, ← hfw, inv_mul_cancel_left₀ hl1]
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
  have hinjQ : Function.Injective (algebraMap ℚ (Algebra.adjoin ℚ (range yv))) :=
    (algebraMap ℚ _).injective
  have hind : AlgebraicIndependent ℚ yv := by
    refine schanuel_fintype hS x yv hlix (fun o => ?_) (fun o => ?_)
    · rcases o with _ | k
      · exact Fork.alg_mem ⟨none, rfl⟩
      · show IsAlgebraic _ (w k / N)
        rw [hwt k, div_eq_mul_inv]
        exact ((Fork.alg_ofQ (isAlgebraic_one.sub hlam).inv).mul
          (alg_eval hinjQ hQ ((show IsAlgebraic (Algebra.adjoin ℚ (range yv)) (t k) from
            Fork.alg_mem ⟨some k, rfl⟩).pow N))).mul
          (Fork.alg_ofQ (isAlgebraic_natCast (R := ℚ) N).inv)
    · rcases o with _ | k
      · show IsAlgebraic _ (exp c)
        rw [hc_def, exp_two_pi_mul_I]; exact isAlgebraic_one
      · exact Fork.alg_mem ⟨some k, rfl⟩
  obtain ⟨ht, hcT⟩ := AlgebraicIndependent.option_iff.mp hind
  have ht0 : ∀ k, t k ≠ 0 := fun k => exp_ne_zero _
  -- the exponential of `z`
  set ζ : ℂ := exp (c / N) ^ (a none) with hζ
  have hez : exp z = ζ * ∏ k, t k ^ a (some k) := by
    have : z = (a none : ℂ) * (c / N) + ∑ k, (a (some k) : ℂ) * (w k / N) := by
      apply mul_left_cancel₀ hN0
      rw [hNz, mul_add, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
    rw [this, exp_add, exp_intCast_mul, exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun k _ => exp_intCast_mul _ _
  have hid : (1 - lam) * a none * c + ∑ k, (a (some k) : ℂ) * Q.eval (t k ^ N) =
      N * Q.eval (ζ * ∏ k, t k ^ a (some k)) := by
    rw [← hez, ← hfz]
    have hQt : ∀ k, Q.eval (t k ^ N) = (1 - lam) * w k := fun k => by rw [htN, hfw]
    simp only [hQt]
    have hs : ∑ k, (a (some k) : ℂ) * ((1 - lam) * w k) = (1 - lam) * ∑ k, (a (some k) : ℂ) * w k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs, show (N : ℂ) * ((1 - lam) * z) = (1 - lam) * (N * z) by ring, hNz]
    ring
  -- step 3: no `2πi`
  have hA : ∀ k, IsAlgebraic (Algebra.adjoin ℚ (range t)) (t k) := fun k => Fork.alg_mem ⟨k, rfl⟩
  have hinjT : Function.Injective (algebraMap ℚ (Algebra.adjoin ℚ (range t))) :=
    (algebraMap ℚ _).injective
  have hζalg : IsAlgebraic ℚ ζ := by
    refine alg_zpow (IsAlgebraic.of_pow hN ?_) _
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hN0, hc_def, exp_two_pi_mul_I]; exact isAlgebraic_one
  have hprod : IsAlgebraic (Algebra.adjoin ℚ (range t)) (∏ k, t k ^ a (some k)) := by
    refine Finset.prod_induction _ (IsAlgebraic _) (fun _ _ ha hb => ha.mul hb) isAlgebraic_one
      fun k _ => alg_zpow (hA k) _
  have ha00 : a none = 0 := by
    by_contra h0
    have h0' : (a none : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h0
    apply hcT
    have hc' : c = ((1 - lam) * a none)⁻¹ * (N * Q.eval (ζ * ∏ k, t k ^ a (some k)) -
        ∑ k, (a (some k) : ℂ) * Q.eval (t k ^ N)) := by
      rw [← hid, add_sub_cancel_right, inv_mul_cancel_left₀ (mul_ne_zero hl1 h0')]
    rw [hc']
    refine (Fork.alg_ofQ ((isAlgebraic_one.sub hlam).mul (isAlgebraic_intCast _)).inv).mul
      (((Fork.alg_ofQ (isAlgebraic_natCast _)).mul (alg_eval hinjT hQ ((Fork.alg_ofQ hζalg).mul hprod))).sub
        ?_)
    exact Finset.sum_induction _ (IsAlgebraic _) (fun _ _ ha hb => ha.add hb) isAlgebraic_zero
      fun k _ => (Fork.alg_ofQ (isAlgebraic_intCast _)).mul (alg_eval hinjT hQ ((hA k).pow N))
  have hζ1 : ζ = 1 := by rw [hζ, ha00, zpow_zero]
  rw [hζ1, one_mul, ha00] at hid
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_add] at hid
  -- step 4: one variable at a time
  set d := Q.natDegree with hd
  have step4 : ∀ k, a (some k) ≠ 0 → a (some k) = N ∧ ∀ l, l ≠ k → a (some l) = 0 := by
    intro k hk
    let K := algebraicClosure ℚ ℂ
    have htK : AlgebraicIndependent K t := ht.algebraicClosure
    let F : IntermediateField K ℂ := IntermediateField.adjoin K (t '' {l | l ≠ k})
    have hsF : Transcendental F (t k) :=
      IntermediateField.transcendental_adjoin_iff.mpr (htK.transcendental_adjoin (by simp))
    have hmemF : ∀ l, l ≠ k → t l ∈ F := fun l hl => IntermediateField.subset_adjoin K _ ⟨l, hl, rfl⟩
    have hcoeF : ∀ n, Q.coeff n ∈ F := fun n =>
      IntermediateField.algebraMap_mem F ⟨Q.coeff n, mem_algebraicClosure_iff.mpr (hQ n)⟩
    obtain ⟨P, hPQ⟩ := (mem_lifts (f := algebraMap F ℂ) Q).mp
      ((lifts_iff_coeff_lifts Q).mpr fun n => ⟨⟨Q.coeff n, hcoeF n⟩, rfl⟩)
    have hPdeg : P.natDegree = d := by
      rw [hd, ← hPQ, natDegree_map_eq_of_injective (algebraMap F ℂ).injective]
    have hPev : ∀ y : ℂ, aeval y P = Q.eval y := fun y => by
      rw [aeval_def, ← eval_map, hPQ]
    set cC : ℂ := ∑ l ∈ Finset.univ.erase k, (a (some l) : ℂ) * Q.eval (t l ^ N) with hcC
    set MC : ℂ := ∏ l ∈ Finset.univ.erase k, t l ^ a (some l) with hMC
    have hcF : cC ∈ F := sum_mem fun l hl => mul_mem (intCast_mem _ _)
      (eval_mem F hcoeF (pow_mem (hmemF l (Finset.ne_of_mem_erase hl)) N))
    have hMF : MC ∈ F := prod_mem fun l hl => zpow_mem (hmemF l (Finset.ne_of_mem_erase hl)) _
    have hMC0 : MC ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ (ht0 l)
    have hM0 : (⟨MC, hMF⟩ : F) ≠ 0 := by
      intro h; apply hMC0
      have := congrArg (fun x : F => (x : ℂ)) h
      simpa using this
    have hident : (a (some k) : ℂ) * aeval (t k ^ N) P + algebraMap F ℂ ⟨cC, hcF⟩ =
        N * aeval (algebraMap F ℂ ⟨MC, hMF⟩ * t k ^ a (some k)) P := by
      show (a (some k) : ℂ) * aeval (t k ^ N) P + cC = N * aeval (MC * t k ^ a (some k)) P
      rw [hPev, hPev]
      have h1 := hid
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)] at h1
      rw [h1, mul_comm MC]
    obtain ⟨hkN, hMd⟩ := one_var hsF (ht0 k) (hPdeg ▸ hQd) hN hk hM0 hident
    refine ⟨hkN, fun l hl => ?_⟩
    have hMd' : MC ^ d = 1 := by
      have := congrArg (algebraMap F ℂ) hMd
      rw [map_pow, map_one, hPdeg] at this
      exact this
    let e : κ → ℤ := fun j => if j = k then 0 else (d : ℤ) * a (some j)
    have he : ∏ j, t j ^ e j = 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [e, ↓reduceIte, zpow_zero, one_mul]
      rw [← hMd', hMC, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hj), ← zpow_natCast, ← zpow_mul, mul_comm]
    have := congrFun (zpow_prod_eq_one ht he) l
    simp only [e, ite_eq_right hl, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h | h
    · omega
    · exact h
  -- step 5: conclusion
  by_cases hall : ∀ k, a (some k) = 0
  · left
    have : (N : ℂ) * z = 0 := by rw [hNz, ha00]; simp [hall]
    exact (mul_eq_zero.mp this).resolve_left hN0
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    obtain ⟨hkN, hl⟩ := step4 k hk
    right
    refine ⟨k, mul_left_cancel₀ hN0 ?_⟩
    rw [hNz, ha00, Finset.sum_eq_single k (fun l _ hlk => by rw [hl l hlk]; simp) (by simp), hkN]
    push_cast
    ring

/-- **Theorem (SC).** Let `λ ≠ 1` be algebraic and `Q` a non-constant polynomial with algebraic coefficients.
Pairwise distinct non-zero fixed points of `w ↦ λ·w + Q(exp w)` are, together with `2πi`, linearly independent
over `ℚ`. -/
theorem fixedPoints_linearIndependent (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam) (hlam1 : lam ≠ 1)
    (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hinj : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hfix : ∀ i, lam * z i + Q.eval (exp (z i)) = z i) :
    LinearIndependent ℚ (fun o : Option ι => o.elim (2 * Real.pi * I) z) := by
  classical
  set c : ℂ := 2 * Real.pi * I with hc_def
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hexpc : exp c = 1 := by rw [hc_def]; exact exp_two_pi_mul_I
  have hcT : Transcendental ℚ c := by
    have := schanuel_fintype hS (ι := Unit) (fun _ => c) (fun _ => c)
      (linearIndependent_unique_iff.mpr hc0) (fun _ => Fork.alg_mem ⟨(), rfl⟩)
      (fun _ => by rw [hexpc]; exact isAlgebraic_one)
    exact this.transcendental ()
  have hl1 : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
  have hcz : c ∉ range z := by
    rintro ⟨i, hi⟩
    apply hcT
    have h := hfix i
    rw [hi, hexpc] at h
    have hc' : c = (1 - lam)⁻¹ * Q.eval 1 := by
      rw [eq_inv_mul_iff_mul_eq₀ hl1]; linear_combination (-1 : ℂ) * h
    rw [hc']
    exact (isAlgebraic_one.sub hlam).inv.mul
      (alg_eval (R := ℚ) (algebraMap ℚ ℚ).injective hQ isAlgebraic_one)
  have main : ∀ s : Finset ι, LinearIndepOn ℚ id (insert c (z '' (s : Set ι))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hc0
    | insert i s his ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_comm]
      have hnot : z i ∉ insert c (z '' (s : Set ι)) := by
        rintro (h | ⟨j, hj, hji⟩)
        · exact hcz ⟨i, h⟩
        · exact his (by rw [← hinj hji]; exact_mod_cast hj)
      refine (linearIndepOn_insert hnot).mpr ⟨ih, ?_⟩
      rw [Set.image_id]
      intro hspan
      let w : s → ℂ := fun j => z j
      have hw_inj : Function.Injective w := fun a b h => Subtype.ext (hinj h)
      have hrange : range w = z '' (s : Set ι) := by
        ext x; simp [w]
      have hcw : c ∉ range w := by
        rw [hrange]; rintro ⟨j, _, hj⟩; exact hcz ⟨j, hj⟩
      have hli : LinearIndependent ℚ (fun o : Option s => o.elim c w) := by
        rw [← linearIndepOn_id_range_iff (elim_injective hw_inj hcw), range_elim, hrange]; exact ih
      rcases key hS hlam hlam1 hQ hQd w (fun j => hfix j) hli (hfix i) (by rw [hrange]; exact hspan)
        with h0 | ⟨j, hj⟩
      · exact hz0 i h0
      · exact his (by rw [hinj hj]; exact j.2)
  have := main Finset.univ
  rw [Finset.coe_univ, Set.image_univ, ← range_elim] at this
  exact (linearIndepOn_id_range_iff (elim_injective hinj hcz)).mp this

/-- **Corollary (SC).** Under the same hypotheses, `π` and the fixed points are algebraically independent. -/
theorem fixedPoints_algebraicIndependent (hS : SchanuelConjecture) (hlam : IsAlgebraic ℚ lam)
    (hlam1 : lam ≠ 1) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n)) (hQd : 0 < Q.natDegree) {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (hinj : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hfix : ∀ i, lam * z i + Q.eval (exp (z i)) = z i) : AlgebraicIndependent ℚ (withPi z) :=
  Linear.cycles_of_linearIndependent hS z (fun _ => lam) (fun _ => Q) (Equiv.refl ι) (fun _ => hlam)
    (fun _ => hQ) (fun _ => hQd) (fun i => hfix i)
    (fixedPoints_linearIndependent hS hlam hlam1 hQ hQd z hinj hz0 hfix)

end ExpDust.FixedPoints
