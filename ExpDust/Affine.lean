module

public import Diaz.ExpDynamicsMod

/-! # Periodic points of the affine maps `κ·exp + c`, `κ`, `c` algebraic, under Schanuel's conjecture

* `Affine.cycles_pi_algebraicIndependent`: let `κ i ≠ 0` and `c i` be algebraic, `σ` a permutation of a finite
  set, `z i ≠ 0`, and `κ i · exp (z i) + c i = z (σ i)`, the triples `(κ i, c i, z i)` being pairwise distinct.
  Then the `z i` together with `π` are algebraically independent over `ℚ`. Both parameters may change along a
  cycle.
* `Affine.periodicPoints_pi_algebraicIndependent`: all periodic points whose orbit avoids `0`, of all the maps
  `w ↦ κ·exp w + c` with `κ ≠ 0` and `c` algebraic, together with `π`, are algebraically independent over `ℚ`.

This generalises `ExpDust.Family`, which is the case `c = 0`: there `z i ≠ 0` is automatic, here it is a
hypothesis, since `0` may well be a periodic point of `w ↦ κ·exp w + c`. Every independence theorem carries
`hS : SchanuelConjecture` as a hypothesis. Written by Claude (Anthropic). -/

public section

open Complex Set Diaz Diaz.Consequences Diaz.Consequences.ModTwoPiI

namespace ExpDust.Affine

section abstract

variable {K : Type*} [Field K] [Algebra K ℂ] {B ι : Type*} {w : B → ℂ}

private theorem poly_eq (hw : AlgebraicIndependent K w) {P Q : MvPolynomial B K}
    (h : MvPolynomial.aeval w P = MvPolynomial.aeval w Q) : P = Q :=
  (algebraicIndependent_iff_injective_aeval.mp hw) h

omit [Algebra K ℂ] in
private theorem isUnit_C {e : K} (he : e ≠ 0) : IsUnit (MvPolynomial.C e : MvPolynomial B K) :=
  (isUnit_iff_ne_zero.mpr he).map MvPolynomial.C

/-- `x ^ b = e · y ^ a` with `x`, `y` values of irreducible polynomials at `w`, `b > 0`, forces `a = b`. -/
private theorem pow_eq (hw : AlgebraicIndependent K w) {P Q : MvPolynomial B K} (hP : Irreducible P)
    (hQ : Irreducible Q) {x y : ℂ} (hx : MvPolynomial.aeval w P = x) (hy : MvPolynomial.aeval w Q = y)
    (hy0 : y ≠ 0) {e : K} (he : e ≠ 0) {b : ℕ} (hb : b ≠ 0) {a : ℤ}
    (h : x ^ b = algebraMap K ℂ e * y ^ a) : a = b := by
  have hPu : ¬ IsUnit P := hP.not_isUnit
  rcases le_or_gt a 0 with ha | ha
  · exfalso
    have e2 : x ^ b * y ^ (-a).toNat = algebraMap K ℂ e := by
      have : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      rw [h, ← zpow_natCast y, this, zpow_neg, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hy0), mul_one]
    have e3 : P ^ b * Q ^ (-a).toNat = MvPolynomial.C e :=
      poly_eq hw (by simpa [map_mul, map_pow, hx, hy] using e2)
    have : IsUnit (P ^ b) := isUnit_of_mul_isUnit_left (e3 ▸ isUnit_C he)
    exact hPu ((isUnit_pow_iff hb).mp this)
  · set m := a.toNat with hm_def
    have hm : (m : ℤ) = a := Int.toNat_of_nonneg ha.le
    have hm0 : m ≠ 0 := by omega
    have e2 : x ^ b = algebraMap K ℂ e * y ^ m := by rw [h, ← hm, zpow_natCast]
    have e3 : P ^ b = MvPolynomial.C e * Q ^ m :=
      poly_eq hw (by simpa [map_mul, map_pow, hx, hy] using e2)
    have hpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
    have hdvd : P ∣ Q := by
      have h1 : P ∣ MvPolynomial.C e * Q ^ m := e3 ▸ dvd_pow_self P hb
      rcases hpr.dvd_or_dvd h1 with h2 | h2
      · exact absurd (isUnit_of_dvd_unit h2 (isUnit_C he)) hPu
      · exact hpr.dvd_of_dvd_pow h2
    obtain ⟨u, hu⟩ := hP.associated_of_dvd hQ hdvd
    rw [← hu, mul_pow, ← mul_assoc, mul_comm (MvPolynomial.C e), mul_assoc] at e3
    have := Cycles.pow_eq_pow_mul_unit hP.ne_zero hPu ((isUnit_C he).mul (u ^ m).isUnit) e3
    omega

/-- Values of pairwise non-associated irreducible polynomials satisfy no multiplicative relation, even up to a
constant of `K`. -/
private theorem int_rel [Fintype ι] (hw : AlgebraicIndependent K w) {v : ι → ℂ} {L : ι → MvPolynomial B K}
    (hL : ∀ i, MvPolynomial.aeval w (L i) = v i) (hirr : ∀ i, Irreducible (L i)) (hv : ∀ i, v i ≠ 0)
    (hnp : ∀ i j, i ≠ j → ∀ c : K, v i ≠ algebraMap K ℂ c * v j) (n : ι → ℤ) {e : K}
    (h : ∏ i, v i ^ n i = algebraMap K ℂ e) : n = 0 := by
  have key : ∀ (n : ι → ℤ) (e : K), ∏ i, v i ^ n i = algebraMap K ℂ e → ∀ i0, ¬ 0 < n i0 := by
    intro n e h i0 hpos
    have he : e ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hv i)) h
    have hP : ∏ i, L i ^ (n i).toNat = MvPolynomial.C e * ∏ i, L i ^ (-n i).toNat := by
      apply poly_eq hw
      simp only [map_mul, map_prod, map_pow, hL, MvPolynomial.aeval_C]
      rw [← h, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hv _)]
      congr 1; omega
    have hpr : Prime (L i0) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hirr _)
    have h1 : L i0 ∣ ∏ i, L i ^ (n i).toNat :=
      (dvd_pow_self _ (by omega : (n i0).toNat ≠ 0)).trans
        (Finset.dvd_prod_of_mem (fun i => L i ^ (n i).toNat) (Finset.mem_univ i0))
    rw [hP] at h1
    rcases hpr.dvd_or_dvd h1 with h1 | h1
    · exact hpr.not_isUnit (isUnit_of_dvd_unit h1 (isUnit_C he))
    obtain ⟨j, -, hj⟩ := (hpr.dvd_finsetProd_iff _).mp h1
    have hnj : (-n j).toNat ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hj; exact hpr.not_isUnit (isUnit_of_dvd_one hj)
    have hji : j ≠ i0 := by rintro rfl; omega
    obtain ⟨u, hu⟩ := (hirr _).associated_of_dvd (hirr _) (hpr.dvd_of_dvd_pow hj)
    obtain ⟨c, -, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp u.isUnit
    have h2 := congrArg (MvPolynomial.aeval w) hu
    rw [map_mul, hc, MvPolynomial.aeval_C, hL, hL] at h2
    exact hnp j i0 hji c (by rw [← h2, mul_comm])
  funext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine key (-n) e⁻¹ ?_ i (by simp at hlt ⊢; omega)
    rw [map_inv₀, ← h]
    simp [zpow_neg, Finset.prod_inv_distrib]
  · exact key n e h i hgt

end abstract

/-- A polynomial of total degree at most one with a nonzero degree-one coefficient is irreducible over a field.
This covers affine forms: a nonzero linear part plus a constant term. -/
private theorem irreducible_affine {K B : Type*} [Field K] {P : MvPolynomial B K}
    (hdeg : P.totalDegree ≤ 1) {j : B} (hj : P.coeff (Finsupp.single j 1) ≠ 0) : Irreducible P := by
  classical
  refine MvPolynomial.irreducible_of_totalDegree_eq_one (le_antisymm hdeg ?_) ?_
  · simpa using MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hj)
  · intro x hx
    exact isUnit_iff_ne_zero.mpr fun h0 => hj (zero_dvd_iff.mp (h0 ▸ hx (Finsupp.single j 1)))

/-- **Finite unions of cycles of the affine maps `w ↦ κ·exp w + c`.** -/
theorem cycles_pi_algebraicIndependent (hS : SchanuelConjecture) {ι : Type*} [Fintype ι] (κ c z : ι → ℂ)
    (σ : Equiv.Perm ι) (hκ : ∀ i, IsAlgebraic ℚ (κ i)) (hκ0 : ∀ i, κ i ≠ 0)
    (hc : ∀ i, IsAlgebraic ℚ (c i)) (hz0 : ∀ i, z i ≠ 0)
    (hcyc : ∀ i, κ i * exp (z i) + c i = z (σ i))
    (hinj : ∀ i j, κ i = κ j → c i = c j → z i = z j → i = j) :
    AlgebraicIndependent ℚ (withPi z) := by
  classical
  set p : ℂ := Real.pi * I with hp_def
  have hp0 : p ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have hexpp : exp p = -1 := exp_pi_mul_I
  -- the affine values `V i = z (σ i) - c i = κ i · exp (z i)`
  let V : ι → ℂ := fun i => z (σ i) - c i
  have hVdef : ∀ i, V i = z (σ i) - c i := fun _ => rfl
  have hVcyc : ∀ i, V i = κ i * exp (z i) := fun i => by rw [hVdef, ← hcyc i]; ring
  have hV0 : ∀ i, V i ≠ 0 := fun i => by rw [hVcyc]; exact mul_ne_zero (hκ0 i) (exp_ne_zero _)
  have hexp : ∀ i, exp (z i) = (κ i)⁻¹ * V i := fun i => by
    rw [hVcyc, inv_mul_cancel_left₀ (hκ0 i)]
  -- a `ℚ`-basis of `span (range z ∪ {p})` inside that set
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℚ (insert p (range z))
  have : Finite B := ((finite_range z).insert p).subset hBsub
  have := Fintype.ofFinite B
  let w : B → ℂ := Subtype.val
  have hrw : range w = B := Subtype.range_coe
  have hmem : ∀ i, z i ∈ Submodule.span ℚ (range w) := fun i => by
    rw [hrw, hBspan]; exact Submodule.subset_span (mem_insert_of_mem _ ⟨i, rfl⟩)
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin ℚ (range w)) (V i) := fun i => by
    rw [hVdef]
    exact (Cycles.alg_of_mem_adjoin (Algebra.span_le_adjoin ℚ _ (hmem (σ i)))).sub
      (Fork.alg_ofQ (hc i))
  have hw : AlgebraicIndependent ℚ w := by
    refine schanuel_fintype hS w w hBli
      (fun j => Cycles.alg_of_mem_adjoin (Algebra.subset_adjoin ⟨j, rfl⟩)) (fun j => ?_)
    rcases hBsub j.2 with h | ⟨i, hi⟩
    · have : exp (w j) = -1 := by
        show exp (j : ℂ) = -1
        rw [h]; exact hexpp
      rw [this]; exact isAlgebraic_one.neg
    · have : exp (w j) = (κ i)⁻¹ * V i := by
        show exp (j : ℂ) = _; rw [← hi, hexp]
      rw [this]
      exact (Fork.alg_ofQ (hκ i).inv).mul (halg i)
  -- work over the field `K` of algebraic numbers
  let K := algebraicClosure ℚ ℂ
  have hwK : AlgebraicIndependent K w := hw.algebraicClosure
  let κ' : ι → K := fun i => ⟨κ i, (mem_algebraicClosure_iff).mpr (hκ i)⟩
  have hκ' : ∀ i, algebraMap K ℂ (κ' i) = κ i := fun _ => rfl
  have hκ'0 : ∀ i, κ' i ≠ 0 := fun i h => hκ0 i (by rw [← hκ', h, map_zero])
  let c' : ι → K := fun i => ⟨c i, (mem_algebraicClosure_iff).mpr (hc i)⟩
  have hc' : ∀ i, algebraMap K ℂ (c' i) = c i := fun _ => rfl
  choose q hq using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hmem i)
  let L : ι → MvPolynomial B K :=
    fun i => ∑ j, MvPolynomial.C (algebraMap ℚ K (q i j)) * MvPolynomial.X j
  have hL : ∀ i, MvPolynomial.aeval w (L i) = z i := by
    intro i; rw [← hq i]
    simp only [L, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← IsScalarTower.algebraMap_apply ℚ K ℂ]
  have hL0 : ∀ i, L i ≠ 0 := fun i h => hz0 i (by rw [← hL i, h, map_zero])
  have hex : ∀ i, ∃ j, q i j ≠ 0 := fun i => by
    by_contra! h0
    exact hL0 i (by simp [L, h0])
  have hdegL : ∀ i, (L i).totalDegree ≤ 1 := fun i => by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hcoeffL : ∀ i j, (L i).coeff (Finsupp.single j 1) = algebraMap ℚ K (q i j) := by
    intro i j
    simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [ite_eq_right, mul_zero]
      intro h; exact hb (Finsupp.single_left_injective one_ne_zero h.symm)
    · simp
  have hconstL : ∀ i, (L i).coeff 0 = 0 := fun i => by
    simp [L, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X]
  -- the affine forms, of value `V i`
  let M : ι → MvPolynomial B K := fun i => L (σ i) - MvPolynomial.C (c' i)
  have hMdef : ∀ i, M i = L (σ i) - MvPolynomial.C (c' i) := fun _ => rfl
  have hM : ∀ i, MvPolynomial.aeval w (M i) = V i := fun i => by
    rw [hMdef, map_sub, hL, MvPolynomial.aeval_C, hc', hVdef]
  have hsingle : ∀ j : B, (Finsupp.single j 1 : B →₀ ℕ) ≠ 0 := fun j h => by
    simpa using Finsupp.single_eq_zero.mp h
  have hcoeffM : ∀ i j, (M i).coeff (Finsupp.single j 1) = algebraMap ℚ K (q (σ i) j) := fun i j => by
    rw [hMdef, AddMonoidAlgebra.coeff_sub_apply, hcoeffL, MvPolynomial.coeff_C_of_ne_zero (hsingle j), sub_zero]
  have hconstM : ∀ i, (M i).coeff 0 = -c' i := fun i => by
    rw [hMdef, AddMonoidAlgebra.coeff_sub_apply, hconstL, MvPolynomial.coeff_zero_C, zero_sub]
  have hdegM : ∀ i, (M i).totalDegree ≤ 1 := fun i => by
    rw [hMdef]; exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (hdegL (σ i))
  have hirr : ∀ i, Irreducible (M i) := fun i => by
    obtain ⟨j, hj⟩ := hex (σ i)
    exact irreducible_affine (hdegM i) (j := j) (by rw [hcoeffM]; simpa using hj)
  -- two affine values proportional over `K` are equal, and then so are the constants
  have hone : ∀ (l k : ι) (a : K), V l = algebraMap K ℂ a * V k → a = 1 ∧ c l = c k := by
    intro l k a h
    have hp1 : M l = MvPolynomial.C a * M k := poly_eq hwK (by simpa [hM] using h)
    obtain ⟨j, hj⟩ := hex (σ k)
    have hj' : algebraMap ℚ K (q (σ k) j) ≠ 0 := by simpa using hj
    have hcj : algebraMap ℚ K (q (σ l) j) = a * algebraMap ℚ K (q (σ k) j) := by
      rw [← hcoeffM, hp1, MvPolynomial.coeff_C_mul, hcoeffM]
    obtain ⟨d, hd⟩ : ∃ d : ℚ, algebraMap ℚ K d = a :=
      ⟨q (σ l) j / q (σ k) j, by rw [map_div₀, hcj, mul_div_cancel_right₀ _ hj']⟩
    have hdC : algebraMap K ℂ a = (d : ℂ) := by
      rw [← hd, ← IsScalarTower.algebraMap_apply ℚ K ℂ]; simp
    -- the constant coefficients
    have h2 : -c' l = a * -c' k := by rw [← hconstM, hp1, MvPolynomial.coeff_C_mul, hconstM]
    have hcc : c' l = a * c' k := by rw [mul_neg] at h2; exact neg_inj.mp h2
    have hck : c l = (d : ℂ) * c k := by
      have h3 := congrArg (algebraMap K ℂ) hcc
      rwa [map_mul, hc', hc', hdC] at h3
    have hzz : z (σ l) = (d : ℂ) * z (σ k) := by
      have h4 : z (σ l) - c l = (d : ℂ) * (z (σ k) - c k) := by
        rw [← hVdef, ← hVdef, h, hdC]
      linear_combination h4 + hck
    have hb : (d.den : ℂ) * z (σ l) = (d.num : ℂ) * z (σ k) := by
      rw [hzz, ← mul_assoc]; congr 1
      rw [show (d : ℂ) = (d.num : ℂ) / (d.den : ℂ) by exact_mod_cast (Rat.num_div_den d).symm]
      field_simp
    have he : exp (z (σ l)) ^ d.den = exp (z (σ k)) ^ d.num := by
      rw [← exp_natCast_mul, ← exp_intCast_mul, hb]
    rw [hexp, hexp, mul_pow, mul_zpow] at he
    have he' : V (σ l) ^ d.den =
        algebraMap K ℂ (κ' (σ l) ^ d.den * (κ' (σ k))⁻¹ ^ d.num) * V (σ k) ^ d.num := by
      rw [map_mul, map_pow, map_zpow₀, map_inv₀, hκ', hκ', mul_assoc, ← he, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (hκ0 (σ l)), one_pow, one_mul]
    have hab := pow_eq hwK (hirr _) (hirr _) (hM _) (hM _) (hV0 _)
      (mul_ne_zero (pow_ne_zero _ (hκ'0 (σ l))) (zpow_ne_zero _ (inv_ne_zero (hκ'0 (σ k)))))
      d.den_ne_zero he'
    have hd1 : d = 1 := by
      rw [← Rat.num_div_den d, hab]; simp [Rat.den_ne_zero]
    refine ⟨by rw [← hd, hd1, map_one], ?_⟩
    rw [hck, hd1]; simp
  have hnp : ∀ l k : ι, l ≠ k → ∀ a : K, V l ≠ algebraMap K ℂ a * V k := by
    intro l k hlk a h
    obtain ⟨ha1, hcc⟩ := hone l k a h
    have hVV : V l = V k := by rw [h, ha1, map_one, one_mul]
    rw [hVdef, hVdef] at hVV
    have hzz : z (σ l) = z (σ k) := by linear_combination hVV + hcc
    have h2 : V (σ l) = algebraMap K ℂ (κ' (σ l) * (κ' (σ k))⁻¹) * V (σ k) := by
      rw [hVcyc, hVcyc, hzz, map_mul, map_inv₀, hκ', hκ', mul_assoc, ← mul_assoc (κ (σ k))⁻¹,
        inv_mul_cancel₀ (hκ0 (σ k)), one_mul]
    obtain ⟨h3, h4⟩ := hone _ _ _ h2
    have h5 : κ' (σ l) = κ' (σ k) := by rwa [mul_inv_eq_one₀ (hκ'0 _)] at h3
    exact hlk (σ.injective (hinj (σ l) (σ k) (by rw [← hκ', ← hκ', h5]) h4 hzz))
  -- `p` together with the `z i` is `ℤ`-linearly independent
  let zc : Option ι → ℂ := fun o => o.elim p z
  have hli : LinearIndependent ℤ zc := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_option] at hg
    have hprod : ∏ i, V i ^ (2 * g (some i)) =
        algebraMap K ℂ (∏ i, κ' i ^ (2 * g (some i))) := by
      have h1 := congrArg (fun x => exp (2 * x)) hg
      simp only [mul_add, Finset.mul_sum, mul_zero, exp_zero, exp_add, exp_sum, zc, zsmul_eq_mul,
        Option.elim_none, Option.elim_some] at h1
      have hp2 : exp (2 * ((g none : ℂ) * p)) = 1 := by
        rw [show 2 * ((g none : ℂ) * p) = (g none : ℂ) * (2 * Real.pi * I) by rw [hp_def]; ring]
        exact exp_int_mul_two_pi_mul_I _
      have hz2 : ∀ i, exp (2 * ((g (some i) : ℂ) * z i)) =
          (κ i ^ (2 * g (some i)))⁻¹ * V i ^ (2 * g (some i)) := by
        intro i
        rw [show 2 * ((g (some i) : ℂ) * z i) = ((2 * g (some i) : ℤ) : ℂ) * z i by push_cast; ring,
          exp_intCast_mul, hexp, mul_zpow, inv_zpow]
      rw [hp2, one_mul, Finset.prod_congr rfl fun i _ => hz2 i, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib] at h1
      have hne : ∏ i, κ i ^ (2 * g (some i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hκ0 i)
      rw [map_prod]
      simp only [map_zpow₀, hκ']
      exact (inv_mul_eq_one₀ hne).mp h1 |>.symm
    have hg0 := int_rel hwK hM hirr hV0 hnp (fun i => 2 * g (some i)) hprod
    have hgs : ∀ i, g (some i) = 0 := fun i => by
      have := congrFun hg0 i
      simpa using this
    have hgn : g none = 0 := by
      simp only [hgs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hp0
    rintro (_ | i)
    · exact hgn
    · exact hgs i
  have hliQ := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
  refine schanuel_fintype hS zc (withPi z) hliQ ?_ ?_
  · rintro (_ | i)
    · exact IsAlgebraic.mul (Fork.alg_mem ⟨none, rfl⟩) (Fork.alg_ofQ algI)
    · exact Fork.alg_mem ⟨some i, rfl⟩
  · rintro (_ | i)
    · show IsAlgebraic _ (exp p)
      rw [hexpp]; exact isAlgebraic_one.neg
    · show IsAlgebraic _ (exp (z i))
      rw [hexp, hVdef]
      have h1 : IsAlgebraic (Algebra.adjoin ℚ (range (withPi z))) (z (σ i)) :=
        Fork.alg_mem ⟨some (σ i), rfl⟩
      exact (Fork.alg_ofQ (hκ i).inv).mul (h1.sub (Fork.alg_ofQ (hc i)))

/-- Two periodic points of a map with the same image coincide. -/
private theorem periodic_inj {f : ℂ → ℂ} {x y : ℂ} (hx : ∃ n, 0 < n ∧ f^[n] x = x)
    (hy : ∃ n, 0 < n ∧ f^[n] y = y) (h : f x = f y) : x = y := by
  obtain ⟨n, hn, hnx⟩ := hx
  obtain ⟨m, hm, hmy⟩ := hy
  have hx' : Function.IsPeriodicPt f (n * m) x :=
    (show Function.IsPeriodicPt f n x from hnx).mul_const m
  have hy' : Function.IsPeriodicPt f (n * m) y :=
    (show Function.IsPeriodicPt f m y from hmy).const_mul n
  obtain ⟨k, hk⟩ : ∃ k, n * m = k + 1 := ⟨n * m - 1, by have := Nat.mul_pos hn hm; omega⟩
  rw [hk] at hx' hy'
  calc x = f^[k + 1] x := hx'.eq.symm
    _ = f^[k] (f x) := Function.iterate_succ_apply _ _ _
    _ = f^[k] (f y) := by rw [h]
    _ = f^[k + 1] y := (Function.iterate_succ_apply _ _ _).symm
    _ = y := hy'.eq

/-- Triples `(κ, c, z)` with `κ ≠ 0` and `c` algebraic and `z` a periodic point of `w ↦ κ·exp w + c` whose
orbit avoids `0`. The last condition cannot be dropped: `0` may be a periodic point of such a map, and then the
family is not algebraically independent. -/
@[expose] def PeriodicTriple : Type :=
  {t : ℂ × ℂ × ℂ // IsAlgebraic ℚ t.1 ∧ t.1 ≠ 0 ∧ IsAlgebraic ℚ t.2.1 ∧
    (∀ m, (fun w => t.1 * exp w + t.2.1)^[m] t.2.2 ≠ 0) ∧
    ∃ n, 0 < n ∧ (fun w => t.1 * exp w + t.2.1)^[n] t.2.2 = t.2.2}

/-- **All periodic points with orbit away from `0` of all the maps `w ↦ κ·exp w + c`, with `π`.** -/
theorem periodicPoints_pi_algebraicIndependent (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ (withPi (fun t : PeriodicTriple => t.1.2.2)) := by
  classical
  let e : PeriodicTriple → PeriodicTriple := fun t =>
    ⟨(t.1.1, t.1.2.1, t.1.1 * exp t.1.2.2 + t.1.2.1), t.2.1, t.2.2.1, t.2.2.2.1,
      fun m => by
        have h := t.2.2.2.2.1 (m + 1)
        rwa [Function.iterate_succ_apply] at h,
      by
        obtain ⟨n, hn, h⟩ := t.2.2.2.2.2
        exact ⟨n, hn, (show Function.IsPeriodicPt (fun w => t.1.1 * exp w + t.1.2.1) n t.1.2.2
          from h).apply⟩⟩
  have he1 : ∀ t, (e t).1.1 = t.1.1 := fun _ => rfl
  have he2 : ∀ t, (e t).1.2.1 = t.1.2.1 := fun _ => rfl
  have he3 : ∀ t, (e t).1.2.2 = t.1.1 * exp t.1.2.2 + t.1.2.1 := fun _ => rfl
  have heinj : Function.Injective e := by
    intro s t h
    have h1 : s.1.1 = t.1.1 := by rw [← he1 s, h, he1]
    have h2 : s.1.2.1 = t.1.2.1 := by rw [← he2 s, h, he2]
    have h3 : s.1.1 * exp s.1.2.2 + s.1.2.1 = t.1.1 * exp t.1.2.2 + t.1.2.1 := by
      rw [← he3 s, h, he3]
    refine Subtype.ext (Prod.ext h1 (Prod.ext h2 (periodic_inj s.2.2.2.2.2 ?_ ?_)))
    · rw [h1, h2]; exact t.2.2.2.2.2
    · show s.1.1 * exp s.1.2.2 + s.1.2.1 = s.1.1 * exp t.1.2.2 + s.1.2.1
      rw [h3, h1, h2]
  have heper : ∀ t : PeriodicTriple, ∃ n, 0 < n ∧ e^[n] t = t := by
    intro t
    obtain ⟨n, hn, h⟩ := t.2.2.2.2.2
    have hit : ∀ m, (e^[m] t).1 =
        (t.1.1, t.1.2.1, (fun w => t.1.1 * exp w + t.1.2.1)^[m] t.1.2.2) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [he1, ih]
        · rw [he2, ih]
        · rw [he3, ih]
    exact ⟨n, hn, Subtype.ext (by rw [hit, h])⟩
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  let Q : Set PeriodicTriple := {r | some r ∈ s}
  have hQ : Q.Finite := hs.preimage (Option.some_injective _).injOn
  let U : Set PeriodicTriple := {t | ∃ r ∈ Q, ∃ m, t = e^[m] r}
  have hU : U.Finite := by
    choose N hN hNq using heper
    refine (hQ.biUnion fun r _ => (Set.finite_Iio (N r)).image fun m => e^[m] r).subset ?_
    rintro t ⟨r, hr, m, rfl⟩
    refine Set.mem_biUnion hr ⟨m % N r, Nat.mod_lt _ (hN r), ?_⟩
    exact (show Function.IsPeriodicPt e (N r) r from hNq r).iterate_mod_apply m
  have := hU.fintype
  have hUe : ∀ u : U, e u.1 ∈ U := by
    rintro ⟨t, r, hr, m, rfl⟩
    exact ⟨r, hr, m + 1, (Function.iterate_succ_apply' _ _ _).symm⟩
  let g : U → U := fun u => ⟨e u.1, hUe u⟩
  have hg : Function.Injective g := fun a b h => Subtype.ext (heinj (Subtype.mk.inj h))
  have hmain := cycles_pi_algebraicIndependent hS (fun u : U => u.1.1.1) (fun u : U => u.1.1.2.1)
    (fun u : U => u.1.1.2.2) (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg))
    (fun u => u.1.2.1) (fun u => u.1.2.2.1) (fun u => u.1.2.2.2.1)
    (fun u => by simpa using u.1.2.2.2.2.1 0) (fun u => rfl)
    (fun i j h1 h2 h3 => Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))))
  let f : s → Option U := fun i => match i with
    | ⟨none, _⟩ => none
    | ⟨some t, ht⟩ => some ⟨t, t, ht, 0, rfl⟩
  have hf : Function.Injective f := by
    rintro ⟨_ | t, ht⟩ ⟨_ | r, hr⟩ h <;> simp [f] at h ⊢
    exact h
  have := hmain.comp f hf
  convert this using 1
  funext i
  rcases i with ⟨_ | t, ht⟩ <;> rfl

end ExpDust.Affine
