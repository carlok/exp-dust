module

public import Diaz.ExpDynamicsMod

/-! # Periodic points of the maps `κ·exp`, `κ` algebraic, under Schanuel's conjecture

* `Family.cycles_pi_algebraicIndependent`: let `κ i ≠ 0` be algebraic, `σ` a permutation of a finite set, and
  `κ i · exp (z i) = z (σ i)`, the pairs `(κ i, z i)` being pairwise distinct. Then the `z i` together with `π` are
  algebraically independent over `ℚ`. The factor `κ i` may change along a cycle.
* `Family.periodicPoints_pi_algebraicIndependent`: all periodic points of all the maps `w ↦ κ·exp w`, `κ ≠ 0`
  algebraic, together with `π`, are algebraically independent over `ℚ`.
* `Family.periodicPoint_unique_param`: a complex number is a periodic point of at most one of these maps.

Every independence theorem carries `hS : SchanuelConjecture` as a hypothesis. Written by Claude (Anthropic). -/

public section

open Complex Set Diaz Diaz.Consequences Diaz.Consequences.ModTwoPiI

namespace ExpDust.Family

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

/-- A nonzero rational linear form is irreducible over any field of characteristic zero. -/
private theorem irreducible_linear {K B : Type*} [Field K] [Fintype B] (q : B → K)
    (hq : (∑ j, MvPolynomial.C (q j) * MvPolynomial.X j : MvPolynomial B K) ≠ 0) :
    Irreducible (∑ j, MvPolynomial.C (q j) * MvPolynomial.X j : MvPolynomial B K) := by
  classical
  set L : MvPolynomial B K := ∑ j, MvPolynomial.C (q j) * MvPolynomial.X j with hL_def
  refine MvPolynomial.irreducible_of_totalDegree_eq_one ?_ ?_
  · apply le_antisymm
    · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · by_contra h0
      have h0' : L.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0'
      have hc0 : L.coeff 0 = 0 := by
        simp [L, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X]
      exact hq (by rw [h0', hc0, MvPolynomial.C_0])
  · intro x hx
    obtain ⟨m, hm⟩ : ∃ m, L.coeff m ≠ 0 := by
      by_contra! h; exact hq (MvPolynomial.ext _ _ (by simpa using h))
    exact isUnit_iff_ne_zero.mpr (fun h0 => hm (by rw [h0] at hx; exact zero_dvd_iff.mp (hx m)))

/-- **Finite unions of cycles of the maps `κ·exp`.** -/
theorem cycles_pi_algebraicIndependent (hS : SchanuelConjecture) {ι : Type*} [Fintype ι] (κ z : ι → ℂ)
    (hκ : ∀ i, IsAlgebraic ℚ (κ i)) (hκ0 : ∀ i, κ i ≠ 0)
    (hinj : ∀ i j, κ i = κ j → z i = z j → i = j) (σ : ι ≃ ι)
    (hcyc : ∀ i, κ i * exp (z i) = z (σ i)) : AlgebraicIndependent ℚ (withPi z) := by
  classical
  set c : ℂ := Real.pi * I with hc_def
  have hc0 : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have hexpc : exp c = -1 := exp_pi_mul_I
  have hz0 : ∀ i, z i ≠ 0 := fun i => by
    rw [← σ.apply_symm_apply i, ← hcyc]; exact mul_ne_zero (hκ0 _) (exp_ne_zero _)
  have hexp : ∀ i, exp (z i) = (κ i)⁻¹ * z (σ i) := fun i => by
    rw [← hcyc, inv_mul_cancel_left₀ (hκ0 i)]
  -- a `ℚ`-basis of `span (range z ∪ {c})` inside that set
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℚ (insert c (range z))
  have : Finite B := ((finite_range z).insert c).subset hBsub
  have := Fintype.ofFinite B
  let w : B → ℂ := Subtype.val
  have hrw : range w = B := Subtype.range_coe
  have hmem : ∀ i, z i ∈ Submodule.span ℚ (range w) := fun i => by
    rw [hrw, hBspan]; exact Submodule.subset_span (mem_insert_of_mem _ ⟨i, rfl⟩)
  have hw : AlgebraicIndependent ℚ w := by
    refine schanuel_fintype hS w w hBli
      (fun j => Cycles.alg_of_mem_adjoin (Algebra.subset_adjoin ⟨j, rfl⟩)) (fun j => ?_)
    rcases hBsub j.2 with h | ⟨i, hi⟩
    · have : exp (w j) = -1 := by
        show exp (j : ℂ) = -1
        rw [h]; exact hexpc
      rw [this]; exact isAlgebraic_one.neg
    · have : exp (w j) = (κ i)⁻¹ * z (σ i) := by
        show exp (j : ℂ) = _; rw [← hi, hexp]
      rw [this]
      exact (Fork.alg_ofQ (hκ i).inv).mul
        (Cycles.alg_of_mem_adjoin (Algebra.span_le_adjoin ℚ _ (hmem _)))
  -- work over the field `K` of algebraic numbers
  let K := algebraicClosure ℚ ℂ
  have hwK : AlgebraicIndependent K w := hw.algebraicClosure
  let κ' : ι → K := fun i => ⟨κ i, (mem_algebraicClosure_iff).mpr (hκ i)⟩
  have hκ' : ∀ i, algebraMap K ℂ (κ' i) = κ i := fun _ => rfl
  have hκ'0 : ∀ i, κ' i ≠ 0 := fun i h => hκ0 i (by rw [← hκ', h, map_zero])
  choose q hq using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hmem i)
  let L : ι → MvPolynomial B K :=
    fun i => ∑ j, MvPolynomial.C (algebraMap ℚ K (q i j)) * MvPolynomial.X j
  have hL : ∀ i, MvPolynomial.aeval w (L i) = z i := by
    intro i; rw [← hq i]
    simp only [L, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← IsScalarTower.algebraMap_apply ℚ K ℂ]
  have hL0 : ∀ i, L i ≠ 0 := fun i h => hz0 i (by rw [← hL i, h, map_zero])
  have hirr : ∀ i, Irreducible (L i) := fun i => irreducible_linear _ (hL0 i)
  have hcoeff : ∀ i j, (L i).coeff (Finsupp.single j 1) = algebraMap ℚ K (q i j) := by
    intro i j
    simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [ite_eq_right, mul_zero]
      intro h; exact hb (Finsupp.single_left_injective one_ne_zero h.symm)
    · simp
  -- two points proportional over `K` are equal
  have hone : ∀ (l k : ι) (a : K), z l = algebraMap K ℂ a * z k → a = 1 := by
    intro l k a h
    have hp : L l = MvPolynomial.C a * L k := poly_eq hwK (by simpa [hL] using h)
    obtain ⟨j, hj⟩ : ∃ j, q k j ≠ 0 := by
      by_contra! h0
      exact hL0 k (by simp [L, h0])
    have hj' : algebraMap ℚ K (q k j) ≠ 0 := by simpa using hj
    have hcj : algebraMap ℚ K (q l j) = a * algebraMap ℚ K (q k j) := by
      rw [← hcoeff, hp, MvPolynomial.coeff_C_mul, hcoeff]
    obtain ⟨d, hd⟩ : ∃ d : ℚ, algebraMap ℚ K d = a :=
      ⟨q l j / q k j, by rw [map_div₀, hcj, mul_div_cancel_right₀ _ hj']⟩
    have h' : z l = (d : ℂ) * z k := by
      rw [h, ← hd, ← IsScalarTower.algebraMap_apply ℚ K ℂ]; simp
    have hb : (d.den : ℂ) * z l = (d.num : ℂ) * z k := by
      rw [h', ← mul_assoc]; congr 1
      rw [show (d : ℂ) = (d.num : ℂ) / (d.den : ℂ) by exact_mod_cast (Rat.num_div_den d).symm]
      field_simp
    have he : exp (z l) ^ d.den = exp (z k) ^ d.num := by
      rw [← exp_natCast_mul, ← exp_intCast_mul, hb]
    rw [hexp, hexp, mul_pow, mul_zpow] at he
    have he' : z (σ l) ^ d.den =
        algebraMap K ℂ (κ' l ^ d.den * (κ' k)⁻¹ ^ d.num) * z (σ k) ^ d.num := by
      rw [map_mul, map_pow, map_zpow₀, map_inv₀, hκ', hκ', mul_assoc, ← he, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (hκ0 l), one_pow, one_mul]
    have hab := pow_eq hwK (hirr _) (hirr _) (hL _) (hL _) (hz0 _)
      (mul_ne_zero (pow_ne_zero _ (hκ'0 l)) (zpow_ne_zero _ (inv_ne_zero (hκ'0 k)))) d.den_ne_zero he'
    have hd1 : d = 1 := by
      rw [← Rat.num_div_den d, hab]; simp [Rat.den_ne_zero]
    rw [← hd, hd1, map_one]
  have hnp : ∀ l k : ι, l ≠ k → ∀ a : K, z l ≠ algebraMap K ℂ a * z k := by
    intro l k hlk a h
    have hzz : z l = z k := by rw [h, hone l k a h, map_one, one_mul]
    have h2 : z (σ l) = algebraMap K ℂ (κ' l * (κ' k)⁻¹) * z (σ k) := by
      rw [← hcyc l, ← hcyc k, hzz, map_mul, map_inv₀, hκ', hκ']
      field_simp [hκ0 k]
    have h3 := hone _ _ _ h2
    have h4 : κ' l = κ' k := by rwa [mul_inv_eq_one₀ (hκ'0 k)] at h3
    exact hlk (hinj l k (by rw [← hκ', ← hκ', h4]) hzz)
  -- `c` together with the `z i` is `ℤ`-linearly independent
  let zc : Option ι → ℂ := fun o => o.elim c z
  have hli : LinearIndependent ℤ zc := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_option] at hg
    have hprod : ∏ i, z (σ i) ^ (2 * g (some i)) =
        algebraMap K ℂ (∏ i, κ' i ^ (2 * g (some i))) := by
      have h1 := congrArg (fun x => exp (2 * x)) hg
      simp only [mul_add, Finset.mul_sum, mul_zero, exp_zero, exp_add, exp_sum, zc, zsmul_eq_mul,
        Option.elim_none, Option.elim_some] at h1
      have hc2 : exp (2 * ((g none : ℂ) * c)) = 1 := by
        rw [show 2 * ((g none : ℂ) * c) = (g none : ℂ) * (2 * Real.pi * I) by rw [hc_def]; ring]
        exact exp_int_mul_two_pi_mul_I _
      have hz2 : ∀ i, exp (2 * ((g (some i) : ℂ) * z i)) =
          (κ i ^ (2 * g (some i)))⁻¹ * z (σ i) ^ (2 * g (some i)) := by
        intro i
        rw [show 2 * ((g (some i) : ℂ) * z i) = ((2 * g (some i) : ℤ) : ℂ) * z i by push_cast; ring,
          exp_intCast_mul, hexp, mul_zpow, inv_zpow]
      rw [hc2, one_mul, Finset.prod_congr rfl fun i _ => hz2 i, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib] at h1
      have hne : ∏ i, κ i ^ (2 * g (some i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hκ0 i)
      rw [map_prod]
      simp only [map_zpow₀, hκ']
      exact (inv_mul_eq_one₀ hne).mp h1 |>.symm
    have hg0 := int_rel hwK (fun i => hL (σ i)) (fun i => hirr (σ i)) (fun i => hz0 (σ i))
      (fun i j hij => hnp _ _ fun h => hij (σ.injective h)) (fun i => 2 * g (some i)) hprod
    have hgs : ∀ i, g (some i) = 0 := fun i => by
      have := congrFun hg0 i
      simpa using this
    have hgn : g none = 0 := by
      simp only [hgs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hc0
    rintro (_ | i)
    · exact hgn
    · exact hgs i
  have hliQ := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
  refine schanuel_fintype hS zc (withPi z) hliQ ?_ ?_
  · rintro (_ | i)
    · exact IsAlgebraic.mul (Fork.alg_mem ⟨none, rfl⟩) (Fork.alg_ofQ algI)
    · exact Fork.alg_mem ⟨some i, rfl⟩
  · rintro (_ | i)
    · show IsAlgebraic _ (exp c)
      rw [hexpc]; exact isAlgebraic_one.neg
    · show IsAlgebraic _ (exp (z i))
      rw [hexp]
      exact (Fork.alg_ofQ (hκ i).inv).mul (Fork.alg_mem ⟨some (σ i), rfl⟩)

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

/-- Pairs `(κ, z)` with `κ ≠ 0` algebraic and `z` a periodic point of `w ↦ κ·exp w`. -/
@[expose] def PeriodicPair : Type :=
  {p : ℂ × ℂ // IsAlgebraic ℚ p.1 ∧ p.1 ≠ 0 ∧ ∃ n, 0 < n ∧ (fun w => p.1 * exp w)^[n] p.2 = p.2}

/-- **All periodic points of all the maps `κ·exp`, `κ ≠ 0` algebraic, with `π`.** -/
theorem periodicPoints_pi_algebraicIndependent (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ (withPi (fun p : PeriodicPair => p.1.2)) := by
  classical
  let e : PeriodicPair → PeriodicPair := fun p => ⟨(p.1.1, p.1.1 * exp p.1.2), p.2.1, p.2.2.1, by
    obtain ⟨n, hn, h⟩ := p.2.2.2
    exact ⟨n, hn, (show Function.IsPeriodicPt (fun w => p.1.1 * exp w) n p.1.2 from h).apply⟩⟩
  have he1 : ∀ p, (e p).1.1 = p.1.1 := fun _ => rfl
  have he2 : ∀ p, (e p).1.2 = p.1.1 * exp p.1.2 := fun _ => rfl
  have heinj : Function.Injective e := by
    intro p q h
    have h1 : p.1.1 = q.1.1 := by rw [← he1 p, h, he1]
    have h2 : p.1.1 * exp p.1.2 = q.1.1 * exp q.1.2 := by rw [← he2 p, h, he2]
    refine Subtype.ext (Prod.ext h1 (periodic_inj p.2.2.2 ?_ ?_))
    · rw [h1]; exact q.2.2.2
    · show p.1.1 * exp p.1.2 = p.1.1 * exp q.1.2
      rw [h2, h1]
  have heper : ∀ p : PeriodicPair, ∃ n, 0 < n ∧ e^[n] p = p := by
    intro p
    obtain ⟨n, hn, h⟩ := p.2.2.2
    have hit : ∀ m, (e^[m] p).1 = (p.1.1, (fun w => p.1.1 * exp w)^[m] p.1.2) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine Prod.ext ?_ ?_
        · rw [he1, ih]
        · rw [he2, ih]
    exact ⟨n, hn, Subtype.ext (by rw [hit, h])⟩
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  let Q : Set PeriodicPair := {q | some q ∈ s}
  have hQ : Q.Finite := hs.preimage (Option.some_injective _).injOn
  let U : Set PeriodicPair := {p | ∃ q ∈ Q, ∃ m, p = e^[m] q}
  have hU : U.Finite := by
    choose N hN hNq using heper
    refine (hQ.biUnion fun q _ => (Set.finite_Iio (N q)).image fun m => e^[m] q).subset ?_
    rintro p ⟨q, hq, m, rfl⟩
    refine Set.mem_biUnion hq ⟨m % N q, Nat.mod_lt _ (hN q), ?_⟩
    exact (show Function.IsPeriodicPt e (N q) q from hNq q).iterate_mod_apply m
  have := hU.fintype
  have hUe : ∀ u : U, e u.1 ∈ U := by
    rintro ⟨p, q, hq, m, rfl⟩
    exact ⟨q, hq, m + 1, (Function.iterate_succ_apply' _ _ _).symm⟩
  let g : U → U := fun u => ⟨e u.1, hUe u⟩
  have hg : Function.Injective g := fun a b h => Subtype.ext (heinj (Subtype.mk.inj h))
  have hmain := cycles_pi_algebraicIndependent hS (fun u : U => u.1.1.1) (fun u : U => u.1.1.2)
    (fun u => u.1.2.1) (fun u => u.1.2.2.1)
    (fun i j h1 h2 => Subtype.ext (Subtype.ext (Prod.ext h1 h2)))
    (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)) (fun u => rfl)
  let f : s → Option U := fun i => match i with
    | ⟨none, _⟩ => none
    | ⟨some p, hp⟩ => some ⟨p, p, hp, 0, rfl⟩
  have hf : Function.Injective f := by
    rintro ⟨_ | p, hp⟩ ⟨_ | q, hq⟩ h <;> simp [f] at h ⊢
    exact h
  have := hmain.comp f hf
  convert this using 1
  funext i
  rcases i with ⟨_ | p, hp⟩ <;> rfl

/-- Two different maps `κ·exp`, `κ ≠ 0` algebraic, have no common periodic point. -/
theorem periodicPoint_unique_param (hS : SchanuelConjecture) (p q : PeriodicPair) (h : p.1.2 = q.1.2) :
    p = q :=
  Option.some_injective _
    ((periodicPoints_pi_algebraicIndependent hS).injective (a₁ := some p) (a₂ := some q) h)

end ExpDust.Family
