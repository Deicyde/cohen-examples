/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.LocalRing.CoefficientField
public import CohenExamples.NoCoefficientField

/-!
# Example 1.13: a coefficient field of the completion

Example 1.13 of *The Cohen Structure Theorem*. By Theorem 1.10, the completion `R̂ = lim R/𝔪ⁿ`
of the ring `R` of Example 1.12 has a coefficient field. To find one, let `u = x² + 1`, so that
`x² = -(1 - u)`. The binomial series `(1 - u)^(-1/2) = ∑ binom(2n, n) (u/4)ⁿ` converges in `R̂`,
and `ι = x (1 - u)^(-1/2) = x (1 + u/2 + 3u²/8 + ⋯)` satisfies `ι² = x²/(1 - u) = -1`. Thus
`ℝ + ℝι` is a coefficient field of `R̂`. The partial sums `x, x + xu/2, …` represent the values
`s₁(i), s₂(i), …` of the lifts `sₙ` in the proof of Theorem 1.2 with `k = ℝ`, and each comes from
the one before by the Newton step at the start of Section 1; the first step is
`x - (x² + 1)/(2x) = x + xu/(2(1 - u)) ≡ x + xu/2 (mod u²)`.

The declarations follow the sentences of the example.

1. `CompletionXSqAddOne.exists_isCoefficientField`: `R̂` has a coefficient field.
2. `LocalizationXSqAddOne.x_sq`: with `u = x² + 1`, `x² = -(1 - u)`.
3. `invSqrtSeries_sq_mul_one_sub_X`: the series `∑ cₙ Tⁿ`, `cₙ = binom(2n, n)/4ⁿ`, is
   `(1 - T)^(-1/2)`; `CompletionXSqAddOne.exists_sub_sum_mem`: it converges at `u` in `R̂`;
   `invSqrtCoeff_zero_one_two`: `c₀ = 1`, `c₁ = 1/2`, `c₂ = 3/8`;
   `CompletionXSqAddOne.sqrtNegOne_sq`: `ι² = -1`.
4. `CompletionXSqAddOne.isCoefficientField_coefficientField`: `ℝ + ℝι` is a coefficient field.
5. `LocalizationXSqAddOne.approx_one_two`: the partial sums `bₙ = x ∑_{k<n} c_k uᵏ` start with
   `x` and `x + xu/2`; `LocalizationXSqAddOne.liftMod`, `factor_liftMod_succ` and `eq_liftMod`:
   the class of `bₙ` is `sₙ(i)`, for the unique compatible lifts `sₙ : ℂ → R/𝔪ⁿ`;
   `CompletionXSqAddOne.algebraMap_approx_sub_mem`: the `bₙ` converge to `ι`;
   `LocalizationXSqAddOne.approx_succ_sub_newton_mem` and `sub_approx_succ_mem`: `b_{n+1}` is the
   Newton step from `bₙ`, and the only one; `LocalizationXSqAddOne.first_newton_step`: the first
   step.

We work with `R/𝔪ⁿ` where the text has `R̂/𝔪̂ⁿ`; the two rings are isomorphic.
-/

@[expose] public section

namespace CohenExamples

open IsLocalRing Finset

/-! ### The binomial series of `(1 - T)^(-1/2)` -/

/-- The coefficient `cₙ = binom(2n, n)/4ⁿ` of `Tⁿ` in the binomial series of `(1 - T)^(-1/2)`. -/
noncomputable def invSqrtCoeff (n : ℕ) : ℝ :=
  n.centralBinom / 4 ^ n

/-- The first coefficients of `(1 - T)^(-1/2) = 1 + T/2 + 3T²/8 + ⋯`. -/
theorem invSqrtCoeff_zero_one_two :
    invSqrtCoeff 0 = 1 ∧ invSqrtCoeff 1 = 1 / 2 ∧ invSqrtCoeff 2 = 3 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [invSqrtCoeff, Nat.centralBinom, Nat.choose]

/-- The recursion `2(n + 1) c_{n+1} = (2n + 1) cₙ`. -/
theorem two_mul_succ_mul_invSqrtCoeff_succ (n : ℕ) :
    2 * (n + 1) * invSqrtCoeff (n + 1) = (2 * n + 1) * invSqrtCoeff n := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [invSqrtCoeff, pow_succ]
  field_simp
  linear_combination 2 * h

section PowerSeries

open PowerSeries

/-- The binomial series `B = ∑ cₙ Tⁿ` of `(1 - T)^(-1/2)` in `ℝ⟦T⟧`. -/
noncomputable def invSqrtSeries : ℝ⟦X⟧ :=
  mk invSqrtCoeff

/-- The binomial series satisfies the differential equation `2(1 - T)B' = B`. -/
theorem two_mul_one_sub_X_mul_derivative_invSqrtSeries :
    2 * (1 - X) * d⁄dX invSqrtSeries = invSqrtSeries := by
  rw [show (2 : ℝ⟦X⟧) = C 2 from (map_ofNat C 2).symm, mul_sub, mul_one, sub_mul,
    mul_comm (C 2) X, mul_assoc]
  ext n
  rcases n with _ | n
  · rw [map_sub, coeff_zero_X_mul, coeff_C_mul, coeff_derivative]
    norm_num [invSqrtSeries, invSqrtCoeff, Nat.centralBinom, Nat.choose]
  · rw [map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_C_mul, coeff_derivative, coeff_derivative]
    simp only [invSqrtSeries, coeff_mk]
    have := two_mul_succ_mul_invSqrtCoeff_succ (n + 1)
    push_cast at this ⊢
    linear_combination this

/-- The binomial series is `(1 - T)^(-1/2)`: `B² (1 - T) = 1`. -/
theorem invSqrtSeries_sq_mul_one_sub_X : invSqrtSeries ^ 2 * (1 - X) = 1 := by
  apply derivative.ext
  · rw [derivative_one, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [map_sub, derivative_one, derivative_X, smul_eq_mul]
    linear_combination invSqrtSeries * two_mul_one_sub_X_mul_derivative_invSqrtSeries
  · simp [invSqrtSeries, invSqrtCoeff]

/-- The truncations `P_N = ∑_{k<N} c_k Tᵏ` satisfy `T^N ∣ P_N² (1 - T) - 1`. -/
theorem X_pow_dvd_trunc_sq_mul_sub_one (N : ℕ) :
    Polynomial.X ^ N ∣ trunc N invSqrtSeries ^ 2 * (1 - Polynomial.X) - 1 := by
  obtain ⟨q, hq⟩ : X ^ N ∣ invSqrtSeries - (trunc N invSqrtSeries : ℝ⟦X⟧) := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp [Polynomial.coeff_coe, coeff_trunc, hm]
  have hP : (trunc N invSqrtSeries : ℝ⟦X⟧) = invSqrtSeries - X ^ N * q := by
    rw [← hq]
    ring
  have h : X ^ N ∣
      ((trunc N invSqrtSeries ^ 2 * (1 - Polynomial.X) - 1 : Polynomial ℝ) : ℝ⟦X⟧) := by
    refine ⟨-((2 * invSqrtSeries * q - X ^ N * q ^ 2) * (1 - X)), ?_⟩
    push_cast
    rw [hP]
    linear_combination invSqrtSeries_sq_mul_one_sub_X
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [← Polynomial.coeff_coe]
  exact X_pow_dvd_iff.mp h d hd

end PowerSeries

/-- If `v ∈ I` in an `ℝ`-algebra, then `(∑_{k<N} c_k vᵏ)² (1 - v) ≡ 1` modulo `I^N`. -/
theorem sum_sq_mul_one_sub_sub_one_mem {S : Type*} [CommRing S] [Algebra ℝ S] {I : Ideal S}
    {v : S} (hv : v ∈ I) (N : ℕ) :
    (∑ k ∈ range N, invSqrtCoeff k • v ^ k) ^ 2 * (1 - v) - 1 ∈ I ^ N := by
  rcases N with _ | N
  · simp
  have hsum : Polynomial.aeval v (PowerSeries.trunc (N + 1) invSqrtSeries) =
      ∑ k ∈ range (N + 1), invSqrtCoeff k • v ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ _)]
    refine sum_congr rfl fun k hk ↦ ?_
    simp [PowerSeries.coeff_trunc, mem_range.mp hk, invSqrtSeries]
  obtain ⟨q, hq⟩ := X_pow_dvd_trunc_sq_mul_sub_one (N + 1)
  have h := congrArg (Polynomial.aeval v) hq
  simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, hsum] at h
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hv _)

/-- If `h ∈ Iⁿ` with `n ≥ 1`, then `h² ∈ I^{n+1}`. -/
theorem sq_mem_pow_succ {S : Type*} [CommRing S] {I : Ideal S} {n : ℕ} (hn : 1 ≤ n) {h : S}
    (hh : h ∈ I ^ n) : h ^ 2 ∈ I ^ (n + 1) := by
  have := Ideal.mul_mem_mul hh hh
  rw [← pow_add, ← sq] at this
  exact Ideal.pow_le_pow_right (by omega) this

/-! ### The ring `R` -/

namespace LocalizationXSqAddOne

/-- The element `u = x² + 1` of `R`. -/
noncomputable def u : LocalizationXSqAddOne :=
  x ^ 2 + 1

/-- With `u = x² + 1`, we have `x² = -(1 - u)`. -/
theorem x_sq : x ^ 2 = -(1 - u) := by
  rw [u]
  ring

/-- The element `u = x² + 1` lies in the maximal ideal of `R`. -/
theorem u_mem_maximalIdeal : u ∈ maximalIdeal LocalizationXSqAddOne := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  have : u = algebraMap (Polynomial ℝ) LocalizationXSqAddOne (Polynomial.X ^ 2 + 1) := by
    simp [u, x]
  rw [this]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)

/-- `2` is a unit of `R`. -/
theorem isUnit_two : IsUnit (2 : LocalizationXSqAddOne) := by
  have := (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0)).map
    (algebraMap ℝ LocalizationXSqAddOne)
  rwa [map_ofNat] at this

/-- `x` is a unit of `R`, since `x² = u - 1` with `u ∈ 𝔪`. -/
theorem isUnit_x : IsUnit x := by
  rw [← notMem_maximalIdeal]
  intro hx
  refine (notMem_maximalIdeal (R := LocalizationXSqAddOne)).mpr isUnit_one ?_
  rw [show (1 : LocalizationXSqAddOne) = u - x * x by rw [u]; ring]
  exact sub_mem u_mem_maximalIdeal (Ideal.mul_mem_left _ _ hx)

/-- The partial sum `bₙ = x ∑_{k<n} c_k uᵏ` of the series `x (1 - u)^(-1/2)`. -/
noncomputable def approx (n : ℕ) : LocalizationXSqAddOne :=
  x * ∑ k ∈ range n, invSqrtCoeff k • u ^ k

/-- The first partial sums are `b₁ = x` and `b₂ = x + xu/2`. -/
theorem approx_one_two : approx 1 = x ∧ approx 2 = x + (1 / 2 : ℝ) • (x * u) := by
  obtain ⟨h0, h1, -⟩ := invSqrtCoeff_zero_one_two
  refine ⟨?_, ?_⟩ <;> simp [approx, sum_range_succ, h0, h1, mul_add]

/-- `bₙ² + 1 ∈ 𝔪ⁿ`: the class of `bₙ` is a square root of `-1` in `R/𝔪ⁿ`. -/
theorem approx_sq_add_one_mem (n : ℕ) :
    approx n ^ 2 + 1 ∈ maximalIdeal LocalizationXSqAddOne ^ n := by
  have h := sum_sq_mul_one_sub_sub_one_mem u_mem_maximalIdeal n
  rw [show approx n ^ 2 + 1 = -((∑ k ∈ range n, invSqrtCoeff k • u ^ k) ^ 2 * (1 - u) - 1) by
    rw [approx, mul_pow, x_sq]; ring]
  exact neg_mem h

/-- `b_{n+1} ≡ bₙ (mod 𝔪ⁿ)`. -/
theorem approx_succ_sub_mem (n : ℕ) :
    approx (n + 1) - approx n ∈ maximalIdeal LocalizationXSqAddOne ^ n := by
  rw [approx, approx, sum_range_succ, mul_add, add_sub_cancel_left, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow u_mem_maximalIdeal n))

/-- For `n ≥ 1`, `bₙ ≡ x (mod 𝔪)`. -/
theorem approx_sub_x_mem {n : ℕ} (hn : 1 ≤ n) :
    approx n - x ∈ maximalIdeal LocalizationXSqAddOne := by
  induction n, hn using Nat.le_induction with
  | base => simp [approx_one_two.1]
  | succ n hn ih =>
    rw [show approx (n + 1) - x = (approx (n + 1) - approx n) + (approx n - x) by ring]
    exact add_mem (Ideal.pow_le_self (by omega) (approx_succ_sub_mem n)) ih

/-- For `n ≥ 1`, `2bₙ` is a unit of `R`. -/
theorem isUnit_two_mul_approx {n : ℕ} (hn : 1 ≤ n) : IsUnit (2 * approx n) := by
  refine isUnit_two.mul ?_
  rw [← notMem_maximalIdeal]
  intro h
  exact notMem_maximalIdeal.mpr isUnit_x (by simpa using sub_mem h (approx_sub_x_mem hn))

/-- The Newton step of Section 1: for `n ≥ 1`,
`b_{n+1} ≡ bₙ - (bₙ² + 1)/(2bₙ) (mod 𝔪^{n+1})`. -/
theorem approx_succ_sub_newton_mem {n : ℕ} (hn : 1 ≤ n) :
    approx (n + 1) - (approx n - (approx n ^ 2 + 1) * Ring.inverse (2 * approx n)) ∈
      maximalIdeal LocalizationXSqAddOne ^ (n + 1) := by
  have hu := isUnit_two_mul_approx hn
  -- `h = b_{n+1} - bₙ ∈ 𝔪ⁿ`, so `h² ∈ 𝔪^{n+1}` and `bₙ² + 1 + 2bₙh ∈ 𝔪^{n+1}`.
  have hsq := sq_mem_pow_succ hn (approx_succ_sub_mem n)
  rw [← Ideal.unit_mul_mem_iff_mem _ hu]
  convert sub_mem (approx_sq_add_one_mem (n + 1)) hsq using 1
  linear_combination (approx n ^ 2 + 1) * Ring.mul_inverse_cancel _ hu

/-- The Newton step is unique: for `n ≥ 1`, a lift `b` of `bₙ` modulo `𝔪ⁿ` whose square is
`-1` modulo `𝔪^{n+1}` is congruent to `b_{n+1}` modulo `𝔪^{n+1}`. -/
theorem sub_approx_succ_mem {n : ℕ} (hn : 1 ≤ n) {b : LocalizationXSqAddOne}
    (h₁ : b - approx n ∈ maximalIdeal LocalizationXSqAddOne ^ n)
    (h₂ : b ^ 2 + 1 ∈ maximalIdeal LocalizationXSqAddOne ^ (n + 1)) :
    b - approx (n + 1) ∈ maximalIdeal LocalizationXSqAddOne ^ (n + 1) := by
  have hd : b - approx (n + 1) ∈ maximalIdeal LocalizationXSqAddOne ^ n := by
    simpa using sub_mem h₁ (approx_succ_sub_mem n)
  rw [← Ideal.unit_mul_mem_iff_mem _ (isUnit_two_mul_approx (by omega : 1 ≤ n + 1))]
  convert sub_mem (sub_mem h₂ (approx_sq_add_one_mem (n + 1))) (sq_mem_pow_succ hn hd) using 1
  ring

/-- If `b ≡ x (mod 𝔪)` and `b² + 1 ∈ 𝔪ⁿ` with `n ≥ 1`, then `b ≡ bₙ (mod 𝔪ⁿ)`. -/
theorem sub_approx_mem_of_sq_add_one_mem {n : ℕ} (hn : 1 ≤ n) {b : LocalizationXSqAddOne}
    (hx : b - x ∈ maximalIdeal LocalizationXSqAddOne)
    (hb : b ^ 2 + 1 ∈ maximalIdeal LocalizationXSqAddOne ^ n) :
    b - approx n ∈ maximalIdeal LocalizationXSqAddOne ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simpa [approx_one_two.1] using hx
  | succ n hn ih => exact sub_approx_succ_mem hn (ih (Ideal.pow_le_pow_right n.le_succ hb)) hb

/-- The lift `sₙ : ℂ → R/𝔪ⁿ` in the proof of Theorem 1.2, sending `i` to the class of `bₙ`. -/
noncomputable def liftMod (n : ℕ) :
    ℂ →ₐ[ℝ] LocalizationXSqAddOne ⧸ maximalIdeal LocalizationXSqAddOne ^ n :=
  Complex.lift ⟨Ideal.Quotient.mk _ (approx n), by
    rw [← map_mul, ← sub_eq_zero, sub_neg_eq_add, ← map_one (Ideal.Quotient.mk _), ← map_add,
      Ideal.Quotient.eq_zero_iff_mem, ← sq]
    exact approx_sq_add_one_mem n⟩

/-- The value `sₙ(i)` is the class of `bₙ`. -/
theorem liftMod_I (n : ℕ) : liftMod n Complex.I = Ideal.Quotient.mk _ (approx n) := by
  simp [liftMod]

/-- The lifts are compatible: `s_{n+1}` followed by `R/𝔪^{n+1} → R/𝔪ⁿ` is `sₙ`. -/
theorem factor_liftMod_succ (n : ℕ) (z : ℂ) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (liftMod (n + 1) z) = liftMod n z := by
  have : (Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_pow_right n.le_succ)).comp (liftMod (n + 1)) =
      liftMod n := by
    refine Complex.algHom_ext ?_
    rw [AlgHom.comp_apply, liftMod_I, liftMod_I, Ideal.Quotient.factorₐ_apply,
      Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact approx_succ_sub_mem n
  exact congr($this z)

/-- The residue isomorphism `K ≅ ℂ` sends the residue of `x` to `i`, so `s₁` is its inverse. -/
theorem residueFieldEquiv_residue_x : residueFieldEquiv (residue _ x) = Complex.I := by
  simp [x]

/-- The lifts are unique: for `n ≥ 1`, an `ℝ`-algebra map `t : ℂ → R/𝔪ⁿ` lifting `s₁`, that is,
with `t(i) ≡ x (mod 𝔪)`, is `sₙ`. -/
theorem eq_liftMod {n : ℕ} (hn : 1 ≤ n)
    (t : ℂ →ₐ[ℝ] LocalizationXSqAddOne ⧸ maximalIdeal LocalizationXSqAddOne ^ n)
    (ht : Ideal.Quotient.factor (Ideal.pow_le_self (by omega)) (t Complex.I) = residue _ x) :
    t = liftMod n := by
  refine Complex.algHom_ext ?_
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (t Complex.I)
  rw [liftMod_I, ← hb, Ideal.Quotient.eq]
  refine sub_approx_mem_of_sq_add_one_mem hn ?_ ?_
  · rw [← hb, Ideal.Quotient.factor_mk] at ht
    exact Ideal.Quotient.eq.mp ht
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, hb, ← map_pow, Complex.I_sq]
    simp

/-- The first Newton step: `x - (x² + 1)/(2x) = x + xu/(2(1 - u)) ≡ x + xu/2 (mod u²)`. -/
theorem first_newton_step :
    x - (x ^ 2 + 1) * Ring.inverse (2 * x) = x + x * u * Ring.inverse (2 * (1 - u)) ∧
      x + x * u * Ring.inverse (2 * (1 - u)) - (x + (1 / 2 : ℝ) • (x * u)) ∈
        Ideal.span {u ^ 2} := by
  have hx := Ring.mul_inverse_cancel _ (isUnit_two.mul isUnit_x)
  have hu : 2 * (1 - u) * Ring.inverse (2 * (1 - u)) = 1 := by
    refine Ring.mul_inverse_cancel _ ?_
    rw [show 2 * (1 - u) = -(2 * x ^ 2) by rw [x_sq]; ring]
    exact (isUnit_two.mul (isUnit_x.pow 2)).neg
  have hux : u = x ^ 2 + 1 := rfl
  have hhalf : algebraMap ℝ LocalizationXSqAddOne (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℝ LocalizationXSqAddOne) 2, ← map_mul]
    norm_num
  refine ⟨?_, Ideal.mem_span_singleton'.mpr ⟨x * Ring.inverse (2 * (1 - u)), ?_⟩⟩
  · linear_combination (u * Ring.inverse (2 * x)) * hu +
      (x * u * Ring.inverse (2 * (1 - u))) * hx +
      (2 * u * Ring.inverse (2 * x) * Ring.inverse (2 * (1 - u)) + Ring.inverse (2 * x)) * hux
  · rw [Algebra.smul_def]
    linear_combination (-(algebraMap ℝ LocalizationXSqAddOne (1 / 2) * x * u)) * hu +
      (x * u * (1 - u) * Ring.inverse (2 * (1 - u))) * hhalf

/-- Every element of `R` is congruent modulo `𝔪` to `a + bx` for some real numbers `a` and `b`. -/
theorem exists_sub_mem (r : LocalizationXSqAddOne) :
    ∃ a b : ℝ, r - (algebraMap ℝ _ a + b • x) ∈ maximalIdeal LocalizationXSqAddOne := by
  obtain ⟨c, hc⟩ : ∃ c, residueFieldEquiv (residue _ r) = c := ⟨_, rfl⟩
  refine ⟨c.re, c.im, ?_⟩
  have : algebraMap ℝ _ c.re + c.im • x = algebraMap (Polynomial ℝ) LocalizationXSqAddOne
      (Polynomial.C c.re + Polynomial.C c.im * Polynomial.X) := by
    simp [x, Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ (Polynomial ℝ)
      LocalizationXSqAddOne]
  rw [this, ← Ideal.Quotient.eq]
  apply residueFieldEquiv.injective
  change residueFieldEquiv (residue _ r) = residueFieldEquiv (residue _ (algebraMap _ _ _))
  rw [residueFieldEquiv_residue_algebraMap, hc]
  simp [Complex.re_add_im]

end LocalizationXSqAddOne

/-! ### The completion `R̂` -/

/-- The completion `R̂ = lim R/𝔪ⁿ` of the ring `R` of Example 1.12. -/
abbrev CompletionXSqAddOne : Type :=
  AdicCompletion (maximalIdeal LocalizationXSqAddOne) LocalizationXSqAddOne

namespace CompletionXSqAddOne

/-- By Theorem 1.10, `R̂` has a coefficient field. -/
theorem exists_isCoefficientField : ∃ k : Subring CompletionXSqAddOne, IsCoefficientField k := by
  obtain ⟨s, hs⟩ := TauCeti.exists_residueFieldSection ℝ CompletionXSqAddOne
  exact ⟨_, isCoefficientField_range hs⟩

/-- The image of `x` in `R̂`. -/
noncomputable def x : CompletionXSqAddOne :=
  algebraMap LocalizationXSqAddOne _ LocalizationXSqAddOne.x

/-- The image of `u = x² + 1` in `R̂`. -/
noncomputable def u : CompletionXSqAddOne :=
  algebraMap LocalizationXSqAddOne _ LocalizationXSqAddOne.u

/-- In `R̂`, `x² = -(1 - u)`. -/
theorem x_sq : x ^ 2 = -(1 - u) := by
  rw [x, u, ← map_pow, LocalizationXSqAddOne.x_sq, map_neg, map_sub, map_one]

/-- The element `u` lies in the maximal ideal of `R̂`. -/
theorem u_mem_maximalIdeal : u ∈ maximalIdeal CompletionXSqAddOne := by
  rw [AdicCompletion.maximalIdeal_eq_map]
  exact Ideal.mem_map_of_mem _ LocalizationXSqAddOne.u_mem_maximalIdeal

/-- The binomial series `∑ cₙ uⁿ` converges in `R̂`: some `y` satisfies
`y ≡ ∑_{k<N} c_k uᵏ (mod 𝔪̂^N)` for every `N`. -/
theorem exists_sub_sum_mem : ∃ y : CompletionXSqAddOne, ∀ N : ℕ,
    y - ∑ k ∈ range N, invSqrtCoeff k • u ^ k ∈ maximalIdeal CompletionXSqAddOne ^ N := by
  have hI (n : ℕ) : (maximalIdeal CompletionXSqAddOne ^ n • ⊤ :
      Submodule CompletionXSqAddOne CompletionXSqAddOne) =
        maximalIdeal CompletionXSqAddOne ^ n := by
    rw [smul_eq_mul, Ideal.mul_top]
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := maximalIdeal CompletionXSqAddOne) inferInstance
    (f := fun N ↦ ∑ k ∈ range N, invSqrtCoeff k • u ^ k) fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, hI, ← neg_sub, ← sum_Ico_eq_sub _ hmn]
      refine neg_mem (Ideal.sum_mem _ fun k hk ↦ ?_)
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _
        (Ideal.pow_le_pow_right (mem_Ico.mp hk).1 (Ideal.pow_mem_pow u_mem_maximalIdeal k))
  refine ⟨y, fun N ↦ ?_⟩
  have := SModEq.sub_mem.mp (hy N)
  rw [hI] at this
  rw [← neg_sub]
  exact neg_mem this

/-- The sum `y = (1 - u)^(-1/2) = ∑ cₙ uⁿ` in `R̂`. -/
noncomputable def invSqrtOneSubU : CompletionXSqAddOne :=
  exists_sub_sum_mem.choose

/-- `y ≡ ∑_{k<N} c_k uᵏ (mod 𝔪̂^N)`. -/
theorem invSqrtOneSubU_sub_sum_mem (N : ℕ) :
    invSqrtOneSubU - ∑ k ∈ range N, invSqrtCoeff k • u ^ k ∈
      maximalIdeal CompletionXSqAddOne ^ N :=
  exists_sub_sum_mem.choose_spec N

/-- `y² (1 - u) = 1`, so `y = (1 - u)^(-1/2)`. -/
theorem invSqrtOneSubU_sq_mul : invSqrtOneSubU ^ 2 * (1 - u) = 1 := by
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal CompletionXSqAddOne)]
  intro N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have he := invSqrtOneSubU_sub_sum_mem N
  set f := ∑ k ∈ range N, invSqrtCoeff k • u ^ k
  rw [show invSqrtOneSubU ^ 2 * (1 - u) - 1 = (f ^ 2 * (1 - u) - 1) +
    (invSqrtOneSubU - f) * ((invSqrtOneSubU + f) * (1 - u)) by ring]
  exact add_mem (sum_sq_mul_one_sub_sub_one_mem u_mem_maximalIdeal N) (Ideal.mul_mem_right _ _ he)

/-- The element `ι = x (1 - u)^(-1/2)` of `R̂`. -/
noncomputable def sqrtNegOne : CompletionXSqAddOne :=
  x * invSqrtOneSubU

/-- `ι² = x²/(1 - u) = -1`. -/
theorem sqrtNegOne_sq : sqrtNegOne ^ 2 = -1 := by
  -- `ι² = x² y²` with `y² (1 - u) = 1`, and `x² = -(1 - u)`.
  rw [sqrtNegOne, mul_pow, x_sq]
  linear_combination (-1 : CompletionXSqAddOne) * invSqrtOneSubU_sq_mul

/-- The `ℝ`-algebra map `ℂ → R̂`, `a + bi ↦ a + bι`. -/
noncomputable def ofComplex : ℂ →ₐ[ℝ] CompletionXSqAddOne :=
  Complex.lift ⟨sqrtNegOne, by rw [← sq, sqrtNegOne_sq]⟩

/-- `ofComplex (a + bi) = a + bι`. -/
theorem ofComplex_apply (z : ℂ) :
    ofComplex z = algebraMap ℝ CompletionXSqAddOne z.re + z.im • sqrtNegOne := by
  simp [ofComplex, Complex.liftAux_apply]

/-- `ofComplex i = ι`. -/
theorem ofComplex_I : ofComplex Complex.I = sqrtNegOne := by
  simp [ofComplex_apply]

/-- The subring `ℝ + ℝι` of `R̂`, the image of `ofComplex`. -/
noncomputable def coefficientField : Subring CompletionXSqAddOne :=
  ofComplex.toRingHom.range

/-- The elements of `ℝ + ℝι` are the `a + bι` with `a` and `b` real. -/
theorem mem_coefficientField {z : CompletionXSqAddOne} :
    z ∈ coefficientField ↔ ∃ a b : ℝ, z = algebraMap ℝ _ a + b • sqrtNegOne := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.re, c.im, ofComplex_apply c⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, ofComplex_apply _⟩

/-- `ι ≡ x (mod 𝔪̂)`, since `y ≡ c₀ = 1`. -/
theorem sqrtNegOne_sub_x_mem : sqrtNegOne - x ∈ maximalIdeal CompletionXSqAddOne := by
  have h := invSqrtOneSubU_sub_sum_mem 1
  simp only [range_one, sum_singleton, pow_zero, invSqrtCoeff_zero_one_two.1, one_smul,
    pow_one] at h
  rw [show sqrtNegOne - x = x * (invSqrtOneSubU - 1) by rw [sqrtNegOne]; ring]
  exact Ideal.mul_mem_left _ _ h

/-- Every element of `R̂` is congruent modulo `𝔪̂` to some `a + bι`. -/
theorem exists_ofComplex_sub_mem (z : CompletionXSqAddOne) :
    ∃ c : ℂ, z - ofComplex c ∈ maximalIdeal CompletionXSqAddOne := by
  obtain ⟨w, hw⟩ := (AdicCompletion.residueField_map_bijective LocalizationXSqAddOne).2
    (residue _ z)
  obtain ⟨r, rfl⟩ := residue_surjective w
  obtain ⟨a, b, hab⟩ := LocalizationXSqAddOne.exists_sub_mem r
  refine ⟨⟨a, b⟩, ?_⟩
  rw [ResidueField.map_residue] at hw
  have h₁ : z - algebraMap _ _ r ∈ maximalIdeal CompletionXSqAddOne :=
    Ideal.Quotient.eq.mp hw.symm
  have h₂ : algebraMap _ _ r - (algebraMap ℝ _ a + b • x) ∈ maximalIdeal CompletionXSqAddOne := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    convert Ideal.mem_map_of_mem (algebraMap LocalizationXSqAddOne CompletionXSqAddOne) hab using 1
    simp [x, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have h₃ : -(b • (sqrtNegOne - x)) ∈ maximalIdeal CompletionXSqAddOne := by
    rw [Algebra.smul_def]
    exact neg_mem (Ideal.mul_mem_left _ _ sqrtNegOne_sub_x_mem)
  convert add_mem (add_mem h₁ h₂) h₃ using 1
  rw [ofComplex_apply, smul_sub]
  abel

/-- `ℝ + ℝι` is a coefficient field of `R̂`. -/
theorem isCoefficientField_coefficientField : IsCoefficientField coefficientField := by
  constructor
  · rintro ⟨_, c, rfl⟩ ⟨_, d, rfl⟩ h
    obtain rfl : c = d := ((residue CompletionXSqAddOne).comp ofComplex.toRingHom).injective h
    rfl
  · intro w
    obtain ⟨z, rfl⟩ := residue_surjective w
    obtain ⟨c, hc⟩ := exists_ofComplex_sub_mem z
    exact ⟨⟨ofComplex c, c, rfl⟩, (Ideal.Quotient.eq.mpr hc).symm⟩

/-- The partial sums `bₙ` converge to `ι`: `bₙ ≡ ι (mod 𝔪̂ⁿ)`. -/
theorem algebraMap_approx_sub_mem (n : ℕ) :
    algebraMap _ _ (LocalizationXSqAddOne.approx n) - sqrtNegOne ∈
      maximalIdeal CompletionXSqAddOne ^ n := by
  rw [show algebraMap _ _ (LocalizationXSqAddOne.approx n) - sqrtNegOne =
      -(x * (invSqrtOneSubU - ∑ k ∈ range n, invSqrtCoeff k • u ^ k)) by
    simp [LocalizationXSqAddOne.approx, sqrtNegOne, x, u, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply]
    ring]
  exact neg_mem (Ideal.mul_mem_left _ _ (invSqrtOneSubU_sub_sum_mem n))

end CompletionXSqAddOne

end CohenExamples
