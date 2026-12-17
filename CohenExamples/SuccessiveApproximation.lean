/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.MvPowerSeries.Evaluation

/-!
# Successive approximation (Example 3.2)

This file proves Example 3.2 of *The Cohen Structure Theorem*, two instances of Theorem 3.1: if `R`
is complete for an ideal `I`, `A → R ⧸ I` is surjective and `x₁, …, x_n` generate `I`, then
`X_i ↦ x_i` defines a surjection `A⟦X₁, …, X_n⟧ → R`. Theorem 3.1 is TauCeti's
`MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete`, used here with one variable.

Part (a) takes `R = ℤ_[p]`, `I = (p)` and `A = ℤ`:

* `isAdicComplete_span_p`: `ℤ_[p]` is complete for `(p)`;
* `exists_surjection_hasSum`: Theorem 3.1 gives a surjection `ℤ⟦X⟧ → ℤ_[p]` with `X ↦ p`, so
  every `p`-adic integer is a convergent sum `∑ a_n p ^ n` with `a_n ∈ ℤ`;
* `oneThird_first_digits`: for `y = 1 / 3` in `ℤ_[5]`, `a₀ = 2`, `(y - 2) / 5 = -1 / 3` and
  `a₁ = 3`;
* `hasSum_oneThird`: `1 / 3 = 2 + 3 * 5 + 5 ^ 2 + 3 * 5 ^ 3 + 5 ^ 4 + ⋯`, and
  `3 * (2 + 3 * 5 + 5 ^ 2) = 126 ≡ 1 (mod 5 ^ 3)`.

Part (b) takes a field `K`, `A = K`, `R = K⟦t⟧` and `x₁ = t + t ^ 2`. Both `K⟦X⟧` and `K⟦t⟧` are
`PowerSeries K` here, so `t` is `PowerSeries.X` in the target.

* `complete_span_X_add_X_sq`: `R` is complete for `I = (t)`, and `x₁` generates `I`;
* `approximation_errors`: the approximations `F₂, F₃, F₄` have errors `-t ^ 2`, `2 t ^ 3 + t ^ 4`
  and `-5 t ^ 4 - 6 t ^ 5 - 2 t ^ 6`, in `I ^ 2`, `I ^ 3` and `I ^ 4`;
* `catalanSolution_spec`: the result is `F = X - X ^ 2 + 2 X ^ 3 - 5 X ^ 4 + 14 X ^ 5 - ⋯`, the
  solution of `F + F ^ 2 = X` without constant term; its coefficients are `±` the Catalan numbers,
  its truncations are `F₂, F₃, F₄`, and the surjection of Theorem 3.1 sends it to `t`.
-/

@[expose] public section

open PowerSeries Filter Topology

namespace CohenExamples.SuccessiveApproximation

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- **Example 3.2(a), sentence 1.** The ring `R = ℤ_[p]` is complete for `I = (p)`. -/
theorem isAdicComplete_span_p : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

/-- If `p ^ n` divides `y - ∑_{k < n} f k` for every `n`, then the series `∑ f k` converges to `y`
in `ℤ_[p]`. -/
theorem hasSum_of_pow_dvd {f : ℕ → ℤ_[p]} {y : ℤ_[p]}
    (h : ∀ n, (p : ℤ_[p]) ^ n ∣ y - ∑ k ∈ Finset.range n, f k) : HasSum f y := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hnorm {x : ℤ_[p]} {n : ℕ} (hx : (p : ℤ_[p]) ^ n ∣ x) : ‖x‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (Ideal.mem_span_singleton.2 hx)
  -- each term `f n` is the difference of two consecutive errors, so `p ^ n ∣ f n`
  have hf (n : ℕ) : (p : ℤ_[p]) ^ n ∣ f n := by
    have := dvd_sub (h n) ((pow_dvd_pow _ n.le_succ).trans (h (n + 1)))
    convert this using 1
    rw [Finset.sum_range_succ]
    ring
  have hs : Summable f :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hr hr1) fun n ↦ hnorm (hf n)
  rw [hs.hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1)
  rw [← norm_neg, neg_sub]
  exact hnorm (h n)

/-- A ring homomorphism `φ : ℤ⟦X⟧ → ℤ_[p]` with `X ↦ p` sends `F = ∑ a_n X ^ n` to the convergent
sum `∑ a_n p ^ n`, since it sends `F = X ^ n * G + ∑_{k < n} a_k X ^ k` to
`p ^ n * φ G + ∑_{k < n} a_k p ^ k`. -/
theorem hasSum_coeff_mul_pow (φ : ℤ⟦X⟧ →+* ℤ_[p]) (hφ : φ X = p) (F : ℤ⟦X⟧) :
    HasSum (fun n ↦ ((coeff n F : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) (φ F) := by
  refine hasSum_of_pow_dvd p fun n ↦ ?_
  have h := congrArg φ (eq_X_pow_mul_shift_add_trunc n F)
  rw [map_add, map_mul, map_pow, hφ, ← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂,
    eval₂_trunc_eq_sum_range, hφ] at h
  simp only [eq_intCast] at h
  rw [h, add_sub_cancel_right]
  exact dvd_mul_right _ _

/-- **Example 3.2(a), sentence 2.** Theorem 3.1 gives a surjection `ℤ⟦X⟧ → ℤ_[p]` with `X ↦ p`, so
every `p`-adic integer `y` is a sum `∑ a_n p ^ n` with `a_n ∈ ℤ`, converging in `ℤ_[p]`. -/
theorem exists_surjection_hasSum :
    (∃ φ : ℤ⟦X⟧ →+* ℤ_[p], Function.Surjective φ ∧ φ X = p) ∧
      ∀ y : ℤ_[p], ∃ a : ℕ → ℤ, HasSum (fun n ↦ (a n : ℤ_[p]) * (p : ℤ_[p]) ^ n) y := by
  have := isAdicComplete_span_p p
  -- Theorem 3.1 with `A = ℤ`, `x₁ = p`: every class modulo `p` contains an integer
  obtain ⟨φ, hsurj, -, hX⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete
    (σ := Unit) (I := Ideal.span {(p : ℤ_[p])}) (Int.castRingHom ℤ_[p])
    (fun q ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨PadicInt.appr z 1, Ideal.Quotient.eq.2 ?_⟩
      rw [← neg_sub, Ideal.neg_mem_iff]
      simpa using PadicInt.appr_spec 1 z)
    (fun _ ↦ (p : ℤ_[p])) (by rw [Set.range_const])
  refine ⟨⟨φ, hsurj, hX ()⟩, fun y ↦ ?_⟩
  -- writing `y = φ F`, the integers `a_n` are the coefficients of `F`
  obtain ⟨F, rfl⟩ := hsurj y
  exact ⟨fun n ↦ coeff n F, hasSum_coeff_mul_pow p φ (hX ()) F⟩

end Padic

section OneThird

/-- The number `5` is prime. -/
instance fact_prime_five : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_five⟩

/-- The number `3` is a unit of `ℤ_[5]`, since it is not divisible by `5`. -/
theorem isUnit_three : IsUnit (3 : ℤ_[5]) := by
  by_contra h
  have h3 : (3 : ℤ_[5]) ∈ IsLocalRing.maximalIdeal ℤ_[5] := (IsLocalRing.mem_maximalIdeal _).2 h
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h3
  have := (PadicInt.pow_p_dvd_int_iff (p := 5) 1 3).1 (by simpa using h3)
  norm_num at this

/-- The `5`-adic integer `y = 1 / 3`, the inverse of the unit `3` of `ℤ_[5]`. -/
noncomputable def oneThird : ℤ_[5] :=
  Ring.inverse 3

/-- `3 * (1 / 3) = 1` in `ℤ_[5]`. -/
theorem three_mul_oneThird : 3 * oneThird = 1 :=
  Ring.mul_inverse_cancel 3 isUnit_three

/-- If `5 ∣ x - c` for a digit `c < 5`, then `c` is the only digit `a < 5` with `5 ∣ x - a`. -/
theorem five_dvd_sub_iff {x : ℤ_[5]} {c : ℕ} (hc : c < 5) (h : (5 : ℤ_[5]) ∣ x - c) (a : ℕ)
    (ha : a < 5) : (5 : ℤ_[5]) ∣ x - a ↔ a = c := by
  refine ⟨fun h' ↦ ?_, by rintro rfl; exact h⟩
  have h5 : (5 : ℤ_[5]) ^ 1 ∣ ((c - a : ℤ) : ℤ_[5]) := by
    rw [pow_one]
    convert dvd_sub h' h using 1
    push_cast
    ring
  have := (PadicInt.pow_p_dvd_int_iff (p := 5) 1 (c - a)).1 (by simpa using h5)
  omega

/-- **Example 3.2(a), sentence 4.** For `y = 1 / 3` in `ℤ_[5]` and digits `a_n ∈ {0, …, 4}`, first
`3 * 2 ≡ 1 (mod 5)` gives `a₀ = 2`, the only digit with `y ≡ a₀ (mod 5)`; then
`(y - 2) / 5 = -1 / 3` and `3 * 3 ≡ -1 (mod 5)` give `a₁ = 3`, the only digit with
`(y - 2) / 5 ≡ a₁ (mod 5)`. -/
theorem oneThird_first_digits :
    (3 * 2 ≡ 1 [ZMOD 5] ∧ ∀ a : ℕ, a < 5 → ((5 : ℤ_[5]) ∣ oneThird - a ↔ a = 2)) ∧
      oneThird - 2 = 5 * -oneThird ∧
      (3 * 3 ≡ -1 [ZMOD 5] ∧ ∀ a : ℕ, a < 5 → ((5 : ℤ_[5]) ∣ -oneThird - a ↔ a = 3)) := by
  have h := three_mul_oneThird
  -- `y - 2 = 5 * (-y)` and `-y - 3 = 5 * (-2 y)`, both because `3 y = 1`
  have h2 : oneThird - 2 = 5 * -oneThird := by linear_combination 2 * h
  have h3 : -oneThird - 3 = 5 * (-2 * oneThird) := by linear_combination 3 * h
  refine ⟨⟨by decide, five_dvd_sub_iff (by norm_num) ?_⟩, h2, by decide,
    five_dvd_sub_iff (by norm_num) ?_⟩
  · exact ⟨-oneThird, by simpa using h2⟩
  · exact ⟨-2 * oneThird, by simpa using h3⟩

/-- The digits `2, 3, 1, 3, 1, 3, …` of `1 / 3` in base `5`. -/
def oneThirdDigit : ℕ → ℕ
  | 0 => 2
  | n + 1 => if n % 2 = 0 then 3 else 1

/-- The partial sums `S_n` of the digit expansion of `1 / 3` satisfy
`3 S_{n + 1} - 1 = c * 5 ^ (n + 1)`, with `c = 1` for even `n` and `c = 2` for odd `n`. -/
theorem three_mul_sum_oneThirdDigit (n : ℕ) :
    3 * ∑ k ∈ Finset.range (n + 1), (oneThirdDigit k : ℤ) * 5 ^ k - 1 =
      (if n % 2 = 0 then 1 else 2) * 5 ^ (n + 1) := by
  induction n with
  | zero => simp [oneThirdDigit]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_sub_right_comm, ih]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hn' : (n + 1) % 2 = 1 := by omega
      simp only [oneThirdDigit, hn, hn', ↓reduceIte, one_ne_zero]
      ring
    · have hn' : (n + 1) % 2 = 0 := by omega
      simp only [oneThirdDigit, hn, hn', ↓reduceIte, one_ne_zero]
      ring

/-- **Example 3.2(a), sentence 5.** Continuing, `1 / 3 = 2 + 3 * 5 + 5 ^ 2 + 3 * 5 ^ 3 + 5 ^ 4 + ⋯`:
the digits are `2, 3, 1, 3, 1, …`, in `{0, …, 4}`, and their series converges to `1 / 3` in `ℤ_[5]`;
indeed `3 * (2 + 3 * 5 + 5 ^ 2) = 126 ≡ 1 (mod 5 ^ 3)`. -/
theorem hasSum_oneThird :
    (List.range 5).map oneThirdDigit = [2, 3, 1, 3, 1] ∧ (∀ n, oneThirdDigit n < 5) ∧
      HasSum (fun n ↦ (oneThirdDigit n : ℤ_[5]) * 5 ^ n) oneThird ∧
      3 * (2 + 3 * 5 + 5 ^ 2) = 126 ∧ 126 ≡ 1 [ZMOD 5 ^ 3] := by
  refine ⟨rfl, fun n ↦ ?_, ?_, by norm_num, by decide⟩
  · rcases n with _ | n
    · simp [oneThirdDigit]
    · simp only [oneThirdDigit]
      split_ifs <;> norm_num
  -- `y - S_n = -y (3 S_n - 1)` is divisible by `5 ^ n`
  refine hasSum_of_pow_dvd 5 fun n ↦ ?_
  rw [Nat.cast_ofNat]
  rcases n with _ | n
  · simp
  have h := congrArg (fun z : ℤ ↦ (z : ℤ_[5])) (three_mul_sum_oneThirdDigit n)
  push_cast at h
  refine ⟨-oneThird * (if n % 2 = 0 then 1 else 2), ?_⟩
  linear_combination (∑ k ∈ Finset.range (n + 1), (oneThirdDigit k : ℤ_[5]) * 5 ^ k) *
    three_mul_oneThird - oneThird * h

end OneThird

section PowerSeriesExample

variable (K : Type*) [Field K]

/-- **Example 3.2(b), sentence 1.** The ring `R = K⟦t⟧` is complete for `I = (t)`, and
`x₁ = t + t ^ 2` generates `I`, since `t + t ^ 2 = t (1 + t)` with `1 + t` a unit. -/
theorem complete_span_X_add_X_sq :
    IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) K⟦X⟧ ∧
      Ideal.span {(X + X ^ 2 : K⟦X⟧)} = Ideal.span {X} := by
  refine ⟨inferInstance, ?_⟩
  have hu : IsUnit (1 + X : K⟦X⟧) := by
    rw [isUnit_iff_constantCoeff]
    simp
  rw [show (X + X ^ 2 : K⟦X⟧) = X * (1 + X) by ring]
  exact Ideal.span_singleton_mul_right_unit hu X

/-- **Example 3.2(b), sentence 2.** With `η : K[X] → K⟦t⟧` the evaluation at `x₁ = t + t ^ 2`, the
approximations `F₂ = X`, `F₃ = X - X ^ 2` and `F₄ = X - X ^ 2 + 2 X ^ 3` have errors `t - η(F_m)`
equal to `-t ^ 2`, `2 t ^ 3 + t ^ 4` and `-5 t ^ 4 - 6 t ^ 5 - 2 t ^ 6`, which lie in `I ^ 2`,
`I ^ 3` and `I ^ 4` for `I = (t)`. -/
theorem approximation_errors :
    ((X : K⟦X⟧) - Polynomial.aeval (R := K) (X + X ^ 2 : K⟦X⟧) Polynomial.X = -X ^ 2 ∧
        -X ^ 2 ∈ Ideal.span {(X : K⟦X⟧)} ^ 2) ∧
      ((X : K⟦X⟧) - Polynomial.aeval (R := K) (X + X ^ 2 : K⟦X⟧) (Polynomial.X - Polynomial.X ^ 2) =
          2 * X ^ 3 + X ^ 4 ∧ 2 * X ^ 3 + X ^ 4 ∈ Ideal.span {(X : K⟦X⟧)} ^ 3) ∧
      ((X : K⟦X⟧) - Polynomial.aeval (R := K) (X + X ^ 2 : K⟦X⟧)
            (Polynomial.X - Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) =
          -5 * X ^ 4 - 6 * X ^ 5 - 2 * X ^ 6 ∧
        -5 * X ^ 4 - 6 * X ^ 5 - 2 * X ^ 6 ∈ Ideal.span {(X : K⟦X⟧)} ^ 4) := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_sub, map_add, map_mul,
    map_pow, map_ofNat, Polynomial.aeval_X]
  refine ⟨⟨by ring, -1, by ring⟩, ⟨by ring, 2 + X, by ring⟩,
    ⟨by ring, -5 - 6 * X - 2 * X ^ 2, by ring⟩⟩

/-- The power series `F = X - X ^ 2 + 2 X ^ 3 - 5 X ^ 4 + 14 X ^ 5 - ⋯`, built from Mathlib's
Catalan series `C = ∑ C_n X ^ n` as `F = X C(-X)`. -/
noncomputable def catalanSolution : K⟦X⟧ :=
  X * rescale (-1 : K) (map (Nat.castRingHom K) catalanSeries)

/-- `F` has no constant term. -/
theorem constantCoeff_catalanSolution : constantCoeff (catalanSolution K) = 0 := by
  simp [catalanSolution]

/-- Up to sign, the coefficients of `F` are the Catalan numbers: the coefficient of `X ^ (n + 1)` is
`(-1) ^ n C_n`. -/
theorem coeff_succ_catalanSolution (n : ℕ) :
    coeff (n + 1) (catalanSolution K) = (-1) ^ n * catalan n := by
  rw [catalanSolution, coeff_succ_X_mul, coeff_rescale, coeff_map, catalanSeries_coeff]
  rfl

/-- `F + F ^ 2 = X`, from the Catalan equation `C = 1 + X C ^ 2`. -/
theorem catalanSolution_add_sq : catalanSolution K + catalanSolution K ^ 2 = X := by
  set G := rescale (-1 : K) (map (Nat.castRingHom K) catalanSeries)
  have hG : G ^ 2 * -X + 1 = G := by
    have h := congrArg (fun f ↦ rescale (-1 : K) (map (Nat.castRingHom K) f))
      catalanSeries_sq_mul_X_add_one
    simpa [G, rescale_X] using h
  change X * G + (X * G) ^ 2 = X
  linear_combination (-X) * hG

/-- `F` is the only solution of `H + H ^ 2 = X` without constant term: `(H - F) (1 + H + F) = 0`,
and `1 + H + F` has constant term `1`. -/
theorem eq_catalanSolution (H : K⟦X⟧) (h0 : constantCoeff H = 0) (hH : H + H ^ 2 = X) :
    H = catalanSolution K := by
  have h : (H - catalanSolution K) * (1 + H + catalanSolution K) = 0 := by
    linear_combination hH - catalanSolution_add_sq K
  have hne : 1 + H + catalanSolution K ≠ 0 := fun h1 ↦ by
    simpa [h0, constantCoeff_catalanSolution] using congrArg constantCoeff h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)

/-- Theorem 3.1 with `A = K` and `x₁ = t + t ^ 2` gives a surjection `φ : K⟦X⟧ → K⟦t⟧` with
`X ↦ t + t ^ 2`. -/
theorem exists_surjection_X_add_X_sq :
    ∃ φ : K⟦X⟧ →+* K⟦X⟧, Function.Surjective φ ∧ φ.comp C = C ∧ φ X = X + X ^ 2 := by
  obtain ⟨φ, hsurj, hC, hX⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete
    (σ := Unit) (I := Ideal.span {(X : K⟦X⟧)}) (C : K →+* K⟦X⟧)
    (fun q ↦ by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨constantCoeff F, Ideal.Quotient.eq.2 ?_⟩
      rw [Ideal.mem_span_singleton, X_dvd_iff]
      simp)
    (fun _ ↦ X + X ^ 2) (by rw [Set.range_const, (complete_span_X_add_X_sq K).2])
  exact ⟨φ, hsurj, hC, hX ()⟩

/-- Every ring homomorphism `φ : K⟦X⟧ → K⟦t⟧` with `X ↦ t + t ^ 2` sends `F` to `t`: `z = φ F`
satisfies `z + z ^ 2 = t + t ^ 2`, so `(z - t) (z + t + 1) = 0`, and `z` has no constant term. -/
theorem map_catalanSolution (φ : K⟦X⟧ →+* K⟦X⟧) (hφ : φ X = X + X ^ 2) :
    φ (catalanSolution K) = X := by
  have hz : φ (catalanSolution K) + φ (catalanSolution K) ^ 2 = X + X ^ 2 := by
    rw [← hφ, ← catalanSolution_add_sq K, map_add, map_pow]
  have hz0 : constantCoeff (φ (catalanSolution K)) = 0 := by
    simp [catalanSolution, hφ]
  have h : (φ (catalanSolution K) - X) * (φ (catalanSolution K) + X + 1) = 0 := by
    linear_combination hz
  have hne : φ (catalanSolution K) + X + 1 ≠ 0 := fun h1 ↦ by
    simpa [hz0] using congrArg constantCoeff h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)

/-- The truncations of `F` below degree `2`, `3`, `4` and `6`. -/
theorem trunc_catalanSolution :
    trunc 2 (catalanSolution K) = Polynomial.X ∧
      trunc 3 (catalanSolution K) = Polynomial.X - Polynomial.X ^ 2 ∧
      trunc 4 (catalanSolution K) = Polynomial.X - Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 ∧
      trunc 6 (catalanSolution K) = Polynomial.X - Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 -
        5 * Polynomial.X ^ 4 + 14 * Polynomial.X ^ 5 := by
  have hc4 : catalan 4 = 14 := by
    rw [catalan_succ]
    simp [Fin.sum_univ_succ, catalan_zero, catalan_one, catalan_two, catalan_three]
  have h0 := constantCoeff_catalanSolution K
  have h := coeff_succ_catalanSolution K
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [trunc_succ, trunc_zero', ← Polynomial.C_mul_X_pow_eq_monomial,
      coeff_zero_eq_constantCoeff_apply, h0, h, catalan_zero, catalan_one, catalan_two,
      catalan_three, hc4, map_zero, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring

/-- **Example 3.2(b), sentence 3.** The result is
`F = X - X ^ 2 + 2 X ^ 3 - 5 X ^ 4 + 14 X ^ 5 - ⋯`, the solution of `F + F ^ 2 = X` without
constant term; up to sign, its coefficients are the Catalan numbers. Its truncations are the
approximations `F₂, F₃, F₄`, and the surjection of Theorem 3.1 sends it to `t`. -/
theorem catalanSolution_spec :
    (constantCoeff (catalanSolution K) = 0 ∧ catalanSolution K + catalanSolution K ^ 2 = X) ∧
      (∀ H : K⟦X⟧, constantCoeff H = 0 → H + H ^ 2 = X → H = catalanSolution K) ∧
      (∀ n, coeff (n + 1) (catalanSolution K) = (-1) ^ n * catalan n) ∧
      trunc 6 (catalanSolution K) = Polynomial.X - Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 -
        5 * Polynomial.X ^ 4 + 14 * Polynomial.X ^ 5 ∧
      (trunc 2 (catalanSolution K) = Polynomial.X ∧
        trunc 3 (catalanSolution K) = Polynomial.X - Polynomial.X ^ 2 ∧
        trunc 4 (catalanSolution K) = Polynomial.X - Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) ∧
      ∃ φ : K⟦X⟧ →+* K⟦X⟧, Function.Surjective φ ∧ φ.comp C = C ∧ φ X = X + X ^ 2 ∧
        φ (catalanSolution K) = X := by
  obtain ⟨h2, h3, h4, h6⟩ := trunc_catalanSolution K
  obtain ⟨φ, hsurj, hC, hX⟩ := exists_surjection_X_add_X_sq K
  exact ⟨⟨constantCoeff_catalanSolution K, catalanSolution_add_sq K⟩, eq_catalanSolution K,
    coeff_succ_catalanSolution K, h6, ⟨h2, h3, h4⟩,
    ⟨φ, hsurj, hC, hX, map_catalanSolution K φ hX⟩⟩

end PowerSeriesExample

end CohenExamples.SuccessiveApproximation
