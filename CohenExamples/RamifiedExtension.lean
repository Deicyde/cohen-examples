/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.MvPowerSeries.Evaluation

/-!
# A ramified extension of `ℤ_[p]` (Example 5.10)

This file proves Example 5.10 of *The Cohen Structure Theorem*, which presents the ring
`R = ℤ_[p][√p]` as a quotient of `ℤ_[p]⟦X⟧`. Here `R` is `PadicIntSqrt p`, the ring
`AdjoinRoot (X ^ 2 - p)` over `ℤ_[p]`, and `√p` is `sqrtP p`, the class of `X`.

* `complete_local`: `R = ℤ_[p] ⊕ ℤ_[p] √p`, and `R` is a complete local ring with maximal ideal
  `(√p)` and residue field `𝔽_p`;
* `exists_surjection`: `X ↦ √p` defines a surjection `φ : ℤ_[p]⟦X⟧ → R`. The text obtains it from
  Proposition 5.9 and `W(𝔽_p) ≅ ℤ_[p]`; here it comes directly from Theorem 3.1 (TauCeti's
  `MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete`) with `A = ℤ_[p]`;
* `eq_mul_add`: replacing `X ^ 2` by `p` in every monomial changes `F = ∑ a_j X ^ j` by
  `(X ^ 2 - p) G`, where the coefficient of `X ^ d` in `G` is `∑_{i ≥ 0} a_{d + 2 + 2 i} p ^ i`;
* `exists_sub_mem_span`: so `F` is congruent modulo `X ^ 2 - p` to some `a + b X`, which `φ` sends
  to `a + b √p ≠ 0` unless `a = b = 0`;
* `exists_ringEquiv`: hence `R ≅ ℤ_[p]⟦X⟧ ⧸ (X ^ 2 - p)`.

The completeness of `R` is proved by hand: `(√p) ^ (2 n) = (p ^ n)` acts coordinatewise on
`R = ℤ_[p] ⊕ ℤ_[p] √p`, so `(√p)`-adic limits in `R` come from `p`-adic limits in `ℤ_[p]`.
-/

@[expose] public section

open PowerSeries IsLocalRing

namespace CohenExamples.RamifiedExtension

variable (p : ℕ) [Fact p.Prime]

/-- The monic polynomial `X ^ 2 - p` over `ℤ_[p]`. -/
noncomputable abbrev sqPoly : Polynomial ℤ_[p] :=
  Polynomial.X ^ 2 - Polynomial.C (p : ℤ_[p])

/-- The polynomial `X ^ 2 - p` is monic. -/
theorem sqPoly_monic : (sqPoly p).Monic :=
  Polynomial.monic_X_pow_sub_C _ two_ne_zero

/-- The ring `R = ℤ_[p][√p] = ℤ_[p][X] ⧸ (X ^ 2 - p)`. -/
abbrev PadicIntSqrt : Type :=
  AdjoinRoot (sqPoly p)

/-- The element `√p` of `R`, the class of `X`. -/
noncomputable def sqrtP : PadicIntSqrt p :=
  AdjoinRoot.root (sqPoly p)

/-- The structure map `ℤ_[p] → R`. -/
local notation "ι" => algebraMap ℤ_[p] (PadicIntSqrt p)

/-- `√p ^ 2 = p` in `R`. -/
theorem sqrtP_sq : sqrtP p ^ 2 = p := by
  have h := AdjoinRoot.eval₂_root (sqPoly p)
  rwa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_natCast,
    sub_eq_zero] at h

/-- Every element of `R` is `a + b √p` with `a, b ∈ ℤ_[p]`: reduce a polynomial modulo the monic
polynomial `X ^ 2 - p`. -/
theorem exists_eq_add_mul (r : PadicIntSqrt p) : ∃ a b : ℤ_[p], r = ι a + ι b * sqrtP p := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  have hq : (f %ₘ sqPoly p).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_modByMonic_lt f (sqPoly_monic p) fun h ↦ by
      simpa using congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow_sub_C] at h
    omega
  have hf : AdjoinRoot.mk (sqPoly p) f = AdjoinRoot.mk (sqPoly p) (f %ₘ sqPoly p) := by
    rw [AdjoinRoot.mk_eq_mk, Polynomial.modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  refine ⟨(f %ₘ sqPoly p).coeff 0, (f %ₘ sqPoly p).coeff 1, ?_⟩
  rw [hf]
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq]
  simp [sqrtP, AdjoinRoot.algebraMap_eq, add_comm]

/-- `a + b √p = 0` only for `a = b = 0`: the polynomial `b X + a` has degree `< 2`, so it is its own
remainder modulo `X ^ 2 - p`. -/
theorem eq_zero_of_add_mul_eq_zero {a b : ℤ_[p]} (h : ι a + ι b * sqrtP p = 0) :
    a = 0 ∧ b = 0 := by
  have h1 : AdjoinRoot.mk (sqPoly p) (Polynomial.C b * Polynomial.X + Polynomial.C a) = 0 := by
    rw [← h]
    simp [sqrtP, AdjoinRoot.algebraMap_eq, add_comm]
  have h2 := congrArg (AdjoinRoot.modByMonicHom (sqPoly_monic p)) h1
  rw [AdjoinRoot.modByMonicHom_mk, map_zero, (Polynomial.modByMonic_eq_self_iff (sqPoly_monic p)).2
    (by rw [Polynomial.degree_X_pow_sub_C two_pos]; exact Polynomial.degree_linear_lt)] at h2
  have ha := congrArg (Polynomial.coeff · 0) h2
  have hb := congrArg (Polynomial.coeff · 1) h2
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    Polynomial.coeff_zero] at ha hb
  simpa using And.intro ha hb

/-- The residue map `R → 𝔽_p`, sending `a + b √p` to the residue of `a`. -/
noncomputable def residue : PadicIntSqrt p →+* ZMod p :=
  AdjoinRoot.lift PadicInt.toZMod 0 (by simp [sqPoly])

/-- The residue of `a + b √p` is the residue of `a`. -/
theorem residue_add_mul (a b : ℤ_[p]) :
    residue p (ι a + ι b * sqrtP p) = PadicInt.toZMod a := by
  simp [residue, sqrtP, AdjoinRoot.algebraMap_eq]

/-- A `p`-adic integer is a unit exactly when its residue is nonzero. -/
theorem isUnit_iff_toZMod_ne_zero (z : ℤ_[p]) : IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [ne_eq, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_not]

/-- An element of `R` is a unit exactly when its residue is nonzero: for `r = a + b √p` with `a` a
unit, `(a + b √p) (a - b √p) = a ^ 2 - b ^ 2 p` is a unit of `ℤ_[p]`. -/
theorem isUnit_iff_residue_ne_zero (r : PadicIntSqrt p) : IsUnit r ↔ residue p r ≠ 0 := by
  refine ⟨fun h ↦ (h.map (residue p)).ne_zero, fun h ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_eq_add_mul p r
  rw [residue_add_mul] at h
  have hu : IsUnit (a ^ 2 - b ^ 2 * p) := by
    rw [isUnit_iff_toZMod_ne_zero]
    simpa using h
  have hmul : (ι a + ι b * sqrtP p) * (ι a - ι b * sqrtP p) = ι (a ^ 2 - b ^ 2 * p) := by
    rw [map_sub, map_pow, map_mul, map_pow, map_natCast, ← sqrtP_sq]
    ring
  exact isUnit_of_mul_isUnit_left (hmul ▸ hu.map ι)

/-- An element of `R` lies in `(√p)` exactly when its residue is zero. -/
theorem mem_span_sqrtP_iff (r : PadicIntSqrt p) :
    r ∈ Ideal.span {sqrtP p} ↔ residue p r = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    simp [residue, sqrtP]
  · intro h
    obtain ⟨a, b, rfl⟩ := exists_eq_add_mul p r
    rw [residue_add_mul, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at h
    obtain ⟨c, rfl⟩ := h
    -- `p c + b √p = √p (c √p + b)`
    exact ⟨ι c * sqrtP p + ι b, by rw [map_mul, map_natCast, ← sqrtP_sq]; ring⟩

/-- The ring `R` is nontrivial, since it maps onto `𝔽_p`. -/
instance nontrivial : Nontrivial (PadicIntSqrt p) :=
  (residue p).domain_nontrivial

/-- The ring `R` is local: its nonunits are the elements with residue zero. -/
instance isLocalRing : IsLocalRing (PadicIntSqrt p) :=
  IsLocalRing.of_nonunits_add fun a b ha hb ↦ by
    simp only [mem_nonunits_iff, isUnit_iff_residue_ne_zero, not_not, map_add] at ha hb ⊢
    rw [ha, hb, add_zero]

/-- The maximal ideal of `R` is `(√p)`. -/
theorem maximalIdeal_eq : maximalIdeal (PadicIntSqrt p) = Ideal.span {sqrtP p} := by
  ext r
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_residue_ne_zero, not_not,
    mem_span_sqrtP_iff]

/-- The residue field of `R` is `𝔽_p`. -/
noncomputable def residueFieldEquiv : ResidueField (PadicIntSqrt p) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (by ext r; rw [maximalIdeal_eq, mem_span_sqrtP_iff, RingHom.mem_ker])).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (residue p)))

/-- In a commutative ring, `x ≡ y` modulo `I ^ n • ⊤` exactly when `x - y ∈ I ^ n`. -/
theorem sModEq_iff_sub_mem {A : Type*} [CommRing A] (I : Ideal A) (n : ℕ) (x y : A) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule A A)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

/-- In `ℤ_[p]`, `x ≡ y` modulo `𝔪 ^ n • ⊤` exactly when `p ^ n ∣ x - y`. -/
theorem padicInt_sModEq_iff (n : ℕ) (x y : ℤ_[p]) :
    x ≡ y [SMOD (maximalIdeal ℤ_[p] ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p])] ↔
      (p : ℤ_[p]) ^ n ∣ x - y := by
  rw [sModEq_iff_sub_mem, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

/-- `(√p) ^ (2 n) = (p ^ n)`, and `a + b √p` lies in it exactly when `p ^ n` divides `a` and `b`. -/
theorem mem_span_pow_iff (a b : ℤ_[p]) (n : ℕ) :
    ι a + ι b * sqrtP p ∈ Ideal.span {sqrtP p} ^ (2 * n) ↔
      (p : ℤ_[p]) ^ n ∣ a ∧ (p : ℤ_[p]) ^ n ∣ b := by
  rw [Ideal.span_singleton_pow, pow_mul, sqrtP_sq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨c, d, rfl⟩ := exists_eq_add_mul p t
    -- `a + b √p = p ^ n (c + d √p)`, so `a = p ^ n c` and `b = p ^ n d`
    have h := eq_zero_of_add_mul_eq_zero p (a := a - p ^ n * c) (b := b - p ^ n * d) (by
      simp only [map_sub, map_mul, map_pow, map_natCast]
      linear_combination ht)
    exact ⟨⟨c, by linear_combination h.1⟩, ⟨d, by linear_combination h.2⟩⟩
  · rintro ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
    exact ⟨ι c + ι d * sqrtP p, by simp only [map_mul, map_pow, map_natCast]; ring⟩

/-- The ring `R` is complete for `(√p)`: the `(√p)`-adic filtration is cofinal with
`(p ^ n) = (√p) ^ (2 n)`, which acts on both coordinates of `R = ℤ_[p] ⊕ ℤ_[p] √p`, so limits come
from `p`-adic limits of the coordinates. -/
instance isAdicComplete : IsAdicComplete (Ideal.span {sqrtP p}) (PadicIntSqrt p) where
  haus' x hx := by
    obtain ⟨a, b, rfl⟩ := exists_eq_add_mul p x
    have h (n : ℕ) := (mem_span_pow_iff p a b n).1 (by
      simpa using (sModEq_iff_sub_mem _ _ _ _).1 (hx (2 * n)))
    have ha : a = 0 := IsHausdorff.haus' (I := maximalIdeal ℤ_[p]) a fun n ↦
      (padicInt_sModEq_iff p n a 0).2 (by simpa using (h n).1)
    have hb : b = 0 := IsHausdorff.haus' (I := maximalIdeal ℤ_[p]) b fun n ↦
      (padicInt_sModEq_iff p n b 0).2 (by simpa using (h n).2)
    simp [ha, hb]
  prec' f hf := by
    -- the coordinates `a n, b n` of `f (2 n)` are `p`-adically Cauchy
    choose a b hab using fun n ↦ exists_eq_add_mul p (f (2 * n))
    have hc {m n : ℕ} (hmn : m ≤ n) :
        (p : ℤ_[p]) ^ m ∣ a m - a n ∧ (p : ℤ_[p]) ^ m ∣ b m - b n := by
      have h := (sModEq_iff_sub_mem _ _ _ _).1 (hf (Nat.mul_le_mul_left 2 hmn))
      rw [hab, hab] at h
      refine (mem_span_pow_iff p _ _ m).1 ?_
      convert h using 1
      simp only [map_sub]
      ring
    obtain ⟨A, hA⟩ := IsPrecomplete.prec' (I := maximalIdeal ℤ_[p]) a fun hmn ↦
      (padicInt_sModEq_iff p _ _ _).2 (hc hmn).1
    obtain ⟨B, hB⟩ := IsPrecomplete.prec' (I := maximalIdeal ℤ_[p]) b fun hmn ↦
      (padicInt_sModEq_iff p _ _ _).2 (hc hmn).2
    -- the limit is `A + B √p`: `f n ≡ f (2 n)` modulo `(√p) ^ n`, and `f (2 n) ≡ A + B √p`
    -- modulo `(√p) ^ (2 n)`
    refine ⟨ι A + ι B * sqrtP p, fun n ↦ ?_⟩
    rw [sModEq_iff_sub_mem]
    have h1 : f n - f (2 * n) ∈ Ideal.span {sqrtP p} ^ n :=
      (sModEq_iff_sub_mem _ _ _ _).1 (hf (by omega))
    have h2 : f (2 * n) - (ι A + ι B * sqrtP p) ∈ Ideal.span {sqrtP p} ^ (2 * n) := by
      rw [hab, show ι (a n) + ι (b n) * sqrtP p - (ι A + ι B * sqrtP p) =
        ι (a n - A) + ι (b n - B) * sqrtP p by simp only [map_sub]; ring]
      exact (mem_span_pow_iff p _ _ n).2
        ⟨(padicInt_sModEq_iff p _ _ _).1 (hA n), (padicInt_sModEq_iff p _ _ _).1 (hB n)⟩
    simpa using add_mem h1 (Ideal.pow_le_pow_right (by omega : n ≤ 2 * n) h2)

/-- **Example 5.10, sentence 1.** `R = ℤ_[p][√p] = ℤ_[p] ⊕ ℤ_[p] √p`, where `√p ^ 2 = p`, is a
complete local ring with maximal ideal `(√p)` and residue field `𝔽_p`. -/
theorem complete_local :
    sqrtP p ^ 2 = p ∧
      Function.Bijective (fun ab : ℤ_[p] × ℤ_[p] ↦ ι ab.1 + ι ab.2 * sqrtP p) ∧
      IsLocalRing (PadicIntSqrt p) ∧ maximalIdeal (PadicIntSqrt p) = Ideal.span {sqrtP p} ∧
      IsAdicComplete (maximalIdeal (PadicIntSqrt p)) (PadicIntSqrt p) ∧
      Nonempty (ResidueField (PadicIntSqrt p) ≃+* ZMod p) := by
  refine ⟨sqrtP_sq p, ⟨fun ab cd h ↦ ?_, fun r ↦ ?_⟩, inferInstance, maximalIdeal_eq p, ?_,
    ⟨residueFieldEquiv p⟩⟩
  · -- `a + b √p = c + d √p` gives `(a - c) + (b - d) √p = 0`
    have := eq_zero_of_add_mul_eq_zero p (a := ab.1 - cd.1) (b := ab.2 - cd.2) (by
      simp only [map_sub]
      linear_combination h)
    exact Prod.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)
  · obtain ⟨a, b, rfl⟩ := exists_eq_add_mul p r
    exact ⟨(a, b), rfl⟩
  · rw [maximalIdeal_eq]
    infer_instance

/-- **Example 5.10, sentence 2.** `X ↦ √p` defines a surjection `φ : ℤ_[p]⟦X⟧ → R`, by Theorem 3.1
with `A = ℤ_[p]`, `I = (√p)` and `x₁ = √p`. -/
theorem exists_surjection :
    ∃ φ : ℤ_[p]⟦X⟧ →+* PadicIntSqrt p, Function.Surjective φ ∧ φ.comp C = ι ∧
      φ X = sqrtP p := by
  obtain ⟨φ, hsurj, hC, hX⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete
    (σ := Unit) (I := Ideal.span {sqrtP p}) ι
    (fun q ↦ by
      -- the class of `a + b √p` modulo `√p` is that of `a`
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨a, b, rfl⟩ := exists_eq_add_mul p r
      refine ⟨a, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨-ι b, by ring⟩)⟩)
    (fun _ ↦ sqrtP p) (by rw [Set.range_const])
  exact ⟨φ, hsurj, hC, hX ()⟩

/-- Every series `∑ c_i p ^ i` converges in `ℤ_[p]`. -/
theorem summable_mul_pow (c : ℕ → ℤ_[p]) : Summable fun i ↦ c i * (p : ℤ_[p]) ^ i := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ ((p : ℝ)⁻¹) ^ i)
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)) fun i ↦ ?_
  rw [norm_mul, PadicInt.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

/-- `∑_i a_{d + 2 i} p ^ i = a_d + p ∑_i a_{d + 2 + 2 i} p ^ i`. -/
theorem tsum_eq_coeff_add (F : ℤ_[p]⟦X⟧) (d : ℕ) :
    ∑' i, coeff (d + 2 * i) F * (p : ℤ_[p]) ^ i =
      coeff d F + p * ∑' i, coeff (d + 2 + 2 * i) F * (p : ℤ_[p]) ^ i := by
  rw [(summable_mul_pow p fun i ↦ coeff (d + 2 * i) F).tsum_eq_zero_add,
    ← (summable_mul_pow p fun i ↦ coeff (d + 2 + 2 * i) F).tsum_mul_left (p : ℤ_[p])]
  congr 1
  · simp
  · congr 1
    funext i
    rw [show d + 2 * (i + 1) = d + 2 + 2 * i by ring, pow_succ]
    ring

/-- For `F = ∑ a_j X ^ j`, the series `G` whose coefficient of `X ^ d` is
`∑_{i ≥ 0} a_{d + 2 + 2 i} p ^ i`. -/
noncomputable def quotientSeries (F : ℤ_[p]⟦X⟧) : ℤ_[p]⟦X⟧ :=
  PowerSeries.mk fun d ↦ ∑' i, coeff (d + 2 + 2 * i) F * (p : ℤ_[p]) ^ i

/-- **Example 5.10, sentence 3.** Replacing `X ^ 2` by `p` in every monomial of `F = ∑ a_j X ^ j`
gives `a + b X` with `a = ∑ a_{2 i} p ^ i` and `b = ∑ a_{2 i + 1} p ^ i`, and changes `F` by
`(X ^ 2 - p) G`, where the coefficient of `X ^ d` in `G` is `∑_{i ≥ 0} a_{d + 2 + 2 i} p ^ i`. All
these sums converge in `ℤ_[p]`. -/
theorem eq_mul_add (F : ℤ_[p]⟦X⟧) :
    (∀ d, Summable fun i ↦ coeff (d + 2 * i) F * (p : ℤ_[p]) ^ i) ∧
      (∀ d, coeff d (quotientSeries p F) = ∑' i, coeff (d + 2 + 2 * i) F * (p : ℤ_[p]) ^ i) ∧
      F = (X ^ 2 - C (p : ℤ_[p])) * quotientSeries p F +
        (C (∑' i, coeff (2 * i) F * (p : ℤ_[p]) ^ i) +
          C (∑' i, coeff (2 * i + 1) F * (p : ℤ_[p]) ^ i) * X) := by
  refine ⟨fun d ↦ summable_mul_pow p _, fun d ↦ coeff_mk _ _, ?_⟩
  -- compare the coefficients of `X ^ d` for `d = 0`, `d = 1` and `d ≥ 2`, using
  -- `∑ a_{d + 2 i} p ^ i = a_d + p ∑ a_{d + 2 + 2 i} p ^ i`
  refine PowerSeries.ext fun d ↦ ?_
  match d with
  | 0 =>
    have h := tsum_eq_coeff_add p F 0
    simp only [quotientSeries, map_add, sub_mul, map_sub, coeff_X_pow_mul', coeff_C_mul, coeff_C,
      coeff_X, coeff_mk, zero_add, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte] at h ⊢
    linear_combination -h
  | 1 =>
    have h := tsum_eq_coeff_add p F 1
    simp only [quotientSeries, map_add, sub_mul, map_sub, coeff_X_pow_mul', coeff_C_mul, coeff_C,
      coeff_X, coeff_mk, add_comm (1 : ℕ) (2 * _), Nat.reduceLeDiff, Nat.reduceEqDiff,
      ↓reduceIte] at h ⊢
    linear_combination -h
  | d + 2 =>
    have h := tsum_eq_coeff_add p F (d + 2)
    simp only [quotientSeries, map_add, sub_mul, map_sub, coeff_X_pow_mul', coeff_C_mul, coeff_C,
      coeff_X, coeff_mk, Nat.le_add_left, Nat.add_sub_cancel, Nat.reduceEqDiff,
      ↓reduceIte] at h ⊢
    linear_combination -h

/-- **Example 5.10, sentence 4.** Every series is congruent modulo `X ^ 2 - p` to some `a + b X`
with `a, b ∈ ℤ_[p]`, which `φ` sends to `a + b √p`; and `a + b √p ≠ 0` unless `a = b = 0`. -/
theorem exists_sub_mem_span (φ : ℤ_[p]⟦X⟧ →+* PadicIntSqrt p) (hC : φ.comp C = ι)
    (hX : φ X = sqrtP p) :
    (∀ F : ℤ_[p]⟦X⟧, ∃ a b : ℤ_[p], F - (C a + C b * X) ∈ Ideal.span {X ^ 2 - C (p : ℤ_[p])}) ∧
      ∀ a b : ℤ_[p], φ (C a + C b * X) = ι a + ι b * sqrtP p ∧
        (ι a + ι b * sqrtP p = 0 ↔ a = 0 ∧ b = 0) := by
  have hφC (c : ℤ_[p]) : φ (C c) = ι c := RingHom.congr_fun hC c
  refine ⟨fun F ↦ ⟨∑' i, coeff (2 * i) F * (p : ℤ_[p]) ^ i,
      ∑' i, coeff (2 * i + 1) F * (p : ℤ_[p]) ^ i,
      Ideal.mem_span_singleton.2 ⟨quotientSeries p F, by linear_combination (eq_mul_add p F).2.2⟩⟩,
    fun a b ↦ ⟨by rw [map_add, map_mul, hφC, hφC, hX], eq_zero_of_add_mul_eq_zero p, ?_⟩⟩
  rintro ⟨rfl, rfl⟩
  simp

/-- **Example 5.10, sentence 5.** Hence `R ≅ ℤ_[p]⟦X⟧ ⧸ (X ^ 2 - p)`, by an isomorphism that sends
the class of `X` to `√p` and the class of each `a ∈ ℤ_[p]` to `a`. -/
theorem exists_ringEquiv :
    ∃ e : ℤ_[p]⟦X⟧ ⧸ Ideal.span {X ^ 2 - C (p : ℤ_[p])} ≃+* PadicIntSqrt p,
      e (Ideal.Quotient.mk _ X) = sqrtP p ∧ ∀ a, e (Ideal.Quotient.mk _ (C a)) = ι a := by
  obtain ⟨φ, hsurj, hC, hX⟩ := exists_surjection p
  obtain ⟨hF, hφ⟩ := exists_sub_mem_span p φ hC hX
  have hφC (c : ℤ_[p]) : φ (C c) = ι c := RingHom.congr_fun hC c
  -- `X ^ 2 - p` lies in the kernel of `φ` since `√p ^ 2 = p`
  have hspan : Ideal.span {X ^ 2 - C (p : ℤ_[p])} ≤ RingHom.ker φ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_pow, hX, hφC, sqrtP_sq,
      map_natCast, sub_self]
  -- if `φ F = 0` and `F ≡ a + b X`, then `a + b √p = φ F = 0`, so `a = b = 0`
  have hker : RingHom.ker φ = Ideal.span {X ^ 2 - C (p : ℤ_[p])} := by
    refine le_antisymm (fun F hF0 ↦ ?_) hspan
    obtain ⟨a, b, hab⟩ := hF F
    have h1 := hspan hab
    rw [RingHom.mem_ker, map_sub, RingHom.mem_ker.1 hF0, zero_sub, neg_eq_zero, (hφ a b).1] at h1
    obtain ⟨rfl, rfl⟩ := (hφ a b).2.1 h1
    simpa using hab
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj), ?_,
    fun a ↦ ?_⟩
  · rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk, hX]
  · rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk, hφC]

end CohenExamples.RamifiedExtension
