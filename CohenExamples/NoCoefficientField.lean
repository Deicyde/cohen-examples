/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import CohenExamples.Basic

/-!
# Example 1.12: completeness is needed

Example 1.12 of *The Cohen Structure Theorem*. Let `R` be the localization of `ℝ[x]` at the
maximal ideal `(x² + 1)`. It is a local ring containing `ℝ`, and its residue field is
`ℝ[x]/(x² + 1) ≅ ℂ`. A ring homomorphism `s : ℂ → R` would give an element `s(i)` of
`R ⊆ ℝ(x)` with square `-1`. There is none, since the square of a rational function is
nonnegative at every real number where it is defined. So `R` has no coefficient field.

The declarations follow the sentences of the example:

* `CohenExamples.isMaximal_idealXSqAddOne`: `(x² + 1)` is a maximal ideal of `ℝ[x]`, and
  `CohenExamples.LocalizationXSqAddOne` is the ring `R`.
* `CohenExamples.LocalizationXSqAddOne.isLocalRing_and_injective`: `R` is a local ring
  containing `ℝ`.
* `CohenExamples.LocalizationXSqAddOne.residueFieldEquiv`: its residue field is
  `ℝ[x]/(x² + 1) ≅ ℂ`.
* `CohenExamples.LocalizationXSqAddOne.sq_toRatFunc`: a ring homomorphism `s : ℂ → R` gives the
  element `s(i)` of `R ⊆ ℝ(x)`, whose square is `-1`.
* `CohenExamples.RatFunc.sq_ne_neg_one`: no rational function has square `-1`.
* `CohenExamples.LocalizationXSqAddOne.not_exists_isCoefficientField`: `R` has no coefficient
  field.

The ring `R` and the element `x` of `R` are used again in Examples 1.13 and 3.4.
-/

@[expose] public section

namespace CohenExamples

open Polynomial IsLocalRing

/-- The ideal `(x² + 1)` of `ℝ[x]`. -/
noncomputable def idealXSqAddOne : Ideal ℝ[X] :=
  Ideal.span {X ^ 2 + 1}

/-- The ideal `(x² + 1)` is a maximal ideal of `ℝ[x]`, since `x² + 1` has no real root. -/
theorem isMaximal_idealXSqAddOne : idealXSqAddOne.IsMaximal := by
  refine PrincipalIdealRing.isMaximal_of_irreducible
    (irreducible_of_degree_le_three_of_not_isRoot ?_ fun a h ↦ ?_)
  · have : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
    simp [this]
  · have : a ^ 2 + 1 = 0 := by simpa using h
    nlinarith [sq_nonneg a]

/-- The maximality of `(x² + 1)`, as an instance. -/
instance : idealXSqAddOne.IsMaximal :=
  isMaximal_idealXSqAddOne

/-- The ring `R` of Example 1.12: the localization of `ℝ[x]` at the maximal ideal `(x² + 1)`. -/
abbrev LocalizationXSqAddOne : Type :=
  Localization.AtPrime idealXSqAddOne

namespace LocalizationXSqAddOne

/-- The class of `x` in `R`. -/
noncomputable def x : LocalizationXSqAddOne :=
  algebraMap ℝ[X] LocalizationXSqAddOne X

/-- `R` is a local ring containing the field `ℝ`. -/
theorem isLocalRing_and_injective :
    IsLocalRing LocalizationXSqAddOne ∧ Function.Injective (algebraMap ℝ LocalizationXSqAddOne) :=
  ⟨inferInstance, (algebraMap ℝ LocalizationXSqAddOne).injective⟩

end LocalizationXSqAddOne

/-- Evaluation at `i` induces `ℝ[x]/(x² + 1) → ℂ`. -/
noncomputable def quotientXSqAddOneToComplex : (ℝ[X] ⧸ idealXSqAddOne) →ₐ[ℝ] ℂ :=
  Ideal.Quotient.liftₐ idealXSqAddOne (aeval Complex.I) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp

/-- The map `ℝ[x]/(x² + 1) → ℂ` sends the class of a polynomial `q` to `q(i)`. -/
@[simp]
theorem quotientXSqAddOneToComplex_mk (q : ℝ[X]) :
    quotientXSqAddOneToComplex (Ideal.Quotient.mk _ q) = aeval Complex.I q :=
  rfl

/-- `ℝ[x]/(x² + 1) ≅ ℂ`, with the class of `x` going to `i`. -/
noncomputable def quotientXSqAddOneEquiv : (ℝ[X] ⧸ idealXSqAddOne) ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofAlgHom quotientXSqAddOneToComplex
    (Complex.lift ⟨Ideal.Quotient.mk _ X, by
      rw [← map_mul, ← sub_eq_zero, sub_neg_eq_add, ← map_one (Ideal.Quotient.mk _), ← map_add,
        Ideal.Quotient.eq_zero_iff_mem, ← sq]
      exact Ideal.subset_span rfl⟩)
    (Complex.algHom_ext (by simp))
    (Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext (by simp)))

/-- The isomorphism `ℝ[x]/(x² + 1) ≅ ℂ` sends the class of a polynomial `q` to `q(i)`. -/
@[simp]
theorem quotientXSqAddOneEquiv_mk (q : ℝ[X]) :
    quotientXSqAddOneEquiv (Ideal.Quotient.mk _ q) = aeval Complex.I q :=
  rfl

namespace LocalizationXSqAddOne

/-- The residue field of `R` is `ℝ[x]/(x² + 1) ≅ ℂ`. -/
noncomputable def residueFieldEquiv : ResidueField LocalizationXSqAddOne ≃+* ℂ :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal idealXSqAddOne
    LocalizationXSqAddOne).toRingEquiv.symm.trans quotientXSqAddOneEquiv.toRingEquiv

/-- The isomorphism `K ≅ ℂ` sends the residue of the class of a polynomial `q` to `q(i)`. -/
@[simp]
theorem residueFieldEquiv_residue_algebraMap (q : ℝ[X]) :
    residueFieldEquiv (residue _ (algebraMap ℝ[X] LocalizationXSqAddOne q)) =
      aeval Complex.I q := by
  let e := IsLocalization.AtPrime.equivQuotMaximalIdeal idealXSqAddOne LocalizationXSqAddOne
  have h : residue _ (algebraMap ℝ[X] LocalizationXSqAddOne q) = e (Ideal.Quotient.mk _ q) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk _ _ q).symm
  change quotientXSqAddOneEquiv (e.symm _) = _
  rw [h, AlgEquiv.symm_apply_apply, quotientXSqAddOneEquiv_mk]

/-- The inclusion `R ⊆ ℝ(x)` of `R` in the field of rational functions. -/
noncomputable def toRatFunc : LocalizationXSqAddOne →+* RatFunc ℝ :=
  IsLocalization.lift (M := idealXSqAddOne.primeCompl) (g := algebraMap ℝ[X] (RatFunc ℝ))
    fun y ↦ IsUnit.mk0 _ <| (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr
      fun h ↦ y.2 (h ▸ Ideal.zero_mem _)

/-- The map `R → ℝ(x)` is injective. -/
theorem toRatFunc_injective : Function.Injective toRatFunc := by
  refine (IsLocalization.lift_injective_iff _).mpr fun a b ↦ ?_
  rw [(IsLocalization.injective LocalizationXSqAddOne
      idealXSqAddOne.primeCompl_le_nonZeroDivisors).eq_iff,
    (IsFractionRing.injective ℝ[X] (RatFunc ℝ)).eq_iff]

/-- A ring homomorphism `s : ℂ → R` gives the element `s(i)` of `R ⊆ ℝ(x)`, whose square is
`-1`. -/
theorem sq_toRatFunc (s : ℂ →+* LocalizationXSqAddOne) :
    toRatFunc (s Complex.I) ^ 2 = -1 := by
  rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]

end LocalizationXSqAddOne

/-- No rational function over `ℝ` has square `-1`: at a real number `a` where the denominator
of `z` does not vanish, `z(a)²` would be `-1`, but the square of a real number is nonnegative. -/
theorem RatFunc.sq_ne_neg_one (z : RatFunc ℝ) : z ^ 2 ≠ -1 := by
  intro hz
  -- Write `z = P / Q` with polynomials `P` and `Q ≠ 0`; then `P² + Q² = 0`.
  have hQ : algebraMap ℝ[X] (RatFunc ℝ) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr z.denom_ne_zero
  have hPQ : z.num ^ 2 + z.denom ^ 2 = 0 := by
    apply IsFractionRing.injective ℝ[X] (RatFunc ℝ)
    rw [← z.num_div_denom, div_pow, div_eq_iff (pow_ne_zero 2 hQ)] at hz
    simp [hz]
  -- Evaluate at a real number `a` where `Q(a) ≠ 0`.
  obtain ⟨a, ha⟩ : ∃ a : ℝ, z.denom.eval a ≠ 0 := by
    by_contra! h
    exact z.denom_ne_zero (Polynomial.funext (by simpa using h))
  have := congrArg (eval a) hPQ
  simp only [eval_add, eval_pow, eval_zero] at this
  nlinarith [sq_nonneg (z.num.eval a), sq_pos_of_ne_zero ha]

namespace LocalizationXSqAddOne

/-- There is no ring homomorphism `ℂ → R`. -/
theorem isEmpty_ringHom_complex : IsEmpty (ℂ →+* LocalizationXSqAddOne) :=
  ⟨fun s ↦ RatFunc.sq_ne_neg_one _ (sq_toRatFunc s)⟩

/-- `R` has no coefficient field. -/
theorem not_exists_isCoefficientField :
    ¬ ∃ k : Subring LocalizationXSqAddOne, IsCoefficientField k := by
  rintro ⟨k, hk⟩
  obtain ⟨s, -, -⟩ := exists_section_of_isCoefficientField hk
  exact isEmpty_ringHom_complex.false (s.comp residueFieldEquiv.symm.toRingHom)

end LocalizationXSqAddOne

end CohenExamples
