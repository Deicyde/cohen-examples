/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import CohenExamples.Basic
public import CohenExamples.DualNumbers
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.LocalRing.CoefficientField
public import TauCeti.RingTheory.Smooth.Field

/-!
# Example 1.11: two coefficient fields

Example 1.11 of *The Cohen Structure Theorem*: for `K = F_p(t)`, the complete local ring
`R = K⟦x⟧` has two coefficient fields, the constants and the image of the section `s : K → R`
with `t ↦ t + x`, so `K` is not formally unramified over `F_p`. Here `K` is `RatFunc (ZMod p)`,
`t` is `RatFunc.X`, `x` is `PowerSeries.X`, and `s` is `shiftSection`. The declarations follow
the sentences of the example.

* `K`, `R`, `isLocalRing_R`, `maximalIdeal_eq`, `isAdicComplete`, `residueFieldEquiv` and
  `residueFieldEquiv_residue`: "`R = K⟦x⟧`, a complete local ring with maximal ideal `(x)` and
  residue field `K`".
* `isCoefficientField_range_of_constantCoeff` and `isCoefficientField_range_C`: "The constants
  form a coefficient field".
* `polyMap`, `constantCoeff_polyMap` and `isUnit_polyMap`: "if `g ∈ F_p[t]` is nonzero, then the
  series `g(t + x)` has constant term `g(t) ≠ 0`, so it is a unit of `R`".
* `shiftSection`, `shiftSection_X` and `constantCoeff_shiftSection`: "`t ↦ t + x` extends to a
  ring homomorphism `s : K → R`, a section of the residue map".
* `isCoefficientField_range_shiftSection`, `eq_of_constantCoeff_eq_X` and `C_X_notMem`: "Its
  image `F_p(t + x)` is a coefficient field that does not contain `t`, because its only element
  with residue `t` is `t + x`".
* `not_formallyUnramified`: "By 2.2 with `k = F_p`, the field `K` is therefore not formally
  unramified over `F_p`", through `TauCeti.eq_residueFieldSection` and Theorem 1.8
  (`TauCeti.formallySmooth_of_perfectField`).
* `mod2`, `ker_mod2`, `mod2_X`, `mod2_comp_C` and `mod2_comp_shiftSection`: "modulo `x^2`, the
  two sections are the lifts of 1.8 with `c = 0` and `c = 1`, for `ε = x`", where the lifts of
  Example 1.9 are `CohenExamples.DualNumbers.lift`.
-/

@[expose] public section

namespace CohenExamples.TwoCoefficientFields

open IsLocalRing PowerSeries
open scoped Polynomial DualNumber
open TrivSqZeroExt (inl inr)

/-- The field `K = F_p(t)`. -/
abbrev K (p : ℕ) : Type := RatFunc (ZMod p)

/-- The ring `R = K⟦x⟧` of formal power series over `K`. -/
abbrev R (p : ℕ) : Type := PowerSeries (K p)

variable {p : ℕ} [Fact p.Prime]

/-- `R` is a local ring. -/
theorem isLocalRing_R : IsLocalRing (R p) :=
  inferInstance

/-- The maximal ideal of `R` is `(x)`. -/
theorem maximalIdeal_eq : maximalIdeal (R p) = Ideal.span {X} :=
  maximalIdeal_eq_span_X

/-- `R` is complete for its maximal ideal `(x)`. -/
instance isAdicComplete : IsAdicComplete (maximalIdeal (R p)) (R p) := by
  rw [maximalIdeal_eq]
  infer_instance

variable (p) in
/-- The residue field of `R` is `K`, the residue map being `f ↦ f(0)`. -/
noncomputable def residueFieldEquiv : ResidueField (R p) ≃+* K p :=
  (Ideal.quotEquivOfEq ker_coeff_eq_max_ideal.symm).trans
    (RingHom.quotientKerEquivOfSurjective fun a ↦ ⟨C a, constantCoeff_C a⟩)

/-- Under `residueFieldEquiv`, the residue map is `f ↦ f(0)`. -/
theorem residueFieldEquiv_residue (f : R p) :
    residueFieldEquiv p (residue (R p) f) = constantCoeff f :=
  rfl

/-- The image of a section `K → R` of `f ↦ f(0)` is a coefficient field. -/
theorem isCoefficientField_range_of_constantCoeff {s : K p →+* R p}
    (hs : ∀ a, constantCoeff (s a) = a) : IsCoefficientField s.range := by
  have h := isCoefficientField_range (s := s.comp (residueFieldEquiv p).toRingHom)
    fun a ↦ (residueFieldEquiv p).injective (by simp [residueFieldEquiv_residue, hs])
  have hrange : (s.comp (residueFieldEquiv p).toRingHom).range = s.range := by
    ext y
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨(residueFieldEquiv p).symm b, by simp⟩
  rwa [hrange] at h

/-- The constants form a coefficient field. -/
theorem isCoefficientField_range_C : IsCoefficientField (C : K p →+* R p).range :=
  isCoefficientField_range_of_constantCoeff constantCoeff_C

/-- The series `g(t + x)`, for `g ∈ F_p[t]`. -/
noncomputable def polyMap : (ZMod p)[X] →+* R p :=
  (Polynomial.aeval (C RatFunc.X + X : R p)).toRingHom

/-- The series `g(t + x)` has constant term `g(t)`. -/
theorem constantCoeff_polyMap (g : (ZMod p)[X]) :
    constantCoeff (polyMap g) = algebraMap (ZMod p)[X] (K p) g := by
  rw [polyMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def,
    Polynomial.hom_eval₂, RingHom.ext_zmod (constantCoeff.comp (algebraMap (ZMod p) (R p)))
      (algebraMap (ZMod p) (K p)), map_add, constantCoeff_C, constantCoeff_X, add_zero,
    ← Polynomial.aeval_def, RatFunc.aeval_X_left_eq_algebraMap]

/-- If `g ≠ 0`, then `g(t + x)` is a unit of `R`, since its constant term `g(t)` is not zero. -/
theorem isUnit_polyMap {g : (ZMod p)[X]} (hg : g ≠ 0) : IsUnit (polyMap g) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_polyMap, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).mpr hg

/-- The ring homomorphism `s : K → R` with `t ↦ t + x`, namely `g/h ↦ g(t + x)/h(t + x)`. -/
noncomputable def shiftSection : K p →+* R p :=
  IsLocalization.lift (M := nonZeroDivisors (ZMod p)[X])
    fun g ↦ isUnit_polyMap (nonZeroDivisors.ne_zero g.2)

/-- `s(t) = t + x`. -/
theorem shiftSection_X : shiftSection (RatFunc.X : K p) = C RatFunc.X + X := by
  rw [← RatFunc.algebraMap_X, shiftSection, IsLocalization.lift_eq, polyMap]
  simp

/-- `s` is a section of the residue map: `s(a)` has constant term `a`. -/
theorem constantCoeff_shiftSection (a : K p) : constantCoeff (shiftSection a) = a := by
  have : constantCoeff.comp shiftSection = RingHom.id (K p) :=
    DualNumbers.ringHom_ext (by simp [shiftSection_X])
  exact DFunLike.congr_fun this a

/-- The image of `s` is a coefficient field. -/
theorem isCoefficientField_range_shiftSection :
    IsCoefficientField (shiftSection (p := p)).range :=
  isCoefficientField_range_of_constantCoeff constantCoeff_shiftSection

/-- The only element of the image of `s` with residue `t` is `t + x`. -/
theorem eq_of_constantCoeff_eq_X {y : R p} (hy : y ∈ (shiftSection (p := p)).range)
    (ht : constantCoeff y = RatFunc.X) : y = C RatFunc.X + X := by
  obtain ⟨a, rfl⟩ := hy
  rw [constantCoeff_shiftSection] at ht
  rw [ht, shiftSection_X]

/-- The image of `s` does not contain `t`: its only element with residue `t` is `t + x`. -/
theorem C_X_notMem : C (RatFunc.X : K p) ∉ (shiftSection (p := p)).range := fun h ↦ by
  have h' := eq_of_constantCoeff_eq_X h (constantCoeff_C _)
  exact X_ne_zero (R := K p) (by linear_combination (-1 : R p) * h')

/-- **Example 1.11.** By Theorem 1.2 with `k = F_p`, the field `K = F_p(t)` is not formally
unramified over `F_p`. -/
theorem not_formallyUnramified : ¬ Algebra.FormallyUnramified (ZMod p) (K p) := by
  intro _
  -- the residue field `K` of `R` is formally smooth over the perfect field `F_p` by Theorem 1.8,
  -- and formally unramified by assumption
  have : Algebra.FormallySmooth (ZMod p) (ResidueField (R p)) :=
    TauCeti.formallySmooth_of_perfectField
  have : Algebra.FormallyUnramified (ZMod p) (ResidueField (R p)) :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := (residueFieldEquiv p).symm) fun a ↦ DFunLike.congr_fun
      (RingHom.ext_zmod ((residueFieldEquiv p).symm.toRingHom.comp (algebraMap _ _))
        (algebraMap _ _)) a)
  -- sections `K → R` of `f ↦ f(0)` give `F_p`-algebra sections of the residue map
  let toAlgHom (s : K p →+* R p) : ResidueField (R p) →ₐ[ZMod p] R p :=
    { s.comp (residueFieldEquiv p).toRingHom with
      commutes' := fun a ↦ DFunLike.congr_fun
        (RingHom.ext_zmod ((s.comp (residueFieldEquiv p).toRingHom).comp (algebraMap _ _))
          (algebraMap _ _)) a }
  have hsec {s : K p →+* R p} (hs : ∀ a, constantCoeff (s a) = a) (a : ResidueField (R p)) :
      residue (R p) (toAlgHom s a) = a :=
    (residueFieldEquiv p).injective (by rw [residueFieldEquiv_residue]; exact hs _)
  -- by Theorem 1.2, the constant section and `s` are equal
  have h := (TauCeti.eq_residueFieldSection (ZMod p) (R p) (hsec constantCoeff_C)).trans
    (TauCeti.eq_residueFieldSection (ZMod p) (R p) (hsec constantCoeff_shiftSection)).symm
  -- so `t` lies in the image of `s`, a contradiction
  refine C_X_notMem (p := p) ⟨RatFunc.X, ?_⟩
  simpa [toAlgHom] using (AlgHom.congr_fun h ((residueFieldEquiv p).symm RatFunc.X)).symm

/-- Reduction modulo `x^2`, from `R` to `K[ε]`: `f ↦ f(0) + f'(0)ε`. -/
noncomputable def mod2 : R p →+* DualNumber (K p) where
  toFun f := inl (coeff 0 f) + inr (coeff 1 f)
  map_one' := by ext <;> simp [coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

/-- The formula for `mod2`. -/
theorem mod2_apply (f : R p) : mod2 f = inl (coeff 0 f) + inr (coeff 1 f) :=
  rfl

/-- `mod2` is reduction modulo `x^2`: its kernel is `(x^2)`. -/
theorem ker_mod2 : RingHom.ker (mod2 (p := p)) = Ideal.span {X ^ 2} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · intro h m hm
    interval_cases m
    · simpa [mod2_apply] using congr(($h).fst)
    · simpa [mod2_apply] using congr(($h).snd)
  · intro h
    ext
    · simpa [mod2_apply] using h 0 (by norm_num)
    · simpa [mod2_apply] using h 1 (by norm_num)

/-- `mod2` sends `x` to `ε`. -/
theorem mod2_X : mod2 (X : R p) = ε := by
  ext <;> simp [mod2_apply]

/-- Modulo `x^2`, the constant section is the lift `h ↦ h` of 1.8 with `c = 0`. -/
theorem mod2_comp_C : (mod2 (p := p)).comp C = DualNumbers.lift 0 :=
  DualNumbers.eq_lift (by simp [mod2_apply, coeff_C])

/-- Modulo `x^2`, the section `s` is the lift `h ↦ h + h'ε` of 1.8 with `c = 1`. -/
theorem mod2_comp_shiftSection : (mod2 (p := p)).comp shiftSection = DualNumbers.lift 1 :=
  DualNumbers.eq_lift (by simp [mod2_apply, shiftSection_X, coeff_X])

end CohenExamples.TwoCoefficientFields
