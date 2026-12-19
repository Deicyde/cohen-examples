/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.LocalRing.CoefficientField
public import CohenExamples.Basic

/-!
# A subfield that lies in no coefficient field

Example 1.14 of *The Cohen Structure Theorem*. By Theorems 1.2 and 1.8, every perfect subfield of a
complete local ring lies in a coefficient field (`exists_isCoefficientField_le`). An imperfect one
need not. Let `K = 𝔽_p(τ)`, let `R = K⟦u⟧`, and let `t = τ ^ p - u` (`t`).

* `isUnit_aeval_t`: if `g ∈ 𝔽_p[T]` is nonzero, then `g(t)` has constant term `g(τ ^ p) ≠ 0`, so it
  is a unit, and `fieldEmbedding` maps the field `k = 𝔽_p(T)` into `R` by `T ↦ t`.
* `exists_add_mem`: a coefficient field contains an element `τ + w` with `w ∈ (u)`.
* `t_notMem`: `(τ + w) ^ p = τ ^ p + w ^ p` and `t` have the same residue `τ ^ p`, so if both lie in
  a coefficient field they are equal, and `u = -w ^ p ∈ (u ^ p)`, which is false.
* `not_exists_isCoefficientField_le`: so no coefficient field contains `k`.
* `not_formallySmooth`, `not_formallySmooth_ratFunc`: by Theorem 1.2, the residue field `K` is not
  formally smooth over `k`, which acts on `K` through its image `𝔽_p(τ ^ p)`.
* `not_perfectField`: Theorem 1.8 needs `k` to be perfect, and `k = 𝔽_p(t)` is not.

Lean writes `X` for the variable `u` of `R`, `RatFunc.X` for `τ` and for the variable `T` of
`k = 𝔽_p(T)`, and `ResidueField R` for `K`.
-/

@[expose] public section

namespace CohenExamples.ImperfectSubfield

open IsLocalRing PowerSeries

/-- A power series ring over a field is complete for its maximal ideal `(X)`. -/
instance isAdicComplete_maximalIdeal (K : Type*) [Field K] :
    IsAdicComplete (maximalIdeal K⟦X⟧) K⟦X⟧ :=
  maximalIdeal_eq_span_X (k := K) ▸ inferInstance

section Perfect

variable (k R : Type*) [Field k] [PerfectField k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [IsAdicComplete (maximalIdeal R) R]

/-- **Theorems 1.2 and 1.8: a perfect subfield lies in a coefficient field.** The residue field of
`R` is formally smooth over the perfect field `k`, so `R` has a `k`-algebra section of the residue
map, whose image is a coefficient field containing `k`. -/
theorem exists_isCoefficientField_le :
    ∃ F : Subring R, IsCoefficientField F ∧ (algebraMap k R).range ≤ F := by
  -- Theorem 1.8: the residue field is formally smooth over the perfect field `k`
  have : Algebra.FormallySmooth k (ResidueField R) := TauCeti.formallySmooth_of_perfectField
  -- Theorem 1.2: so the residue map has a `k`-algebra section
  let s := TauCeti.residueFieldSection k R
  refine ⟨s.toRingHom.range, isCoefficientField_range (TauCeti.residue_residueFieldSection k R),
    ?_⟩
  rintro _ ⟨c, rfl⟩
  exact ⟨algebraMap k _ c, s.commutes c⟩

end Perfect

variable (p : ℕ) [Fact p.Prime]

/-- The element `t = τ ^ p - u` of `R = K⟦u⟧`, where `K = 𝔽_p(τ)`. -/
noncomputable def t : (RatFunc (ZMod p))⟦X⟧ :=
  C (RatFunc.X ^ p) - X

/-- The residue of `t`, its constant term, is `τ ^ p`. -/
theorem constantCoeff_t : constantCoeff (t p) = RatFunc.X ^ p := by
  simp [t]

/-- **If `g ∈ 𝔽_p[T]` is nonzero, then `g(t)` is a unit.** Its constant term is `g(τ ^ p)`, the
image of the nonzero polynomial `g(T ^ p)`. -/
theorem isUnit_aeval_t {g : Polynomial (ZMod p)} (hg : g ≠ 0) :
    IsUnit (Polynomial.aeval (t p) g) := by
  have h0 : constantCoeff (Polynomial.aeval (t p) g) = Polynomial.aeval (RatFunc.X ^ p) g := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, constantCoeff_t,
      RingHom.ext_zmod (constantCoeff.comp _) (algebraMap _ _)]
  have h1 : Polynomial.aeval (RatFunc.X ^ p : RatFunc (ZMod p)) g ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← map_pow, Polynomial.aeval_algebraMap_apply]
    refine (map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod p))).mpr ?_
    rwa [Polynomial.aeval_def, Polynomial.algebraMap_eq, ← Polynomial.coe_expand,
      Ne, Polynomial.expand_eq_zero (Fact.out : p.Prime).pos]
  rw [isUnit_iff_constantCoeff, h0]
  exact h1.isUnit

/-- **`R` contains the field `k = 𝔽_p(t)`.** As `g(t)` is a unit for every nonzero `g ∈ 𝔽_p[T]`, the
substitution `T ↦ t` extends from `𝔽_p[T]` to its fraction field `𝔽_p(T)`. -/
noncomputable def fieldEmbedding : RatFunc (ZMod p) →+* (RatFunc (ZMod p))⟦X⟧ :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial (ZMod p)))
    (g := (Polynomial.aeval (t p)).toRingHom) fun g ↦
      isUnit_aeval_t p (nonZeroDivisors.ne_zero g.2)

/-- The embedding of `k` sends its variable `T` to `t`. -/
theorem fieldEmbedding_X : fieldEmbedding p RatFunc.X = t p := by
  rw [fieldEmbedding, ← RatFunc.algebraMap_X, IsLocalization.lift_eq]
  simp

/-- A ring homomorphism from a field is injective, so `k` is a subfield of `R`. -/
theorem fieldEmbedding_injective : Function.Injective (fieldEmbedding p) :=
  (fieldEmbedding p).injective

/-- **A coefficient field contains an element `τ + w` with `w ∈ (u)`.** It contains an element `y`
with residue `τ`, and `w = y - τ` has residue zero. -/
theorem exists_add_mem {F : Subring (RatFunc (ZMod p))⟦X⟧} (hF : IsCoefficientField F) :
    ∃ w ∈ Ideal.span {(X : (RatFunc (ZMod p))⟦X⟧)}, C RatFunc.X + w ∈ F := by
  obtain ⟨y, hy : residue _ (y : (RatFunc (ZMod p))⟦X⟧) = _⟩ := hF.2 (residue _ (C RatFunc.X))
  refine ⟨(y : (RatFunc (ZMod p))⟦X⟧) - C RatFunc.X, ?_, by simp⟩
  rw [← maximalIdeal_eq_span_X, ← residue_eq_zero_iff, map_sub, hy, sub_self]

/-- **No coefficient field contains `t`.** If one did, it would contain `τ + w` with `w ∈ (u)`. Then
`(τ + w) ^ p = τ ^ p + w ^ p` and `t` both lie in it and have residue `τ ^ p`, so they are equal,
and `u = -w ^ p ∈ (u ^ p)`, which is false. -/
theorem t_notMem {F : Subring (RatFunc (ZMod p))⟦X⟧} (hF : IsCoefficientField F) : t p ∉ F := by
  intro ht
  obtain ⟨w, hw, hτw⟩ := exists_add_mem p hF
  have : CharP (RatFunc (ZMod p))⟦X⟧ p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) _).injective p
  -- `(τ + w) ^ p = τ ^ p + w ^ p` and `t` have the same residue, so they are equal
  have hpow : (C RatFunc.X + w) ^ p = C (RatFunc.X ^ p) + w ^ p := by
    rw [add_pow_char, map_pow]
  have heq : C (RatFunc.X ^ p) + w ^ p = t p := by
    have hres : residue _ ((C RatFunc.X + w) ^ p) = residue _ (t p) := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, maximalIdeal_eq_span_X, hpow, t,
        add_sub_sub_cancel]
      exact Ideal.add_mem _ (Ideal.pow_mem_of_mem _ hw _ (Fact.out : p.Prime).pos)
        (Ideal.subset_span rfl)
    rw [← hpow]
    exact congrArg Subtype.val
      (hF.1 (a₁ := ⟨_, F.pow_mem hτw p⟩) (a₂ := ⟨t p, ht⟩) hres)
  -- hence `u = -w ^ p`, and `w ∈ (u)` gives `u ∈ (u ^ p)`, which is false
  have hu : (X : (RatFunc (ZMod p))⟦X⟧) = -w ^ p := by
    rw [t] at heq
    linear_combination heq
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  have hdvd : (X : (RatFunc (ZMod p))⟦X⟧) ^ p ∣ X := ⟨-v ^ p, by linear_combination hu⟩
  rw [X_pow_dvd_iff] at hdvd
  simpa using hdvd 1 (Fact.out : p.Prime).one_lt

/-- **No coefficient field contains `k`.** It would contain `t`, the image of `T`. -/
theorem not_exists_isCoefficientField_le :
    ¬ ∃ F : Subring (RatFunc (ZMod p))⟦X⟧, IsCoefficientField F ∧ (fieldEmbedding p).range ≤ F := by
  rintro ⟨F, hF, hk⟩
  exact t_notMem p hF (hk ⟨RatFunc.X, fieldEmbedding_X p⟩)

/-- **Theorem 1.2: `K` is not formally smooth over `k`.** Here `k` is any ring mapping to `R` with
`t` in its image, such as `𝔽_p(t)` (`not_formallySmooth_ratFunc`), and the residue field `K` of `R`
is a `k`-algebra through the residue map, which sends `t` to `τ ^ p` (`constantCoeff_t`). If `K`
were formally smooth over `k`, Theorem 1.2 would give a coefficient field containing the image of
`k`, and so `t`. -/
theorem not_formallySmooth (k : Type*) [CommRing k] [Algebra k (RatFunc (ZMod p))⟦X⟧]
    (ht : t p ∈ Set.range (algebraMap k (RatFunc (ZMod p))⟦X⟧)) :
    ¬ Algebra.FormallySmooth k (ResidueField (RatFunc (ZMod p))⟦X⟧) := by
  intro _
  obtain ⟨c, hc⟩ := ht
  refine t_notMem p (isCoefficientField_range (TauCeti.residue_residueFieldSection k _)) ?_
  exact ⟨algebraMap k _ c, by simp [hc]⟩

/-- In particular, `K` is not formally smooth over `k = 𝔽_p(T)` acting on `R` by `T ↦ t`, so on `K`
by `T ↦ τ ^ p`: over the image `𝔽_p(τ ^ p)` of `k`. -/
theorem not_formallySmooth_ratFunc :
    letI := (fieldEmbedding p).toAlgebra
    ¬ Algebra.FormallySmooth (RatFunc (ZMod p)) (ResidueField (RatFunc (ZMod p))⟦X⟧) :=
  letI := (fieldEmbedding p).toAlgebra
  not_formallySmooth p _ ⟨RatFunc.X, fieldEmbedding_X p⟩

/-- **`k = 𝔽_p(t)` is not perfect**, so Theorem 1.8 does not apply to it: `t` is not a `p`-th power,
since the degree of a `p`-th power is divisible by `p`. -/
theorem not_perfectField : ¬ PerfectField (RatFunc (ZMod p)) := by
  intro _
  obtain ⟨f, hf⟩ := surjective_frobenius (RatFunc (ZMod p)) p RatFunc.X
  rw [frobenius_def] at hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : p.Prime).ne_zero] at hf
    exact RatFunc.X_ne_zero hf.symm
  have hdeg : ∀ n : ℕ, (f ^ n).intDegree = n * f.intDegree := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hf0) hf0, ih]
      push_cast
      ring
  have h1 := hdeg p
  rw [hf, RatFunc.intDegree_X] at h1
  have hdvd : (p : ℤ) ∣ 1 := ⟨_, h1⟩
  exact (Fact.out : p.Prime).not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

end CohenExamples.ImperfectSubfield
