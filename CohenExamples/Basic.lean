/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Coefficient fields

In the introduction of *The Cohen Structure Theorem*, a coefficient field of a local ring `R` is a
subring that the residue map sends isomorphically onto the residue field `K`. Equivalently, it
is the image of a section of the residue map, a ring homomorphism `K →+* R` whose composite with
the residue map is the identity. TauCeti states its theorems for sections
(`TauCeti.residueFieldSection`); the examples use both forms.
-/

@[expose] public section

namespace CohenExamples

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- A **coefficient field** of a local ring `R` is a subring that the residue map sends
bijectively onto the residue field. -/
def IsCoefficientField (k : Subring R) : Prop :=
  Function.Bijective fun a : k ↦ residue R a

/-- The image of a section of the residue map is a coefficient field. -/
theorem isCoefficientField_range {s : ResidueField R →+* R} (hs : ∀ a, residue R (s a) = a) :
    IsCoefficientField s.range := by
  refine ⟨?_, fun a ↦ ⟨⟨s a, a, rfl⟩, hs a⟩⟩
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
  simp only [hs] at h
  rw [h]

/-- Every coefficient field is the image of a section of the residue map. -/
theorem exists_section_of_isCoefficientField {k : Subring R} (hk : IsCoefficientField k) :
    ∃ s : ResidueField R →+* R, (∀ a, residue R (s a) = a) ∧ s.range = k := by
  let e : k ≃+* ResidueField R := RingEquiv.ofBijective ((residue R).comp k.subtype) hk
  refine ⟨k.subtype.comp e.symm.toRingHom, fun a ↦ e.apply_symm_apply a, ?_⟩
  ext x
  refine ⟨?_, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  rintro ⟨a, rfl⟩
  exact (e.symm a).2

end CohenExamples
