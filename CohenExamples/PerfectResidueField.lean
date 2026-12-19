/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import CohenExamples.WittUniversal
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.MvPowerSeries.Evaluation

/-!
# The structure theorem for a perfect residue field (Theorem 4.10)

This file proves Theorem 4.10 of *The Cohen Structure Theorem*. Let `R` be a complete local ring
whose residue field `K` is perfect of characteristic `p`, and let `x : σ → R` be a finite family
that generates the maximal ideal. Then

* `existsUnique_section`: there is a unique ring homomorphism `s : 𝕎 K →+* R` that induces the
  identity of `K`; it comes from the universal property of Witt vectors (Theorem 4.7), as
  `p` lies in the maximal ideal (`p_mem_maximalIdeal`);
* `exists_surjective`: some surjective ring homomorphism `φ` from power series over `𝕎 K`
  restricts to `s` and sends each `X i` to `x i`; it comes from TauCeti's evaluation of power
  series (Theorem 2.1), as the reduction `𝕎 K →+* K` is surjective.
-/

@[expose] public section

namespace CohenExamples.PerfectResidueField

open IsLocalRing WittVector

variable {p : ℕ} {R : Type*} [CommRing R] [IsLocalRing R]

variable (p R) in
/-- `p` lies in the maximal ideal, as the residue field has characteristic `p`. -/
theorem p_mem_maximalIdeal [CharP (ResidueField R) p] : (p : R) ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

variable [Fact p.Prime] [IsAdicComplete (maximalIdeal R) R]

/-- **Theorem 4.10**, first part: there is a unique ring homomorphism `s : 𝕎 K →+* R` that induces
the identity of the residue field `K`, by Theorem 4.7 with `S = K`, `B = R`, `I = 𝔪` and
`f = id`. -/
theorem existsUnique_section [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    ∃! s : WittVector p (ResidueField R) →+* R, (residue R).comp s = constantCoeff := by
  obtain ⟨s, hs, hu⟩ := CohenExamples.WittUniversal.existsUnique_lift (I := maximalIdeal R)
    (p_mem_maximalIdeal p R) (RingHom.id (ResidueField R))
  exact ⟨s, hs.trans (RingHom.id_comp _), fun t ht ↦ hu t (ht.trans (RingHom.id_comp _).symm)⟩

/-- **Theorem 4.10**, second part: if `x` generates the maximal ideal and `s : 𝕎 K →+* R` induces
the identity of `K`, then some surjective ring homomorphism `φ` from power series over `𝕎 K`
restricts to `s` and sends each `X i` to `x i`. The composite of `s` with the residue map is the
reduction `𝕎 K →+* K`, which is surjective, so this is Theorem 2.1 with `A = 𝕎 K` and `I = 𝔪`. -/
theorem exists_surjective {σ : Type*} [Finite σ] (x : σ → R)
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (s : WittVector p (ResidueField R) →+* R)
    (hs : (residue R).comp s = constantCoeff) :
    ∃ φ : MvPowerSeries σ (WittVector p (ResidueField R)) →+* R,
      Function.Surjective φ ∧ φ.comp MvPowerSeries.C = s ∧ ∀ i, φ (MvPowerSeries.X i) = x i :=
  MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete (I := maximalIdeal R) s
    (fun a ↦ ⟨teichmuller p a, (RingHom.congr_fun hs (teichmuller p a)).trans
      (teichmuller_coeff_zero (p := p) a)⟩) x hx

end CohenExamples.PerfectResidueField
