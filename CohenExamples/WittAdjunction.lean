/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import CohenExamples.WittUniversal
public import Mathlib.RingTheory.WittVector.Complete

/-!
# Witt vectors are left adjoint to tilting (Corollary 4.8)

This file proves Corollary 4.8 of *The Cohen Structure Theorem*. Let `S` be a perfect ring in which
`p = 0`, and let `B` be a ring that is complete for the ideal `(p)`. Write `B♭` for the tilt of
`B`, the perfection of `B ⧸ (p)`, and `θ : 𝕎 B♭ →+* B` for Fontaine's map. Then sending
`h : S →+* B♭` to `θ ∘ 𝕎 h : 𝕎 S →+* B` is a bijection, and it is natural in `S` and in `B`. In
the language of categories, `𝕎` is left adjoint to tilting, with counit `θ`.

The adjunction is stated through this bijection and its two naturality squares; the two
categories are not bundled.

* `ofTilt`, `mk_ofTilt`: the homomorphism `θ ∘ 𝕎 h`, and its reduction modulo `p`;
* `modP`, `modP_comp_constantCoeff`: the reduction `S →+* B ⧸ (p)` of a ring homomorphism
  `g : 𝕎 S →+* B`, as `𝕎 S ⧸ (p) = S`;
* `modP_ofTilt`: `θ ∘ 𝕎 h` reduces to `h` followed by `c ↦ c₀`, which determines `h`
  (Proposition 4.6);
* `ofTilt_flatHom_modP`: every `g` is the lift `θ ∘ 𝕎 (f♭)` of its reduction `f`, by the
  uniqueness in Theorem 4.7;
* `homEquiv`: the bijection;
* `ofTilt_comp`: it is natural in `S`, as `𝕎` is a functor;
* `tiltMap`, `comp_ofTilt`: it is natural in `B`, by the uniqueness in Theorem 4.7;
* `ofTilt_id`: the counit is `θ`.
-/

@[expose] public section

namespace CohenExamples.WittAdjunction

open Ideal WittVector CohenExamples.WittUniversal

variable {p : ℕ}

section ModPMap

/-! ### The homomorphism that a ring homomorphism induces modulo `p` -/

variable {B : Type*} [CommRing B] {B' : Type*} [CommRing B']

/-- The homomorphism `B ⧸ (p) →+* B' ⧸ (p)` that `v : B →+* B'` induces. -/
noncomputable def modPMap (v : B →+* B') : ModP B p →+* ModP B' p :=
  Ideal.quotientMap (span {(p : B')}) v <| (span_singleton_le_iff_mem _).mpr <| by
    rw [Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _

theorem modPMap_mk (v : B →+* B') (b : B) :
    modPMap v (Ideal.Quotient.mk (span {(p : B)}) b) = Ideal.Quotient.mk (span {(p : B')}) (v b) :=
  rfl

end ModPMap

variable [Fact p.Prime]

local notation "𝕎" => WittVector p

section OfTilt

/-! ### The homomorphism `θ ∘ 𝕎 h` -/

variable {S : Type*} [CommRing S]
variable {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)] [IsAdicComplete (span {(p : B)}) B]

/-- The homomorphism `θ ∘ 𝕎 h : 𝕎 S →+* B` that `h : S →+* B♭` induces, where `θ` is Fontaine's
map. -/
noncomputable def ofTilt (h : S →+* PreTilt B p) : 𝕎 S →+* B :=
  (fontaineTheta B p).comp (WittVector.map h)

/-- `θ ∘ 𝕎 h` reduces modulo `p` to `h` followed by `c ↦ c₀`. -/
theorem mk_ofTilt (h : S →+* PreTilt B p) (x : 𝕎 S) :
    Ideal.Quotient.mk (span {(p : B)}) (ofTilt h x) = PreTilt.coeff 0 (h (constantCoeff x)) := by
  rw [ofTilt, RingHom.comp_apply, mk_fontaineTheta, WittVector.map_coeff]
  rfl

/-- The bijection is natural in `S`: `θ ∘ 𝕎 (h ∘ u) = (θ ∘ 𝕎 h) ∘ 𝕎 u` for a ring homomorphism
`u : S' →+* S`, as `𝕎` is a functor. -/
theorem ofTilt_comp {S' : Type*} [CommRing S'] (h : S →+* PreTilt B p) (u : S' →+* S) :
    ofTilt (h.comp u) = (ofTilt h).comp (WittVector.map u) :=
  RingHom.ext fun _ ↦ congrArg (fontaineTheta B p) (WittVector.ext fun _ ↦ rfl)

/-- The counit of the adjunction is Fontaine's map `θ`: it is the homomorphism `θ ∘ 𝕎 h` for the
identity `h` of `B♭`. -/
theorem ofTilt_id : ofTilt (RingHom.id (PreTilt B p)) = fontaineTheta B p := by
  rw [ofTilt, WittVector.map_id, RingHom.comp_id]

end OfTilt

section Reduction

/-! ### The reduction of a homomorphism `𝕎 S →+* B` modulo `p` -/

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] {B : Type*} [CommRing B]

/-- The reduction `S →+* B ⧸ (p)` of a ring homomorphism `g : 𝕎 S →+* B`. As `S` is perfect, the
kernel of the reduction `𝕎 S →+* S` is `(p)`, and `g` maps it into `(p)`. -/
noncomputable def modP (g : 𝕎 S →+* B) : S →+* ModP B p :=
  (constantCoeff : 𝕎 S →+* S).liftOfSurjective (constantCoeff_surjective p)
    ⟨(Ideal.Quotient.mk (span {(p : B)})).comp g, fun x hx ↦ by
      rw [ker_constantCoeff, Ideal.mem_span_singleton'] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, map_natCast,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩

/-- The reduction of `g` modulo `p`, after the reduction `𝕎 S →+* S`, is `g` followed by
`B →+* B ⧸ (p)`. -/
theorem modP_comp_constantCoeff (g : 𝕎 S →+* B) :
    (modP g).comp constantCoeff = (Ideal.Quotient.mk (span {(p : B)})).comp g :=
  RingHom.liftOfSurjective_comp _ _ _

end Reduction

section Bijection

/-! ### The bijection -/

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
variable {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)] [IsAdicComplete (span {(p : B)}) B]

/-- The reduction of `θ ∘ 𝕎 h` modulo `p` is `h` followed by `c ↦ c₀`. By Proposition 4.6, this
determines `h`. -/
theorem modP_ofTilt (h : S →+* PreTilt B p) : modP (ofTilt h) = (PreTilt.coeff 0).comp h := by
  refine RingHom.ext fun a ↦ ?_
  obtain ⟨x, rfl⟩ := constantCoeff_surjective p a
  exact (RingHom.congr_fun (modP_comp_constantCoeff (ofTilt h)) x).trans (mk_ofTilt h x)

/-- Every ring homomorphism `g : 𝕎 S →+* B` is the lift `θ ∘ 𝕎 (f♭)` of its reduction `f` modulo
`p`, by the uniqueness in Theorem 4.7. -/
theorem ofTilt_flatHom_modP (g : 𝕎 S →+* B) : ofTilt (flatHom (modP g)) = g := by
  refine lift_unique (f := modP g) (Ideal.mem_span_singleton_self _) (RingHom.ext fun x ↦ ?_)
    (modP_comp_constantCoeff g).symm
  exact mk_thetaLift (modP g) x

/-- **Corollary 4.8.** Let `S` be a perfect ring in which `p = 0`, and let `B` be a ring that is
complete for the ideal `(p)`. Then sending `h : S →+* B♭` to `θ ∘ 𝕎 h : 𝕎 S →+* B` is a
bijection. Its inverse sends `g` to `f♭`, where `f` is the reduction of `g` modulo `p`. -/
noncomputable def homEquiv : (S →+* PreTilt B p) ≃ (𝕎 S →+* B) where
  toFun := ofTilt
  invFun g := flatHom (modP g)
  left_inv h := by
    change flatHom (modP (ofTilt h)) = h
    rw [modP_ofTilt]
    exact (Perfection.lift p S (ModP B p)).apply_symm_apply h
  right_inv := ofTilt_flatHom_modP

end Bijection

section NaturalInB

/-! ### Naturality in the complete ring -/

variable {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)]
variable {B' : Type*} [CommRing B'] [Fact ¬IsUnit (p : B')]

/-- The homomorphism `v♭ : B♭ →+* B'♭` of tilts that `v : B →+* B'` induces. -/
noncomputable def tiltMap (v : B →+* B') : PreTilt B p →+* PreTilt B' p :=
  Perfection.map p (modPMap v)

variable [IsAdicComplete (span {(p : B)}) B] [IsAdicComplete (span {(p : B')}) B']
variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- The bijection is natural in `B`: `v ∘ θ ∘ 𝕎 h = θ ∘ 𝕎 (v♭ ∘ h)` for a ring homomorphism
`v : B →+* B'`. Both sides reduce modulo `p` to the same homomorphism, so they are equal by the
uniqueness in Theorem 4.7. -/
theorem comp_ofTilt (v : B →+* B') (h : S →+* PreTilt B p) :
    v.comp (ofTilt h) = ofTilt ((tiltMap v).comp h) := by
  refine lift_unique (f := (modPMap v).comp ((PreTilt.coeff 0).comp h))
    (Ideal.mem_span_singleton_self _) (RingHom.ext fun x ↦ ?_) (RingHom.ext fun x ↦ ?_)
  · exact (modPMap_mk v _).symm.trans (congrArg (modPMap v) (mk_ofTilt h x))
  · exact mk_ofTilt ((tiltMap v).comp h) x

end NaturalInB

end CohenExamples.WittAdjunction
