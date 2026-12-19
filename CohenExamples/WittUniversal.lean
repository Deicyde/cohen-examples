/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-!
# The universal property of Witt vectors (Theorem 4.7)

This file proves Theorem 4.7 of *The Cohen Structure Theorem*. Let `S` be a perfect ring in which
`p = 0`, and let `B` be a ring that is complete for an ideal `I` containing `p`. Then every ring
homomorphism `f : S →+* B ⧸ I` lifts uniquely to the ring `𝕎 S` of Witt vectors: exactly one ring
homomorphism `g : 𝕎 S →+* B` reduces modulo `I` to `f` composed with the reduction `𝕎 S →+* S`.

The declarations follow the sketch of proof in the paper:

* `sub_mem_pow_succ`: two homomorphisms `𝕎 S →+* T` that agree modulo an ideal `J` containing `p`
  agree on Teichmüller representatives modulo `J ^ (n + 1)`, by Lemma 4.1, and then everywhere,
  by the Teichmüller expansions;
* `lift_unique`: so a lift is unique, as `B` is complete;
* `flatHom`, `thetaLift`, `mk_thetaLift`: when `I = (p)`, Fontaine's map gives the lift;
* `nilpotentLift`, `reduceModP_nilpotentLift`: in `B ⧸ (I ^ (n + 1) + (p))`, raising lifts to the
  power `p ^ n` lifts `f` to a ring homomorphism;
* `liftPow`, `reduce_liftPow`: the case `I = (p)`, for the ring `B ⧸ I ^ (n + 1)`, lifts it to
  `𝕎 S →+* B ⧸ I ^ (n + 1)`;
* `factorPowSucc_comp_liftPow`: these maps are compatible, by the argument for uniqueness;
* `lift`, `mk_comp_lift`: their limit lifts `f`;
* `existsUnique_lift`: the theorem.
-/

@[expose] public section

namespace CohenExamples.WittUniversal

open Ideal IsAdicComplete WittVector

variable {p : ℕ}

section Nilpotent

/-! ### The rings `B ⧸ I ^ (n + 1)` and `B ⧸ (I ^ (n + 1) + (p))` -/

variable {T : Type*} [CommRing T]

/-- A ring is complete for an ideal `J` with `J ^ m = 0`. -/
theorem isAdicComplete_of_pow_eq_bot {J : Ideal T} {m : ℕ} (hJ : J ^ m = ⊥) :
    IsAdicComplete J T where
  haus' x hx := by simpa [hJ, SModEq.sub_mem] using hx m
  prec' f hf := by
    refine ⟨f m, fun n ↦ ?_⟩
    rcases le_total n m with h | h
    · exact hf h
    · have := hf h
      rw [hJ, Submodule.bot_smul, SModEq.sub_mem, Submodule.mem_bot, sub_eq_zero] at this
      rw [this]

variable {B : Type*} [CommRing B] {I : Ideal B}

/-- `p ^ (n + 1) = 0` in `B ⧸ I ^ (n + 1)`, as `p ∈ I`. -/
theorem p_pow_eq_zero (hpI : (p : B) ∈ I) (n : ℕ) : (p : B ⧸ I ^ (n + 1)) ^ (n + 1) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (I ^ (n + 1))), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hpI _

/-- `p` is not a unit of `B ⧸ I ^ (n + 1)`, where it is nilpotent. -/
instance fact_not_isUnit [hpI : Fact ((p : B) ∈ I)] [hI : Fact (I ≠ ⊤)] (n : ℕ) :
    Fact ¬IsUnit (p : B ⧸ I ^ (n + 1)) := by
  have : Nontrivial (B ⧸ I ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hI.out (pow_le_self n.succ_ne_zero))
  exact ⟨IsNilpotent.not_isUnit ⟨n + 1, p_pow_eq_zero hpI.out n⟩⟩

/-- `B ⧸ I ^ (n + 1)` is complete for `(p)`, as `p ^ (n + 1) = 0` there. -/
instance isAdicComplete_span_p [hpI : Fact ((p : B) ∈ I)] (n : ℕ) :
    IsAdicComplete (span {(p : B ⧸ I ^ (n + 1))}) (B ⧸ I ^ (n + 1)) :=
  isAdicComplete_of_pow_eq_bot (m := n + 1) <| by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, p_pow_eq_zero hpI.out n]

/-- The reduction `B ⧸ I ^ (n + 1) →+* B ⧸ I`. -/
noncomputable abbrev reduce (n : ℕ) : B ⧸ I ^ (n + 1) →+* B ⧸ I :=
  Ideal.Quotient.factor (pow_le_self n.succ_ne_zero)

/-- An element of `B ⧸ I ^ (n + 1)` that reduces to `0` lies in the image of `I`. -/
theorem mem_map_of_reduce_eq_zero {n : ℕ} {z : B ⧸ I ^ (n + 1)} (hz : reduce n z = 0) :
    z ∈ I.map (Ideal.Quotient.mk (I ^ (n + 1))) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [reduce, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
  exact Ideal.mem_map_of_mem _ hz

variable (hpI : (p : B) ∈ I) (n : ℕ)

/-- The reduction `B ⧸ (I ^ (n + 1) + (p)) →+* B ⧸ I`, as `p ∈ I`. -/
noncomputable def reduceModP : ModP (B ⧸ I ^ (n + 1)) p →+* B ⧸ I :=
  Ideal.Quotient.lift _ (reduce n) fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_natCast, ← map_natCast (Ideal.Quotient.mk I),
      Ideal.Quotient.eq_zero_iff_mem.mpr hpI, mul_zero]

theorem reduceModP_mk (b : B) :
    reduceModP hpI n (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk I b :=
  rfl

theorem reduceModP_surjective : Function.Surjective (reduceModP hpI n) := by
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨_, reduceModP_mk hpI n b⟩

/-- The kernel of `reduceModP` is killed by the power `p ^ n`: it is the image of `I`, whose
`(n + 1)`-th power is zero, and `n + 1 ≤ p ^ n`. -/
theorem pow_eq_zero_of_reduceModP_eq_zero [hp : Fact p.Prime] {x : ModP (B ⧸ I ^ (n + 1)) p}
    (hx : reduceModP hpI n x = 0) : x ^ p ^ n = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [reduceModP_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  have h1 : (Ideal.Quotient.mk (I ^ (n + 1)) b) ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hx _
  refine pow_eq_zero_of_le (Nat.succ_le_of_lt (Nat.lt_pow_self hp.out.one_lt)) ?_
  rw [← map_pow, h1, map_zero]

variable [Fact p.Prime] [Fact ¬IsUnit (p : B ⧸ I ^ (n + 1))]

/-- Raising to the power `p ^ n` factors through `reduceModP`: a ring homomorphism
`B ⧸ I →+* B ⧸ (I ^ (n + 1) + (p))` sending the class of `y` to `y ^ p ^ n`. -/
noncomputable def powLift : B ⧸ I →+* ModP (B ⧸ I ^ (n + 1)) p :=
  (reduceModP hpI n).liftOfSurjective (reduceModP_surjective hpI n)
    ⟨iterateFrobenius (ModP (B ⧸ I ^ (n + 1)) p) p n, fun _ hx ↦
      (RingHom.mem_ker).mpr (pow_eq_zero_of_reduceModP_eq_zero hpI n ((RingHom.mem_ker).mp hx))⟩

theorem reduceModP_powLift (y : B ⧸ I) : reduceModP hpI n (powLift hpI n y) = y ^ p ^ n := by
  obtain ⟨x, rfl⟩ := reduceModP_surjective hpI n y
  rw [powLift, RingHom.liftOfSurjective_comp_apply]
  exact map_pow _ x (p ^ n)

end Nilpotent

variable [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

local notation "𝕎" => WittVector p

section NilpotentLift

variable {B : Type*} [CommRing B] {I : Ideal B} (hpI : (p : B) ∈ I) (n : ℕ)
variable [Fact ¬IsUnit (p : B ⧸ I ^ (n + 1))] (f : S →+* B ⧸ I)

/-- The ring homomorphism `S →+* B ⧸ (I ^ (n + 1) + (p))` sending `a` to `y ^ p ^ n`, for any `y`
lifting `f (a ^ (1 / p ^ n))`. -/
noncomputable def nilpotentLift : S →+* ModP (B ⧸ I ^ (n + 1)) p :=
  (powLift hpI n).comp (f.comp (iterateFrobeniusEquiv S p n).symm.toRingHom)

/-- `nilpotentLift` lifts `f`. -/
theorem reduceModP_nilpotentLift (a : S) : reduceModP hpI n (nilpotentLift hpI n f a) = f a := by
  rw [nilpotentLift, RingHom.comp_apply, reduceModP_powLift, RingHom.comp_apply, ← map_pow]
  congr 1
  exact (iterateFrobeniusEquiv S p n).apply_symm_apply a

end NilpotentLift

section Theta

variable {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]

/-- The map `h♭ : S →+* T♭` that `h : S →+* T ⧸ (p)` induces, as `S` is perfect. -/
noncomputable def flatHom (h : S →+* ModP T p) : S →+* PreTilt T p :=
  Perfection.lift p S (ModP T p) h

variable [IsAdicComplete (span {(p : T)}) T]

/-- The case `I = (p)` (the remark after Proposition 4.6): for `h : S →+* T ⧸ (p)`, Fontaine's map
`θ` composed with `𝕎 (h♭)`. -/
noncomputable def thetaLift (h : S →+* ModP T p) : 𝕎 S →+* T :=
  (fontaineTheta T p).comp (WittVector.map (flatHom h))

/-- `θ ∘ 𝕎 (h♭)` lifts `h` modulo `p`. -/
theorem mk_thetaLift (h : S →+* ModP T p) (x : 𝕎 S) :
    Ideal.Quotient.mk (span {(p : T)}) (thetaLift h x) = h (constantCoeff x) := by
  rw [thetaLift, RingHom.comp_apply, mk_fontaineTheta, WittVector.map_coeff]
  rfl

end Theta

section Uniqueness

variable {T : Type*} [CommRing T] {J : Ideal T}

/-- The Teichmüller representative of `a` is the `p ^ n`-th power of that of `a ^ (1 / p ^ n)`. -/
theorem teichmuller_eq_pow (a : S) (n : ℕ) :
    teichmuller p a = teichmuller p ((iterateFrobeniusEquiv S p n).symm a) ^ p ^ n := by
  rw [← map_pow]
  congr 1
  exact ((iterateFrobeniusEquiv S p n).apply_symm_apply a).symm

/-- Two ring homomorphisms `𝕎 S →+* T` that agree modulo an ideal `J` containing `p` agree modulo
`J ^ (n + 1)`: first on Teichmüller representatives, by Lemma 4.1, and then everywhere, since
`p ^ (n + 1) ∈ J ^ (n + 1)` and every Witt vector is a Teichmüller expansion. -/
theorem sub_mem_pow_succ (hpJ : (p : T) ∈ J) {g g' : 𝕎 S →+* T} (h : ∀ x, g x - g' x ∈ J)
    (n : ℕ) (x : 𝕎 S) : g x - g' x ∈ J ^ (n + 1) := by
  have hteich (a : S) : g (teichmuller p a) - g' (teichmuller p a) ∈ J ^ (n + 1) := by
    rw [teichmuller_eq_pow a n, map_pow, map_pow, ← SModEq.sub_mem]
    exact SModEq.pow_pow_add_one hpJ (SModEq.sub_mem.mpr (h _)) n
  have key : (Ideal.Quotient.mk (J ^ (n + 1))).comp g = (Ideal.Quotient.mk (J ^ (n + 1))).comp g' :=
    by
    refine eq_of_apply_teichmuller_eq _ _ ⟨n + 1, ?_⟩ fun a ↦ Ideal.Quotient.eq.mpr (hteich a)
    rw [← map_natCast (Ideal.Quotient.mk (J ^ (n + 1))), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hpJ _
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun key x)

variable {B : Type*} [CommRing B] {I : Ideal B}

/-- At most one ring homomorphism `𝕎 S →+* B` lifts a given `f : S →+* B ⧸ I`, when `B` is
complete for `I` and `p ∈ I`. -/
theorem lift_unique [IsHausdorff I B] (hpI : (p : B) ∈ I) {f : S →+* B ⧸ I} {g g' : 𝕎 S →+* B}
    (hg : (Ideal.Quotient.mk I).comp g = f.comp constantCoeff)
    (hg' : (Ideal.Quotient.mk I).comp g' = f.comp constantCoeff) : g = g' := by
  have h (x : 𝕎 S) : g x - g' x ∈ I := by
    rw [← Ideal.Quotient.eq]
    exact (RingHom.congr_fun hg x).trans (RingHom.congr_fun hg' x).symm
  ext x
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  cases n with
  | zero => simp
  | succ n => exact sub_mem_pow_succ hpI h n x

end Uniqueness

section Lift

variable {B : Type*} [CommRing B] {I : Ideal B} [hpI : Fact ((p : B) ∈ I)] [Fact (I ≠ ⊤)]
variable (f : S →+* B ⧸ I)

/-- The lift of `f` to `𝕎 S →+* B ⧸ I ^ (n + 1)`: the case `I = (p)`, for the ring
`B ⧸ I ^ (n + 1)`, which is complete for `(p)`, applied to `nilpotentLift`. -/
noncomputable def liftPow (n : ℕ) : 𝕎 S →+* B ⧸ I ^ (n + 1) :=
  thetaLift (nilpotentLift hpI.out n f)

/-- `liftPow f n` lifts `f`. -/
theorem reduce_liftPow (n : ℕ) (x : 𝕎 S) : reduce n (liftPow f n x) = f (constantCoeff x) := by
  have : reduce n (liftPow f n x) =
      reduceModP hpI.out n (Ideal.Quotient.mk _ (liftPow f n x)) := rfl
  rw [this, liftPow, mk_thetaLift, reduceModP_nilpotentLift]

/-- The maps `liftPow f n` are compatible, by the argument for uniqueness. -/
theorem factorPowSucc_comp_liftPow (n : ℕ) :
    (Ideal.Quotient.factorPowSucc I (n + 1)).comp (liftPow f (n + 1)) = liftPow f n := by
  ext x
  have hJ : (I.map (Ideal.Quotient.mk (I ^ (n + 1)))) ^ (n + 1) = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hpJ : (p : B ⧸ I ^ (n + 1)) ∈ I.map (Ideal.Quotient.mk (I ^ (n + 1))) := by
    rw [← map_natCast (Ideal.Quotient.mk (I ^ (n + 1)))]
    exact Ideal.mem_map_of_mem _ hpI.out
  have key := sub_mem_pow_succ hpJ (g := (Ideal.Quotient.factorPowSucc I (n + 1)).comp
    (liftPow f (n + 1))) (g' := liftPow f n) (fun y ↦ mem_map_of_reduce_eq_zero (by
      have h1 : reduce n (Ideal.Quotient.factorPowSucc I (n + 1) (liftPow f (n + 1) y)) =
          reduce (n + 1) (liftPow f (n + 1) y) := by
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (liftPow f (n + 1) y)
        rw [← hb]
        rfl
      rw [map_sub, RingHom.comp_apply, h1, reduce_liftPow, reduce_liftPow, sub_self])) n x
  rwa [hJ, Ideal.mem_bot, sub_eq_zero] at key

variable [IsAdicComplete I B]

/-- The lift `𝕎 S →+* B` of `f`: the limit of the maps `liftPow f n`. -/
noncomputable def lift : 𝕎 S →+* B :=
  Order.succ_strictMono.liftRingHom I (liftPow f) (factorPowSucc_comp_liftPow f _)

/-- The limit lifts `f`. -/
theorem mk_comp_lift : (Ideal.Quotient.mk I).comp (lift f) = f.comp constantCoeff := by
  ext x
  have h : Ideal.Quotient.mk (I ^ (0 + 1)) (lift f x) = liftPow f 0 x :=
    Order.succ_strictMono.mk_liftRingHom I (liftPow f) (factorPowSucc_comp_liftPow f _) x
  calc Ideal.Quotient.mk I (lift f x) = reduce 0 (Ideal.Quotient.mk (I ^ (0 + 1)) (lift f x)) :=
        rfl
    _ = f (constantCoeff x) := by rw [h, reduce_liftPow]

end Lift

/-- **Theorem 4.7** (the universal property of Witt vectors). Let `S` be a perfect ring in which
`p = 0`, and let `B` be a ring that is complete for an ideal `I` containing `p`. Then every ring
homomorphism `f : S →+* B ⧸ I` lifts uniquely to `𝕎 S`: exactly one ring homomorphism
`g : 𝕎 S →+* B` reduces modulo `I` to `f` composed with the reduction `𝕎 S →+* S`. -/
theorem existsUnique_lift {B : Type*} [CommRing B] {I : Ideal B} [IsAdicComplete I B]
    (hpI : (p : B) ∈ I) (f : S →+* B ⧸ I) :
    ∃! g : 𝕎 S →+* B, (Ideal.Quotient.mk I).comp g = f.comp constantCoeff := by
  by_cases hI : I = ⊤
  · -- Then `B = 0`, as `B` is Hausdorff for `I = ⊤`.
    subst hI
    have hB (x : B) : x = 0 := IsHausdorff.haus' (I := (⊤ : Ideal B)) x fun n ↦ by
      simp [SModEq.sub_mem, Ideal.top_pow]
    have : Subsingleton B := ⟨fun x y ↦ (hB x).trans (hB y).symm⟩
    have : Subsingleton (B ⧸ (⊤ : Ideal B)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    refine ⟨
      { toFun := fun _ ↦ 0
        map_one' := (hB 1).symm
        map_mul' := fun _ _ ↦ (hB _).symm
        map_zero' := rfl
        map_add' := fun _ _ ↦ (hB _).symm }, RingHom.ext fun _ ↦ Subsingleton.elim _ _,
      fun g _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  · have : Fact ((p : B) ∈ I) := ⟨hpI⟩
    have : Fact (I ≠ ⊤) := ⟨hI⟩
    exact ⟨lift f, mk_comp_lift f, fun g hg ↦ lift_unique hpI hg (mk_comp_lift f)⟩

end CohenExamples.WittUniversal
