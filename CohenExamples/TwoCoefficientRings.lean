/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import CohenExamples.CompletedLocalization
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Example 6.2: two coefficient rings

Definition 6.1 and Example 6.2 of *The Cohen Structure Theorem*. A *coefficient ring* of a local
ring `R` with residue field `K` of characteristic `p` is a subring `V ⊆ R` that is a complete
local ring with maximal ideal `V ∩ 𝔪 = pV` and that the residue map sends onto `K`
(`CohenExamples.IsCoefficientRing`). Example 6.2 shows that a coefficient ring need not be
unique. Its sentences match the declarations of this file and of
`CohenExamples.CompletedLocalization` as follows.

* "Let `C` be the completion of the localization `ℤ[t]_(p)`, a complete discrete valuation ring
  with maximal ideal `(p)` and residue field `𝔽_p(t)`, and let `R = C⟦X⟧`": `RingC p` and
  `isCompleteDVR_ringC` in `CohenExamples.CompletedLocalization`, and `RingR p` here.
* "Then `C` is a coefficient ring of `R`": `isCoefficientRing_range_C`.
* "As in 2.4, the substitution `t ↦ t + X` extends to the localization, and then, as `R` is
  complete, to a ring homomorphism `σ : C → R` that induces the identity of `𝔽_p(t)`":
  `substPoly p` is the substitution on `ℤ[t]`, `substLoc p` its extension to `ℤ[t]_(p)`, and
  `sigma p` the extension to `C` (`sigma_algebraMap`, `sigma_t`), which uses that `R` is complete
  (`isAdicComplete_maximalIdeal_powerSeries`); `residue_sigma` says that `σ` induces the identity
  of the residue field.
* "`σ(C)` is another coefficient ring of `R`": `isCoefficientRing_range_sigma`, and
  `range_sigma_ne_range_C` for "another".
* "It does not contain `t`, as `X = (t + X) - t` is not in `σ(C) ∩ 𝔪 = pσ(C)`":
  `C_t_notMem_range_sigma`.

The two coefficient rings are images of sections of the constant coefficient map `R → C`
(`constantCoeff_sigma`), and `isCoefficientRing_range` shows that such an image is a
coefficient ring. That `R = C⟦X⟧` is complete for its maximal ideal follows TauCeti's
`PowerSeries.isAdicComplete_maximalIdeal`: a Cauchy sequence of power series converges
coefficientwise.
-/

@[expose] public section

namespace CohenExamples

open IsLocalRing
open scoped Polynomial PowerSeries

section Definition

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **Definition 6.1.** A *coefficient ring* of a local ring `R`, whose residue field `K` has
characteristic `p`, is a subring `V ⊆ R` that is a complete local ring with maximal ideal
`V ∩ 𝔪 = pV` and that the residue map sends onto `K`. -/
structure IsCoefficientRing (V : Subring R) : Prop where
  /-- `V` is a local ring. -/
  isLocalRing : IsLocalRing V
  /-- The maximal ideal of `V` is `V ∩ 𝔪`. -/
  maximalIdeal_eq_comap : maximalIdeal V = (maximalIdeal R).comap V.subtype
  /-- `V ∩ 𝔪 = pV`, where `p` is the characteristic of the residue field. -/
  comap_eq_span :
    (maximalIdeal R).comap V.subtype = Ideal.span {(ringChar (ResidueField R) : V)}
  /-- `V` is complete for its maximal ideal. -/
  isAdicComplete : IsAdicComplete (maximalIdeal V) V
  /-- The residue map sends `V` onto the residue field. -/
  surjective_residue : Function.Surjective fun v : V ↦ residue R v

end Definition

namespace TwoCoefficientRings

section PowerSeries

open PowerSeries

variable {A : Type*} [CommRing A]

/-- A power series over a local ring lies in the maximal ideal exactly when its constant
coefficient does. -/
theorem mem_maximalIdeal_powerSeries_iff [IsLocalRing A] {φ : A⟦X⟧} :
    φ ∈ maximalIdeal A⟦X⟧ ↔ constantCoeff φ ∈ maximalIdeal A := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]

/-- The maximal ideal of `A⟦X⟧` consists of the series with constant coefficient in that of
`A`. -/
theorem maximalIdeal_powerSeries_eq_comap [IsLocalRing A] :
    maximalIdeal A⟦X⟧ = (maximalIdeal A).comap constantCoeff :=
  Ideal.ext fun _ ↦ mem_maximalIdeal_powerSeries_iff

/-- A power series lies in the `N`-th power of the ideal of series with constant coefficient in
`I` exactly when its `k`-th coefficient lies in `I ^ (N - k)` for every `k`. -/
theorem mem_comap_constantCoeff_pow_iff (I : Ideal A) {N : ℕ} {f : A⟦X⟧} :
    f ∈ I.comap constantCoeff ^ N ↔ ∀ k, coeff k f ∈ I ^ (N - k) := by
  constructor
  · intro hf
    induction N generalizing f with
    | zero => simp
    | succ N ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb k ↦ ?_)
        (fun a b ha hb k ↦ by rw [map_add]; exact add_mem (ha k) (hb k))
      rw [coeff_mul]
      refine Ideal.sum_mem _ fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      -- The second factor has constant coefficient in `I` and arbitrary higher coefficients.
      have hb' : coeff ij.2 b ∈ I ^ (1 - ij.2) := by
        rcases Nat.eq_zero_or_pos ij.2 with h | h
        · simpa [h] using hb
        · simp [Nat.sub_eq_zero_of_le h]
      refine Ideal.pow_le_pow_right (show N + 1 - k ≤ (N - ij.1) + (1 - ij.2) by omega) ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul (ih ha ij.1) hb'
  · intro hf
    have hC : I.map C ≤ I.comap constantCoeff :=
      Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by simpa using ha
    have hX : (X : A⟦X⟧) ∈ I.comap constantCoeff := by simp
    -- Split `f` into its first `N` monomials and a multiple of `X ^ N`.
    rw [eq_X_pow_mul_shift_add_trunc N f, ← Polynomial.eval₂_C_X_eq_coe,
      eval₂_trunc_eq_sum_range]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX N))
      (Ideal.sum_mem _ fun k hk ↦ ?_)
    -- The `k`-th monomial is a product of an element of `I ^ (N - k)` and `X ^ k`.
    rw [← Nat.sub_add_cancel (Finset.mem_range.mp hk).le, pow_add]
    refine Ideal.mul_mem_mul (Ideal.pow_right_mono hC _ ?_) (Ideal.pow_mem_pow hX k)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem C (hf k)

/-- If `A` is `I`-adically Hausdorff, then `A⟦X⟧` is Hausdorff for the ideal of series with
constant coefficient in `I`. -/
theorem isHausdorff_comap_constantCoeff (I : Ideal A) [IsHausdorff I A] :
    IsHausdorff (I.comap constantCoeff) A⟦X⟧ := by
  refine ⟨fun f hf ↦ ext fun k ↦ IsHausdorff.haus ‹_› _ fun n ↦ ?_⟩
  simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, mem_comap_constantCoeff_pow_iff] at hf ⊢
  simpa using hf (n + k) k

/-- If `A` is `I`-adically precomplete, then `A⟦X⟧` is precomplete for the ideal of series with
constant coefficient in `I`: a Cauchy sequence converges coefficientwise. -/
theorem isPrecomplete_comap_constantCoeff (I : Ideal A) [IsPrecomplete I A] :
    IsPrecomplete (I.comap constantCoeff) A⟦X⟧ := by
  refine ⟨fun f hf ↦ ?_⟩
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
  -- The `k`-th coefficients, read from index `k` on, form an `I`-adic Cauchy sequence.
  have (k : ℕ) : ∃ L : A, ∀ n, coeff k (f (n + k)) - L ∈ I ^ n := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹_› (f := fun n ↦ coeff k (f (n + k)))
      fun {m n} hmn ↦ by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
        simpa using (mem_comap_constantCoeff_pow_iff I).mp
          (hf (show m + k ≤ n + k by omega)) k
    exact ⟨L, fun n ↦ by simpa [SModEq.sub_mem] using hL n⟩
  choose L hL using this
  refine ⟨mk L, fun n ↦ (mem_comap_constantCoeff_pow_iff I).mpr fun k ↦ ?_⟩
  rcases le_or_gt k n with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    simpa using hL k j
  · simp [Nat.sub_eq_zero_of_le h.le]

/-- **Power series over a complete local ring are complete.** If a local ring `A` is complete
for its maximal ideal, then so is `A⟦X⟧`. -/
instance isAdicComplete_maximalIdeal_powerSeries [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] : IsAdicComplete (maximalIdeal A⟦X⟧) A⟦X⟧ := by
  rw [maximalIdeal_powerSeries_eq_comap]
  exact { isHausdorff_comap_constantCoeff _, isPrecomplete_comap_constantCoeff _ with }

/-- The image of a section `f` of the constant coefficient map `A⟦X⟧ → A` is a coefficient ring
of `A⟦X⟧`, when `A` is a complete local ring whose maximal ideal is generated by the
characteristic of the residue field. -/
theorem isCoefficientRing_range [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hA : maximalIdeal A = Ideal.span {(ringChar (ResidueField A⟦X⟧) : A)})
    (f : A →+* A⟦X⟧) (hf : ∀ a, constantCoeff (f a) = a) : IsCoefficientRing f.range := by
  let e : A ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h ↦ Function.LeftInverse.injective hf (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩
  have : Nontrivial f.range := e.injective.nontrivial
  have : IsLocalRing f.range := .of_surjective' f.rangeRestrict f.rangeRestrict_surjective
  -- `f a` lies in the maximal ideal of `A⟦X⟧`, or of `f(A)`, exactly when `a` lies in that of `A`.
  have hmem (a : A) : f a ∈ maximalIdeal A⟦X⟧ ↔ a ∈ maximalIdeal A := by
    rw [mem_maximalIdeal_powerSeries_iff, hf]
  have hmax (a : A) : e a ∈ maximalIdeal f.range ↔ a ∈ maximalIdeal A := by
    simp only [mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff e a)
  have hmap : (maximalIdeal A).map e = maximalIdeal f.range := by
    rw [← Ideal.comap_symm]
    ext v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [Ideal.mem_comap, RingEquiv.symm_apply_apply]
    exact (hmax a).symm
  have hcomap : (maximalIdeal A⟦X⟧).comap f.range.subtype = maximalIdeal f.range := by
    ext v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [Ideal.mem_comap]
    exact (hmem a).trans (hmax a).symm
  refine ⟨this, hcomap.symm, ?_, ?_, fun k ↦ ?_⟩
  · rw [hcomap, ← hmap, hA, Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [← hmap]
    exact (IsAdicComplete.congr_ringEquiv _ e).mpr inferInstance
  · obtain ⟨φ, rfl⟩ := residue_surjective k
    refine ⟨f.rangeRestrict (constantCoeff φ), ?_⟩
    change residue _ (f (constantCoeff φ)) = residue _ φ
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_powerSeries_iff, map_sub,
      hf, sub_self]
    exact zero_mem _

end PowerSeries

variable (p : ℕ) [hp : Fact p.Prime]

/-- The ring `R = C⟦X⟧` of Example 6.2. -/
abbrev RingR : Type :=
  (RingC p)⟦X⟧

/-- The residue field of `R` has characteristic `p`. -/
theorem ringChar_residueField : ringChar (ResidueField (RingR p)) = p := by
  refine CharP.ringChar_of_prime_eq_zero hp.out ?_
  rw [← map_natCast (residue (RingR p)), residue_eq_zero_iff, mem_maximalIdeal_powerSeries_iff,
    map_natCast, maximalIdeal_ringC]
  exact Ideal.mem_span_singleton_self _

/-- The maximal ideal of `C` is generated by the residue characteristic of `R`. -/
theorem maximalIdeal_ringC_eq_span_ringChar :
    maximalIdeal (RingC p) = Ideal.span {(ringChar (ResidueField (RingR p)) : RingC p)} := by
  rw [ringChar_residueField, maximalIdeal_ringC]

/-- **`C` is a coefficient ring of `R = C⟦X⟧`.** -/
theorem isCoefficientRing_range_C :
    IsCoefficientRing (PowerSeries.C : RingC p →+* RingR p).range :=
  isCoefficientRing_range (maximalIdeal_ringC_eq_span_ringChar p) _ fun _ ↦
    PowerSeries.constantCoeff_C _

/-- The substitution `t ↦ t + X`, a ring homomorphism `ℤ[t] → R`. -/
noncomputable def substPoly : ℤ[X] →+* RingR p :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (PowerSeries.C (t p) + PowerSeries.X)

/-- The constant coefficient of the substitution of a polynomial is its image in `C`. -/
theorem constantCoeff_substPoly (g : ℤ[X]) :
    PowerSeries.constantCoeff (substPoly p g) =
      algebraMap (Loc p) (RingC p) (algebraMap ℤ[X] (Loc p) g) := by
  have : PowerSeries.constantCoeff.comp (substPoly p) =
      (algebraMap (Loc p) (RingC p)).comp (algebraMap ℤ[X] (Loc p)) :=
    Polynomial.ringHom_ext (fun a ↦ by simp) (by simp [substPoly, t])
  exact RingHom.congr_fun this g

/-- The substitution sends the polynomials outside `(p)` to units of `R`. -/
theorem isUnit_substPoly (g : (primeIdeal p).primeCompl) : IsUnit (substPoly p g) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_substPoly]
  exact (IsLocalization.map_units (Loc p) g).map _

/-- The substitution `t ↦ t + X` extended to the localization `ℤ[t]_(p)`. -/
noncomputable def substLoc : Loc p →+* RingR p :=
  IsLocalization.lift (M := (primeIdeal p).primeCompl) (isUnit_substPoly p)

/-- The substitution on `ℤ[t]_(p)` extends the one on `ℤ[t]`. -/
theorem substLoc_algebraMap (g : ℤ[X]) :
    substLoc p (algebraMap ℤ[X] (Loc p) g) = substPoly p g :=
  IsLocalization.lift_eq _ _

/-- The constant coefficient of the substitution of an element of `ℤ[t]_(p)` is its image in
`C`. -/
theorem constantCoeff_substLoc (d : Loc p) :
    PowerSeries.constantCoeff (substLoc p d) = algebraMap (Loc p) (RingC p) d := by
  have : PowerSeries.constantCoeff.comp (substLoc p) = algebraMap (Loc p) (RingC p) :=
    IsLocalization.ringHom_ext (primeIdeal p).primeCompl <| RingHom.ext fun g ↦ by
      simp [substLoc_algebraMap, constantCoeff_substPoly]
  exact RingHom.congr_fun this d

/-- The substitution on `ℤ[t]_(p)` sends `𝔪 ^ n` into `𝔪_R ^ n`. -/
theorem pow_maximalIdeal_le_comap_substLoc (n : ℕ) :
    maximalIdeal (Loc p) ^ n ≤ (maximalIdeal (RingR p) ^ n).comap (substLoc p) := by
  refine (Ideal.pow_right_mono (fun d hd ↦ ?_) n).trans (Ideal.le_comap_pow _ n)
  rw [Ideal.mem_comap, mem_maximalIdeal_powerSeries_iff, constantCoeff_substLoc,
    AdicCompletion.maximalIdeal_eq_map]
  exact Ideal.mem_map_of_mem _ hd

/-- The maps `C → ℤ[t]_(p) / 𝔪 ^ n → R / 𝔪_R ^ n` induced by the substitution. -/
noncomputable def substFamily (n : ℕ) : RingC p →+* RingR p ⧸ maximalIdeal (RingR p) ^ n :=
  (Ideal.quotientMap _ (substLoc p) (pow_maximalIdeal_le_comap_substLoc p n)).comp
    (AdicCompletion.evalₐ (maximalIdeal (Loc p)) n).toRingHom

/-- The maps `C → R / 𝔪_R ^ n` are compatible. -/
theorem factorPow_comp_substFamily {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal (RingR p)) hle).comp (substFamily p n) =
      substFamily p m := by
  ext x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  simp only [substFamily, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
  rw [← Ideal.quotientMap_mk (I := maximalIdeal (RingR p) ^ m)
      (H := pow_maximalIdeal_le_comap_substLoc p m), AdicCompletion.Ideal.mk_eq_mk _ hle,
    Ideal.quotientMap_mk]

/-- **The ring homomorphism `σ : C → R`**, which extends the substitution `t ↦ t + X` from
`ℤ[t]_(p)` to its completion `C`, as `R` is complete. -/
noncomputable def sigma : RingC p →+* RingR p :=
  IsAdicComplete.liftRingHom (maximalIdeal (RingR p)) (substFamily p)
    fun hle ↦ factorPow_comp_substFamily p hle

/-- `σ` extends the substitution on `ℤ[t]_(p)`. -/
theorem sigma_algebraMap (d : Loc p) :
    sigma p (algebraMap (Loc p) (RingC p) d) = substLoc p d := by
  refine congrFun (IsHausdorff.funext' (maximalIdeal (RingR p))
    (f := fun d ↦ sigma p (algebraMap (Loc p) (RingC p) d)) (g := substLoc p)
    fun n d ↦ ?_) d
  simp [sigma, substFamily, Ideal.Quotient.algebraMap_eq]

/-- **`σ(t) = t + X`.** -/
theorem sigma_t : sigma p (t p) = PowerSeries.C (t p) + PowerSeries.X := by
  have : sigma p (t p) = substPoly p Polynomial.X := by
    rw [← substLoc_algebraMap, ← sigma_algebraMap]
    rfl
  rw [this, substPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- `σ` is a section of the constant coefficient map `R → C`. -/
theorem constantCoeff_sigma (x : RingC p) : PowerSeries.constantCoeff (sigma p x) = x := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨d, hd⟩ :=
    Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal (Loc p)) n x)
  -- `σ(x)` is congruent to the substitution of `d` modulo `𝔪_R ^ n`, ...
  have h1 : sigma p x - substLoc p d ∈ maximalIdeal (RingR p) ^ n := by
    rw [← Ideal.Quotient.eq, sigma, IsAdicComplete.mk_liftRingHom]
    simp [substFamily, ← hd]
  -- ... so its constant coefficient is congruent to `d` modulo `𝔪_C ^ n`, ...
  have h2 : PowerSeries.constantCoeff (sigma p x) - algebraMap (Loc p) (RingC p) d ∈
      maximalIdeal (RingC p) ^ n := by
    have := Ideal.le_comap_pow PowerSeries.constantCoeff n
      (Ideal.pow_right_mono maximalIdeal_powerSeries_eq_comap.le n h1)
    simpa [constantCoeff_substLoc] using this
  -- ... and `𝔪_C ^ n` is in the kernel of `C → ℤ[t]_(p) / 𝔪 ^ n`.
  have h3 : maximalIdeal (RingC p) ^ n ≤
      RingHom.ker (AdicCompletion.evalₐ (maximalIdeal (Loc p)) n) := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro y hy
    simp [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hy]
  have h4 := h3 h2
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h4
  rw [h4, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hd]

/-- `σ` is injective. -/
theorem sigma_injective : Function.Injective (sigma p) :=
  Function.LeftInverse.injective (constantCoeff_sigma p)

/-- **`σ` induces the identity of `𝔽_p(t)`**: `σ(c)` has the residue of `c` in `R`, whose
residue field the coefficient ring `C` identifies with its own, `𝔽_p(t)`. -/
theorem residue_sigma (c : RingC p) :
    residue (RingR p) (sigma p c) = residue (RingR p) (PowerSeries.C c) := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_powerSeries_iff, map_sub,
    constantCoeff_sigma, PowerSeries.constantCoeff_C, sub_self]
  exact zero_mem _

/-- **`σ(C)` is a coefficient ring of `R`.** -/
theorem isCoefficientRing_range_sigma : IsCoefficientRing (sigma p).range :=
  isCoefficientRing_range (maximalIdeal_ringC_eq_span_ringChar p) _ (constantCoeff_sigma p)

/-- **`σ(C)` does not contain `t`**, as `X = (t + X) - t` is not in `σ(C) ∩ 𝔪 = pσ(C)`. -/
theorem C_t_notMem_range_sigma : PowerSeries.C (t p) ∉ (sigma p).range := by
  intro ht
  -- If `t ∈ σ(C)`, then `X = (t + X) - t = σ(t) - t` lies in `σ(C)`, ...
  have hX : PowerSeries.X ∈ (sigma p).range := by
    have : (PowerSeries.X : RingR p) = sigma p (t p) - PowerSeries.C (t p) := by
      rw [sigma_t]
      ring
    rw [this]
    exact sub_mem ⟨t p, rfl⟩ ht
  -- ... and in `𝔪`, so in `σ(C) ∩ 𝔪 = pσ(C)`: `X = v p` for some `v ∈ σ(C)`.
  have hXm : (⟨PowerSeries.X, hX⟩ : (sigma p).range) ∈
      (maximalIdeal (RingR p)).comap (sigma p).range.subtype := by
    rw [Ideal.mem_comap, mem_maximalIdeal_powerSeries_iff]
    simp
  rw [(isCoefficientRing_range_sigma p).comap_eq_span, ringChar_residueField,
    Ideal.mem_span_singleton'] at hXm
  obtain ⟨v, hv⟩ := hXm
  -- But `X` is not a multiple of `p` in `R`: comparing coefficients of `X`, the element `p` of
  -- the maximal ideal of `C` would be a unit.
  have h1 := congrArg (PowerSeries.coeff 1) (congrArg Subtype.val hv)
  simp only [Subring.coe_mul, Subring.coe_natCast, PowerSeries.coeff_one_X] at h1
  rw [← map_natCast PowerSeries.C, PowerSeries.coeff_mul_C] at h1
  have hp_mem : (p : RingC p) ∈ maximalIdeal (RingC p) := by
    rw [maximalIdeal_ringC]
    exact Ideal.mem_span_singleton_self _
  exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hp_mem) (IsUnit.of_mul_eq_one_right _ h1)

/-- `σ(C)` is *another* coefficient ring of `R`: unlike `C`, it does not contain `t`. -/
theorem range_sigma_ne_range_C :
    (sigma p).range ≠ (PowerSeries.C : RingC p →+* RingR p).range := fun h ↦
  C_t_notMem_range_sigma p (h ▸ ⟨t p, rfl⟩)

end TwoCoefficientRings

end CohenExamples
