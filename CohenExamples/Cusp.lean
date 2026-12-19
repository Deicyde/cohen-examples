/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.MvPowerSeries.Evaluation
public import CohenExamples.Basic

/-!
# A cusp

Example 3.3 of *The Cohen Structure Theorem*. Let `K` be a field, and let `R ⊆ K⟦t⟧` be the ring of
power series with no term of degree `1` (`cusp`).

* `isLocalRing`, `residueFieldEquiv`, `maximalIdeal_eq_span`, `mem_maximalIdeal_iff_le_order`: `R`
  is a local ring with residue field `K` and maximal ideal `𝔪 = (t ^ 2, t ^ 3)`, the set of series
  of order at least `2`.
* `mem_maximalIdeal_pow_iff`: for `j ≥ 1`, `𝔪 ^ j` is the set of series of order at least `2 * j`.
* `isAdicComplete`, `cotangentBasis`, `spanFinrank_maximalIdeal`: hence `R` is complete, the classes
  of `t ^ 2, t ^ 3` form a basis of `𝔪/𝔪²`, and Theorem 3.2 uses two variables.
* `isCoefficientField_range_algebraMap`, `phi`: the constants are a coefficient field, and by
  Theorem 2.1, evaluation at `t ^ 2` and `t ^ 3` is a surjection `φ : K⟦X, Y⟧ → R`.
* `cusp_mem_ker_phi`: `Y ^ 2 - X ^ 3 ∈ ker φ`.
* `eq_mul_add`: replacing `Y ^ 2` by `X ^ 3` in every monomial, as often as possible, changes a
  series by `(Y ^ 2 - X ^ 3) G`, so every series is congruent modulo `Y ^ 2 - X ^ 3` to some
  `F₀(X) + Y F₁(X)`.
* `eq_zero_of_phi_eq_zero`: `φ` sends `F₀(X) + Y F₁(X)` to `F₀(t ^ 2) + t ^ 3 F₁(t ^ 2)`, which is
  zero only if `F₀ = F₁ = 0`.
* `ker_phi`, `equivQuotient`: `ker φ = (Y ^ 2 - X ^ 3)`, and `R ≅ K⟦X, Y⟧ ⧸ (Y ^ 2 - X ^ 3)`.

Lean writes `X` for the variable `t` of `K⟦t⟧`, and `X 0, X 1` for the variables `X, Y` of
`K⟦X, Y⟧`.
-/

@[expose] public section

namespace CohenExamples.Cusp

open IsLocalRing PowerSeries

section PowerSeries

/-- Two ring homomorphisms from `A⟦X⟧` to a `J`-adically separated ring that agree on constants
and on `X`, and send `X` into `J`, are equal: they agree on polynomials, and every series is a
polynomial plus a multiple of `X ^ n`. -/
theorem ringHom_ext_of_isHausdorff {A S : Type*} [CommRing A] [CommRing S] {J : Ideal S}
    [IsHausdorff J S] {ψ₁ ψ₂ : A⟦X⟧ →+* S} (hC : ∀ a, ψ₁ (C a) = ψ₂ (C a)) (hX : ψ₁ X = ψ₂ X)
    (hJ : ψ₁ X ∈ J) : ψ₁ = ψ₂ := by
  have hpoly : ∀ p : Polynomial A, ψ₁ p = ψ₂ p := fun p ↦ by
    have : ψ₁.comp Polynomial.coeToPowerSeries.ringHom =
        ψ₂.comp Polynomial.coeToPowerSeries.ringHom :=
      Polynomial.ringHom_ext (fun a ↦ by simpa using hC a) (by simpa using hX)
    simpa using RingHom.congr_fun this p
  ext f
  refine sub_eq_zero.mp (IsHausdorff.haus ‹_› _ fun n ↦ ?_)
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨g, p, rfl⟩ : ∃ (g : A⟦X⟧) (p : Polynomial A), f = X ^ n * g + (p : A⟦X⟧) :=
    ⟨_, _, eq_X_pow_mul_shift_add_trunc n f⟩
  rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hpoly, ← hX, add_sub_add_right_eq_sub,
    ← mul_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hJ n)

end PowerSeries

variable (K : Type*) [Field K]

/-- The coefficient of degree `1` of a product. -/
theorem coeff_one_mul' (f g : K⟦X⟧) :
    coeff 1 (f * g) = constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

/-- **The ring `R ⊆ K⟦t⟧` of power series with no term of degree `1`.** -/
def cusp : Subalgebra K K⟦X⟧ where
  carrier := {f | coeff 1 f = 0}
  mul_mem' {f g} (hf : coeff 1 f = 0) (hg : coeff 1 g = 0) := show coeff 1 (f * g) = 0 by
    rw [coeff_one_mul', hf, hg, mul_zero, zero_mul, add_zero]
  add_mem' {f g} (hf : coeff 1 f = 0) (hg : coeff 1 g = 0) := show coeff 1 (f + g) = 0 by
    rw [map_add, hf, hg, add_zero]
  algebraMap_mem' c := by simp

theorem mem_cusp {f : K⟦X⟧} : f ∈ cusp K ↔ coeff 1 f = 0 := Iff.rfl

/-- The element `t ^ 2` of `R`. -/
noncomputable def tsq : cusp K := ⟨X ^ 2, by simp [mem_cusp, coeff_X_pow]⟩

/-- The element `t ^ 3` of `R`. -/
noncomputable def tcube : cusp K := ⟨X ^ 3, by simp [mem_cusp, coeff_X_pow]⟩

/-! ### The local ring `R` -/

/-- A series in `R` with nonzero constant term is a unit of `R`: its inverse in `K⟦t⟧` has no term
of degree `1`. -/
theorem isUnit_of_constantCoeff_ne_zero {f : cusp K} (hf : constantCoeff (f : K⟦X⟧) ≠ 0) :
    IsUnit f := by
  have h1 : (f : K⟦X⟧) * (f : K⟦X⟧)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hf
  have hinv : (f : K⟦X⟧)⁻¹ ∈ cusp K := by
    have h := congrArg (coeff 1) h1
    have hf1 : coeff 1 (f : K⟦X⟧) = 0 := f.2
    rw [coeff_one_mul', hf1, zero_mul, add_zero, coeff_one, ite_eq_right one_ne_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hf
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext h1)

/-- **`R` is a local ring.** Either `f` or `1 - f` has nonzero constant term. -/
instance isLocalRing : IsLocalRing (cusp K) :=
  .of_isUnit_or_isUnit_one_sub_self fun f ↦ by
    by_cases hf : constantCoeff (f : K⟦X⟧) = 0
    · exact .inr (isUnit_of_constantCoeff_ne_zero K (by simp [hf]))
    · exact .inl (isUnit_of_constantCoeff_ne_zero K hf)

/-- The maximal ideal of `R` is the set of series with no constant term. -/
theorem mem_maximalIdeal_iff {f : cusp K} :
    f ∈ maximalIdeal (cusp K) ↔ constantCoeff (f : K⟦X⟧) = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun hf ↦ by_contra fun h ↦ hf (isUnit_of_constantCoeff_ne_zero K h), fun hf hu ↦ ?_⟩
  have := hu.map ((constantCoeff : K⟦X⟧ →+* K).comp (cusp K).val.toRingHom)
  simp [hf] at this

theorem tsq_mem : tsq K ∈ maximalIdeal (cusp K) := by
  rw [mem_maximalIdeal_iff]
  simp [tsq]

theorem tcube_mem : tcube K ∈ maximalIdeal (cusp K) := by
  rw [mem_maximalIdeal_iff]
  simp [tcube]

/-- `f - f(0)` lies in the maximal ideal. -/
theorem sub_algebraMap_mem (f : cusp K) :
    f - algebraMap K (cusp K) (constantCoeff (f : K⟦X⟧)) ∈ maximalIdeal (cusp K) := by
  rw [mem_maximalIdeal_iff]
  simp

/-- The residue of `f` is the residue of its constant term. -/
theorem residue_algebraMap_constantCoeff (f : cusp K) :
    residue (cusp K) (algebraMap K (cusp K) (constantCoeff (f : K⟦X⟧))) = residue (cusp K) f :=
  Ideal.Quotient.eq.mpr (by rw [← neg_sub]; exact neg_mem (sub_algebraMap_mem K f))

/-- **The residue field of `R` is `K`.** -/
noncomputable def residueFieldEquiv : K ≃ₐ[K] ResidueField (cusp K) :=
  AlgEquiv.ofBijective (Algebra.ofId K _) ⟨(algebraMap K _).injective, fun y ↦ by
    obtain ⟨f, rfl⟩ := residue_surjective y
    exact ⟨_, residue_algebraMap_constantCoeff K f⟩⟩

/-- **Every series of order at least `2` in `R` is `t ^ 2 u + t ^ 3 v` with `u, v ∈ R`.** Take
`v = f₃` and `u = f₂ + f₄ t ^ 2 + f₅ t ^ 3 + ⋯`. -/
theorem exists_eq_mul_tsq_add {f : cusp K} (hf : f ∈ maximalIdeal (cusp K)) :
    ∃ u v : cusp K, u * tsq K + v * tcube K = f := by
  have h0 : coeff 0 (f : K⟦X⟧) = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using (mem_maximalIdeal_iff K).mp hf
  have h1 : coeff 1 (f : K⟦X⟧) = 0 := f.2
  refine ⟨⟨mk fun n ↦ if n = 1 then 0 else coeff (n + 2) (f : K⟦X⟧), by simp [mem_cusp]⟩,
    algebraMap K _ (coeff 3 (f : K⟦X⟧)), Subtype.ext (ext fun n ↦ ?_)⟩
  rcases n with _ | _ | _ | _ | n <;> simp [tsq, tcube, coeff_mul_X_pow', h0, h1]

/-- **The maximal ideal of `R` is `(t ^ 2, t ^ 3)`.** -/
theorem maximalIdeal_eq_span : maximalIdeal (cusp K) = Ideal.span {tsq K, tcube K} := by
  refine le_antisymm (fun f hf ↦ Ideal.mem_span_pair.mpr (exists_eq_mul_tsq_add K hf)) ?_
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨tsq_mem K, tcube_mem K⟩

/-! ### The powers of the maximal ideal -/

/-- A series in the maximal ideal of `R` is divisible by `t ^ 2`. -/
theorem X_sq_dvd {f : cusp K} (hf : f ∈ maximalIdeal (cusp K)) : (X : K⟦X⟧) ^ 2 ∣ f := by
  rw [X_pow_dvd_iff]
  intro m hm
  interval_cases m
  · simpa [coeff_zero_eq_constantCoeff_apply] using (mem_maximalIdeal_iff K).mp hf
  · exact f.2

/-- A series in `𝔪 ^ j` is divisible by `t ^ (2 * j)`. -/
theorem X_pow_dvd_of_mem_pow (j : ℕ) {f : cusp K} (hf : f ∈ maximalIdeal (cusp K) ^ j) :
    (X : K⟦X⟧) ^ (2 * j) ∣ f := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [Subalgebra.coe_mul, mul_add, mul_one, pow_add]
      exact mul_dvd_mul (ih ha) (X_sq_dvd K hb)
    · rw [Subalgebra.coe_add]
      exact dvd_add ha hb

/-- A series in `R` divisible by `t ^ (2 * (i + 1))` lies in `𝔪 ^ (i + 1)`: it is `(t ^ 2) ^ i g`
with `g` of order at least `2`. -/
theorem mem_pow_of_X_pow_dvd {i : ℕ} {f : cusp K} (hf : (X : K⟦X⟧) ^ (2 * (i + 1)) ∣ f) :
    f ∈ maximalIdeal (cusp K) ^ (i + 1) := by
  obtain ⟨h, hh⟩ := hf
  let g : cusp K := ⟨X ^ 2 * h, by simp [mem_cusp, coeff_X_pow_mul']⟩
  have hg : g ∈ maximalIdeal (cusp K) := by
    rw [mem_maximalIdeal_iff]
    simp [g]
  have hfg : f = tsq K ^ i * g := Subtype.ext (by simp [g, tsq, hh]; ring)
  rw [hfg, pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (tsq_mem K) i) hg

/-- **For `j ≥ 1`, the power `𝔪 ^ j` is the set of series of order at least `2 * j`.** -/
theorem mem_maximalIdeal_pow_iff {j : ℕ} (hj : 1 ≤ j) {f : cusp K} :
    f ∈ maximalIdeal (cusp K) ^ j ↔ ((2 * j : ℕ) : ℕ∞) ≤ (f : K⟦X⟧).order := by
  rw [nat_le_order_iff, ← X_pow_dvd_iff]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact ⟨X_pow_dvd_of_mem_pow K _, mem_pow_of_X_pow_dvd K⟩

/-- **The maximal ideal of `R` is the set of series of order at least `2`.** -/
theorem mem_maximalIdeal_iff_le_order {f : cusp K} :
    f ∈ maximalIdeal (cusp K) ↔ 2 ≤ (f : K⟦X⟧).order := by
  simpa using mem_maximalIdeal_pow_iff K le_rfl (f := f)

/-- Elements congruent modulo `𝔪 ^ k` share their coefficients below degree `2 * k`. -/
theorem coeff_eq_of_sub_mem {x y : cusp K} {k i : ℕ} (hk : 1 ≤ k)
    (h : x - y ∈ maximalIdeal (cusp K) ^ k) (hi : i < 2 * k) :
    coeff i (x : K⟦X⟧) = coeff i (y : K⟦X⟧) := by
  rw [mem_maximalIdeal_pow_iff K hk, nat_le_order_iff] at h
  simpa [sub_eq_zero] using h i hi

theorem sModEq_iff {x y : cusp K} {n : ℕ} :
    x ≡ y [SMOD (maximalIdeal (cusp K) ^ n • ⊤ : Submodule (cusp K) (cusp K))] ↔
      x - y ∈ maximalIdeal (cusp K) ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

/-- **`R` is complete**: the `𝔪`-adic topology on `R` is the `t`-adic one, and a Cauchy sequence
converges to the series whose coefficient of degree `i` is the eventual coefficient of degree `i`
of the sequence. -/
instance isAdicComplete : IsAdicComplete (maximalIdeal (cusp K)) (cusp K) where
  haus' x hx := Subtype.ext <| ext fun i ↦
    coeff_eq_of_sub_mem K (k := i + 1) (by omega) ((sModEq_iff K).mp (hx (i + 1))) (by omega)
  prec' f hf := by
    refine ⟨⟨mk fun i ↦ coeff i (f (i + 1) : K⟦X⟧), by rw [mem_cusp, coeff_mk]; exact (f 2).2⟩,
      fun n ↦ ?_⟩
    rw [sModEq_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [mem_maximalIdeal_pow_iff K hn, nat_le_order_iff]
    intro i hi
    have h1 := coeff_eq_of_sub_mem K (by omega) ((sModEq_iff K).mp (hf (min_le_left n (i + 1))))
      (i := i) (by omega)
    have h2 := coeff_eq_of_sub_mem K (by omega) ((sModEq_iff K).mp (hf (min_le_right n (i + 1))))
      (i := i) (by omega)
    simp [← h1, ← h2]

/-! ### The cotangent space -/

theorem smul_toCotangent (a : cusp K) (x : maximalIdeal (cusp K)) :
    residue (cusp K) a • (maximalIdeal (cusp K)).toCotangent x =
      (maximalIdeal (cusp K)).toCotangent (a • x) :=
  ((toCotangentSpace (cusp K)).map_smulₛₗ a x).symm

/-- The classes of `t ^ 2` and `t ^ 3` in `𝔪/𝔪²`. -/
noncomputable def cotangentClasses : Fin 2 → CotangentSpace (cusp K) :=
  ![(maximalIdeal (cusp K)).toCotangent ⟨tsq K, tsq_mem K⟩,
    (maximalIdeal (cusp K)).toCotangent ⟨tcube K, tcube_mem K⟩]

/-- The classes of `t ^ 2` and `t ^ 3` are linearly independent: if `a t ^ 2 + b t ^ 3` has order at
least `4`, then `a` and `b` have no constant term. -/
theorem linearIndependent_cotangentClasses :
    LinearIndependent (ResidueField (cusp K)) (cotangentClasses K) := by
  rw [cotangentClasses, LinearIndependent.pair_iff]
  intro s t hst
  obtain ⟨a, rfl⟩ := residue_surjective s
  obtain ⟨b, rfl⟩ := residue_surjective t
  rw [smul_toCotangent, smul_toCotangent, ← map_add, Ideal.toCotangent_eq_zero,
    mem_maximalIdeal_pow_iff K one_le_two, nat_le_order_iff] at hst
  have ha1 : coeff 1 (a : K⟦X⟧) = 0 := a.2
  -- the coefficients of degree `2` and `3` of `a t ^ 2 + b t ^ 3` are `a(0)` and `a(1) + b(0)`
  have h2 : constantCoeff (a : K⟦X⟧) = 0 := by
    simpa [tsq, tcube, coeff_mul_X_pow', coeff_zero_eq_constantCoeff_apply] using
      hst 2 (by norm_num)
  have h3 : constantCoeff (b : K⟦X⟧) = 0 := by
    simpa [tsq, tcube, coeff_mul_X_pow', ha1, coeff_zero_eq_constantCoeff_apply] using
      hst 3 (by norm_num)
  rw [residue_eq_zero_iff, residue_eq_zero_iff, mem_maximalIdeal_iff, mem_maximalIdeal_iff]
  exact ⟨h2, h3⟩

/-- The classes of `t ^ 2` and `t ^ 3` span `𝔪/𝔪²`, since `t ^ 2` and `t ^ 3` generate `𝔪`. -/
theorem span_cotangentClasses :
    ⊤ ≤ Submodule.span (ResidueField (cusp K)) (Set.range (cotangentClasses K)) := by
  rintro z -
  obtain ⟨⟨f, hf⟩, rfl⟩ := (maximalIdeal (cusp K)).toCotangent_surjective z
  obtain ⟨u, v, huv⟩ := exists_eq_mul_tsq_add K hf
  have : (⟨f, hf⟩ : maximalIdeal (cusp K)) = u • ⟨tsq K, tsq_mem K⟩ + v • ⟨tcube K, tcube_mem K⟩ :=
    Subtype.ext (by simp [← huv])
  rw [this, map_add, ← smul_toCotangent, ← smul_toCotangent]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- **The classes of `t ^ 2` and `t ^ 3` form a basis of `𝔪/𝔪²`.** -/
noncomputable def cotangentBasis :
    Module.Basis (Fin 2) (ResidueField (cusp K)) (CotangentSpace (cusp K)) :=
  .mk (linearIndependent_cotangentClasses K) (span_cotangentClasses K)

theorem finrank_cotangentSpace :
    Module.finrank (ResidueField (cusp K)) (CotangentSpace (cusp K)) = 2 := by
  rw [Module.finrank_eq_card_basis (cotangentBasis K), Fintype.card_fin]

/-- **Theorem 3.2 uses two variables**: by Nakayama's lemma, the minimal number of generators of
`𝔪` is the dimension of `𝔪/𝔪²`. -/
theorem spanFinrank_maximalIdeal : (maximalIdeal (cusp K)).spanFinrank = 2 := by
  have hfg : (maximalIdeal (cusp K)).FG := by
    rw [maximalIdeal_eq_span]
    exact Submodule.fg_span (Set.toFinite _)
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg hfg, finrank_cotangentSpace]

/-! ### The presentation -/

/-- **The constants are a coefficient field of `R`.** -/
theorem isCoefficientField_range_algebraMap :
    IsCoefficientField (algebraMap K (cusp K)).range := by
  refine ⟨?_, fun y ↦ ?_⟩
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
    have hab : algebraMap K (cusp K) a - algebraMap K (cusp K) b ∈ maximalIdeal (cusp K) :=
      Ideal.Quotient.eq.mp h
    rw [mem_maximalIdeal_iff] at hab
    simp only [map_sub, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, algebraMap_eq,
      constantCoeff_C, sub_eq_zero] at hab
    rw [hab]
  · obtain ⟨f, rfl⟩ := residue_surjective y
    exact ⟨⟨_, _, rfl⟩, residue_algebraMap_constantCoeff K f⟩

/-- The images `t ^ 2, t ^ 3` of the variables `X, Y`. -/
noncomputable def gens : Fin 2 → cusp K := ![tsq K, tcube K]

theorem span_range_gens : Ideal.span (Set.range (gens K)) = maximalIdeal (cusp K) := by
  rw [maximalIdeal_eq_span, gens, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, Set.singleton_union]

/-- **Theorem 2.1: evaluation at `t ^ 2` and `t ^ 3` is a surjection `K⟦X, Y⟧ → R`**, since the
constants are a coefficient field and `t ^ 2, t ^ 3` generate `𝔪`. -/
theorem exists_phi : ∃ φ : MvPowerSeries (Fin 2) K →+* cusp K, Function.Surjective φ ∧
    φ.comp MvPowerSeries.C = algebraMap K (cusp K) ∧ ∀ i, φ (MvPowerSeries.X i) = gens K i :=
  MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete (algebraMap K (cusp K))
    (fun y ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨_, residue_algebraMap_constantCoeff K f⟩)
    (gens K) (span_range_gens K)

/-- The surjection `φ : K⟦X, Y⟧ → R` of Theorem 2.1, the evaluation at `t ^ 2` and `t ^ 3`. -/
noncomputable def phi : MvPowerSeries (Fin 2) K →+* cusp K := (exists_phi K).choose

theorem phi_surjective : Function.Surjective (phi K) := (exists_phi K).choose_spec.1

theorem phi_C (a : K) : phi K (MvPowerSeries.C a) = algebraMap K (cusp K) a :=
  RingHom.congr_fun (exists_phi K).choose_spec.2.1 a

theorem phi_X (i : Fin 2) : phi K (MvPowerSeries.X i) = gens K i :=
  (exists_phi K).choose_spec.2.2 i

/-- **`Y ^ 2 - X ^ 3 ∈ ker φ`**, as `(t ^ 3) ^ 2 = (t ^ 2) ^ 3`. -/
theorem cusp_mem_ker_phi :
    MvPowerSeries.X 1 ^ 2 - MvPowerSeries.X 0 ^ 3 ∈ RingHom.ker (phi K) := by
  rw [RingHom.mem_ker, map_sub, map_pow, map_pow, phi_X, phi_X]
  refine Subtype.ext ?_
  simp only [gens, Matrix.cons_val_one, Matrix.cons_val_zero, tsq, tcube, Subalgebra.coe_sub,
    SubmonoidClass.coe_pow, ZeroMemClass.coe_zero]
  ring

/-! ### The kernel of `φ` -/

/-- The series `F(X)` of `K⟦X, Y⟧` for a series `F` in one variable. -/
noncomputable def toX : K⟦X⟧ →ₐ[K] MvPowerSeries (Fin 2) K :=
  substAlgHom (HasSubst.X (0 : Fin 2))

/-- The element `F(t ^ 2)` of `R` for a series `F` in one variable: it has only even powers of
`t`. -/
noncomputable def evalSq : K⟦X⟧ →ₐ[K] cusp K :=
  (expand 2 two_ne_zero).codRestrict (cusp K) fun f ↦
    coeff_expand_of_not_dvd 2 two_ne_zero f (by norm_num)

theorem toX_C (a : K) : toX K (C a) = MvPowerSeries.C a := by
  have h := (toX K).commutes a
  rwa [algebraMap_eq, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at h

theorem toX_X : toX K X = MvPowerSeries.X 0 := substAlgHom_X _

theorem evalSq_coe (f : K⟦X⟧) : (evalSq K f : K⟦X⟧) = expand 2 two_ne_zero f := rfl

theorem evalSq_C (a : K) : evalSq K (C a) = algebraMap K (cusp K) a := (evalSq K).commutes a

theorem evalSq_X : evalSq K X = tsq K := Subtype.ext (expand_X 2 two_ne_zero)

/-- `φ(F(X)) = F(t ^ 2)`: both sides are ring homomorphisms in `F` that agree on constants and on
the variable, which they send to `t ^ 2 ∈ 𝔪`. -/
theorem phi_toX (f : K⟦X⟧) : phi K (toX K f) = evalSq K f := by
  have h := ringHom_ext_of_isHausdorff (J := maximalIdeal (cusp K))
    (ψ₁ := (phi K).comp (toX K).toRingHom) (ψ₂ := (evalSq K).toRingHom)
    (fun a ↦ by simp [toX_C, phi_C, evalSq_C]) (by simp [toX_X, phi_X, gens, evalSq_X])
    (by simpa [toX_X, phi_X, gens] using tsq_mem K)
  exact RingHom.congr_fun h f

/-- **`φ` sends `F₀(X) + Y F₁(X)` to `F₀(t ^ 2) + t ^ 3 F₁(t ^ 2)`, which is zero only if
`F₀ = F₁ = 0`**, as the two terms involve even and odd powers of `t`. -/
theorem eq_zero_of_phi_eq_zero {f₀ f₁ : K⟦X⟧}
    (h : phi K (toX K f₀ + MvPowerSeries.X 1 * toX K f₁) = 0) : f₀ = 0 ∧ f₁ = 0 := by
  rw [map_add, map_mul, phi_toX, phi_toX, phi_X] at h
  have h' : expand 2 two_ne_zero f₀ + X ^ 3 * expand 2 two_ne_zero f₁ = 0 := by
    simpa [evalSq_coe, gens, tcube] using congrArg Subtype.val h
  refine ⟨ext fun i ↦ ?_, ext fun i ↦ ?_⟩
  · have := congrArg (coeff (2 * i)) h'
    rw [map_add, coeff_expand_mul, coeff_X_pow_mul', map_zero] at this
    split_ifs at this with hi
    · rwa [coeff_expand_of_not_dvd 2 two_ne_zero f₁ (by omega), add_zero] at this
    · simpa using this
  · have := congrArg (coeff (2 * i + 3)) h'
    rw [map_add, coeff_expand_of_not_dvd 2 two_ne_zero f₀ (by omega), coeff_X_pow_mul',
      ite_eq_left (by omega), show 2 * i + 3 - 3 = 2 * i by omega, coeff_expand_mul, zero_add,
      map_zero] at this
    simpa using this

/-- The exponent of the monomial `X ^ a Y ^ b`. -/
noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
theorem mon_apply_zero (a b : ℕ) : mon a b 0 = a := by simp [mon]

@[simp]
theorem mon_apply_one (a b : ℕ) : mon a b 1 = b := by simp [mon]

theorem eq_mon (e : Fin 2 →₀ ℕ) : e = mon (e 0) (e 1) := by
  ext i
  fin_cases i <;> simp

theorem coeff_X_zero_pow_mul (j a b : ℕ) (G : MvPowerSeries (Fin 2) K) :
    MvPowerSeries.coeff (mon a b) (MvPowerSeries.X 0 ^ j * G) =
      if j ≤ a then MvPowerSeries.coeff (mon (a - j) b) G else 0 := by
  have : mon a b - Finsupp.single 0 j = mon (a - j) b := by
    ext i
    fin_cases i <;> simp [mon]
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul, this]
  simp only [Finsupp.single_le_iff, mon_apply_zero]

theorem coeff_X_one_pow_mul (j a b : ℕ) (G : MvPowerSeries (Fin 2) K) :
    MvPowerSeries.coeff (mon a b) (MvPowerSeries.X 1 ^ j * G) =
      if j ≤ b then MvPowerSeries.coeff (mon a (b - j)) G else 0 := by
  have : mon a b - Finsupp.single 1 j = mon a (b - j) := by
    ext i
    fin_cases i <;> simp [mon]
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul, this]
  simp only [Finsupp.single_le_iff, mon_apply_one]

theorem coeff_toX (f : K⟦X⟧) (a b : ℕ) :
    MvPowerSeries.coeff (mon a b) (toX K f) = if b = 0 then coeff a f else 0 := by
  rw [toX, coe_substAlgHom, coeff_subst_single, mon_apply_zero]
  simp [mon]

/-- The sum `∑_{k ≤ a/3} c_{a - 3k, b + 2k}` of the coefficients of `F` at the monomials
`X ^ (a - 3k) Y ^ (b + 2k)`, which become `X ^ a Y ^ b` when `Y ^ 2` is replaced by `X ^ 3` `k`
times. -/
noncomputable def reduced (F : MvPowerSeries (Fin 2) K) (a b : ℕ) : K :=
  ∑ k ∈ Finset.range (a / 3 + 1), MvPowerSeries.coeff (mon (a - 3 * k) (b + 2 * k)) F

theorem reduced_eq (F : MvPowerSeries (Fin 2) K) (a b : ℕ) :
    reduced K F a b =
      MvPowerSeries.coeff (mon a b) F + if 3 ≤ a then reduced K F (a - 3) (b + 2) else 0 := by
  unfold reduced
  split_ifs with ha
  · rw [Finset.sum_range_succ', show (a - 3) / 3 + 1 = a / 3 by omega, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show a - 3 * (k + 1) = a - 3 - 3 * k by omega,
      show b + 2 * (k + 1) = b + 2 + 2 * k by omega]
  · rw [show a / 3 = 0 by omega]
    simp

/-- The quotient `G` of the division by `Y ^ 2 - X ^ 3`. Its coefficient at `X ^ a Y ^ b` is a
finite sum, because a monomial of degree `j` contributes to `G` only in degrees `≥ j - 2`. -/
noncomputable def quo (F : MvPowerSeries (Fin 2) K) : MvPowerSeries (Fin 2) K :=
  fun e ↦ reduced K F (e 0) (e 1 + 2)

theorem coeff_quo (F : MvPowerSeries (Fin 2) K) (a b : ℕ) :
    MvPowerSeries.coeff (mon a b) (quo K F) = reduced K F a (b + 2) := by
  change reduced K F (mon a b 0) (mon a b 1 + 2) = _
  simp

/-- The remainders `F₀` (`r = 0`) and `F₁` (`r = 1`) of the division by `Y ^ 2 - X ^ 3`. -/
noncomputable def rem (F : MvPowerSeries (Fin 2) K) (r : ℕ) : K⟦X⟧ :=
  mk fun a ↦ reduced K F a r

/-- **Every series `F` is congruent modulo `Y ^ 2 - X ^ 3` to some `F₀(X) + Y F₁(X)`**: replacing
`Y ^ 2` by `X ^ 3` in every monomial, as often as possible, changes `F` by `(Y ^ 2 - X ^ 3) G`. -/
theorem eq_mul_add (F : MvPowerSeries (Fin 2) K) :
    F = (MvPowerSeries.X 1 ^ 2 - MvPowerSeries.X 0 ^ 3) * quo K F + toX K (rem K F 0) +
      MvPowerSeries.X 1 * toX K (rem K F 1) := by
  ext e
  obtain ⟨a, b, rfl⟩ : ∃ a b, e = mon a b := ⟨_, _, eq_mon e⟩
  have hY : MvPowerSeries.coeff (mon a b) (MvPowerSeries.X 1 * toX K (rem K F 1)) =
      if b = 1 then reduced K F a 1 else 0 := by
    rw [← pow_one (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K), coeff_X_one_pow_mul, coeff_toX]
    split_ifs <;> first | omega | simp [rem]
  rw [map_add, map_add, sub_mul, map_sub, coeff_X_one_pow_mul, coeff_X_zero_pow_mul, coeff_toX, hY,
    coeff_quo, coeff_quo, rem, coeff_mk]
  have hr := reduced_eq K F a b
  rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | hb
  · split_ifs at hr ⊢ <;> first | omega | contradiction | linear_combination -hr
  · split_ifs at hr ⊢ <;> first | omega | contradiction | linear_combination -hr
  · rw [Nat.sub_add_cancel hb]
    split_ifs at hr ⊢ <;> first | omega | linear_combination -hr

/-- **`ker φ = (Y ^ 2 - X ^ 3)`.** If `φ(F) = 0`, write `F = (Y ^ 2 - X ^ 3) G + F₀(X) + Y F₁(X)`;
then `φ(F₀(X) + Y F₁(X)) = 0`, so `F₀ = F₁ = 0`. -/
theorem ker_phi :
    RingHom.ker (phi K) = Ideal.span {MvPowerSeries.X 1 ^ 2 - MvPowerSeries.X 0 ^ 3} := by
  refine le_antisymm (fun F hF ↦ ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (cusp_mem_ker_phi K)))
  rw [RingHom.mem_ker] at hF
  have hdiv := eq_mul_add K F
  have hcusp := cusp_mem_ker_phi K
  rw [RingHom.mem_ker] at hcusp
  have h0 : phi K (toX K (rem K F 0) + MvPowerSeries.X 1 * toX K (rem K F 1)) = 0 := by
    rwa [hdiv, add_assoc, map_add, map_mul, hcusp, zero_mul, zero_add] at hF
  obtain ⟨h₀, h₁⟩ := eq_zero_of_phi_eq_zero K h0
  rw [hdiv, h₀, h₁, map_zero, mul_zero, add_zero, add_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- **`R ≅ K⟦X, Y⟧ ⧸ (Y ^ 2 - X ^ 3)`.** -/
noncomputable def equivQuotient :
    cusp K ≃+* MvPowerSeries (Fin 2) K ⧸
      Ideal.span {(MvPowerSeries.X 1 ^ 2 - MvPowerSeries.X 0 ^ 3 : MvPowerSeries (Fin 2) K)} :=
  (RingHom.quotientKerEquivOfSurjective (phi_surjective K)).symm.trans
    (Ideal.quotEquivOfEq (ker_phi K))

end CohenExamples.Cusp
