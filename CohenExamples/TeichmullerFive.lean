/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Teichmuller

/-!
# Teichmüller representatives in `ℤ₅` (Example 5.3)

This file proves Example 5.3 of *The Cohen Structure Theorem*, which computes the Teichmüller
representatives of the residues modulo `5` in the ring `ℤ₅ = ℤ_[5]` of `5`-adic integers.

For a prime `p`, the ring `ℤ_[p]` is complete for `I = (p)`, and `ℤ_[p] ⧸ I = 𝔽_p` is perfect with
`a ^ (1 / p) = a`. The Teichmüller representative `[a]` of `a ∈ 𝔽_p` (Proposition 5.2) is Mathlib's
`Perfection.teichmuller₀` applied to the compatible sequence `(a, a, a, …)` of `p`-th roots of `a`;
here it is `teichmullerRep p a`. The first section sets this up for every prime `p`, since
Example 5.8 uses it too. The second proves the sentences of Example 5.3, one declaration each:

* `quotient_five`: `B ⧸ I = 𝔽₅` and `a ^ (1 / 5) = a`;
* `tendsto_pow_five_pow`: `[a]` is the limit of `y ^ (5 ^ n)` for every integer `y` with residue
  `a`;
* `teichmullerRep_two_congr`: the sequence for `a = 2` begins `2`, `32`, `2 ^ 25`, so `[2]` is
  congruent to `2`, `7` and `57` modulo `5`, `25` and `125`;
* `teichmullerRep_two_sq`: `[4] = -1`, `[2] ^ 2 = [4] = -1`, `[2]` is the square root of `-1`
  congruent to `2` modulo `5`, and `57 ^ 2 = 3249 ≡ -1 (mod 125)`;
* `teichmullerRep_fourth_roots`: the representatives of the nonzero residues are the fourth roots
  of unity `1`, `[2]`, `-1`, `-[2]`;
* `teichmullerRep_not_additive`: `[1] + [1] = 2 ≠ [2]`, so `[·]` is not additive.
-/

@[expose] public section

open Filter Topology

namespace CohenExamples.TeichmullerFive

section General

variable (p : ℕ) [Fact p.Prime]

/-- The ring `ℤ_[p]` is complete for the ideal `(p)`, which is its maximal ideal. -/
instance isAdicComplete_span_p : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

/-- The isomorphism `ℤ_[p] ⧸ (p) ≃+* 𝔽_p` induced by the reduction map `PadicInt.toZMod`. -/
noncomputable def quotientEquiv : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])} ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (by rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p])).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))

/-- `quotientEquiv` sends the class of `z` to the residue of `z`. -/
@[simp]
theorem quotientEquiv_mk (z : ℤ_[p]) :
    quotientEquiv p (Ideal.Quotient.mk _ z) = PadicInt.toZMod z :=
  rfl

/-- The quotient `ℤ_[p] ⧸ (p)` has characteristic `p`. -/
instance charP_quotient : CharP (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) p :=
  charP_of_injective_ringHom (f := (quotientEquiv p).symm.toRingHom)
    (quotientEquiv p).symm.injective p

/-- The map sending `a ∈ 𝔽_p` to the element of the perfection of `ℤ_[p] ⧸ (p)` whose `p ^ n`-th
roots are all `a`: since `a ^ p = a`, the constant sequence `(a, a, a, …)` is compatible. -/
noncomputable def constPerfection :
    ZMod p →+* Perfection (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) p where
  toFun a := ⟨fun _ ↦ (quotientEquiv p).symm a, fun _ ↦ by rw [← map_pow, ZMod.pow_card]⟩
  map_one' := Perfection.ext fun _ ↦ map_one (quotientEquiv p).symm
  map_mul' a b := Perfection.ext fun _ ↦ map_mul (quotientEquiv p).symm a b
  map_zero' := Perfection.ext fun _ ↦ map_zero (quotientEquiv p).symm
  map_add' a b := Perfection.ext fun _ ↦ map_add (quotientEquiv p).symm a b

/-- Every `p ^ n`-th root of `constPerfection p a` is `a`. -/
@[simp]
theorem coeff_constPerfection (a : ZMod p) (n : ℕ) :
    Perfection.coeff _ p n (constPerfection p a) = (quotientEquiv p).symm a :=
  rfl

/-- The Teichmüller representative `[a] ∈ ℤ_[p]` of a residue `a ∈ 𝔽_p` (Proposition 5.2). It
is multiplicative, so it is a homomorphism of monoids with zero. -/
noncomputable def teichmullerRep : ZMod p →*₀ ℤ_[p] :=
  (Perfection.teichmuller₀ p (Ideal.span {(p : ℤ_[p])})).comp (constPerfection p)

/-- The residue of `[a]` is `a`. -/
@[simp]
theorem toZMod_teichmullerRep (a : ZMod p) : PadicInt.toZMod (teichmullerRep p a) = a := by
  rw [← quotientEquiv_mk, teichmullerRep, MonoidWithZeroHom.comp_apply,
    Perfection.mk_teichmuller₀]
  simp

/-- For an integer `y` with residue `a`, `[a] ≡ y ^ (p ^ n)` modulo `p ^ (n + 1)`. -/
theorem pow_dvd_teichmullerRep_sub (a : ZMod p) (y : ℤ) (hy : (y : ZMod p) = a) (n : ℕ) :
    (p : ℤ_[p]) ^ (n + 1) ∣ teichmullerRep p a - (y : ℤ_[p]) ^ p ^ n := by
  have h := Perfection.teichmuller₀_sModEq (x := constPerfection p a) (y := (y : ℤ_[p]))
    (n := n) ((quotientEquiv p).injective (by simp [hy]))
  rwa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h

/-- A sequence `f` of `p`-adic integers with `p ^ n ∣ f n - y` for every `n` tends to `y`. -/
theorem tendsto_of_pow_dvd_sub {f : ℕ → ℤ_[p]} {y : ℤ_[p]}
    (h : ∀ n, (p : ℤ_[p]) ^ n ∣ f n - y) : Tendsto f atTop (𝓝 y) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n)
    (fun n ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp))
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (Ideal.mem_span_singleton.2 (h n))

/-- `[a]` is the limit of `y ^ (p ^ n)` for every integer `y` with residue `a`. -/
theorem tendsto_pow_teichmullerRep (a : ZMod p) (y : ℤ) (hy : (y : ZMod p) = a) :
    Tendsto (fun n : ℕ ↦ (y : ℤ_[p]) ^ p ^ n) atTop (𝓝 (teichmullerRep p a)) :=
  tendsto_of_pow_dvd_sub p fun n ↦ dvd_sub_comm.1 <|
    (pow_dvd_pow _ n.le_succ).trans (pow_dvd_teichmullerRep_sub p a y hy n)

end General

section Five

/-- The number `5` is prime. -/
instance fact_prime_five : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_five⟩

/-- If `m ∣ x - c` and `c - d = m * k`, then `m ∣ x - d`. -/
theorem dvd_sub_of_dvd_sub {m x c d : ℤ_[5]} (k : ℤ_[5]) (h : m ∣ x - c) (hc : c - d = m * k) :
    m ∣ x - d := by
  have : x - d = (x - c) + m * k := by rw [← hc]; ring
  rw [this]
  exact dvd_add h (dvd_mul_right m k)

/-- `5 ∤ 4` in `ℤ_[5]`. -/
theorem not_five_dvd_four : ¬ (5 : ℤ_[5]) ∣ 4 := by
  have h := PadicInt.pow_p_dvd_int_iff (p := 5) 1 4
  norm_num at h
  exact h

/-- `25 ∤ 5` in `ℤ_[5]`. -/
theorem not_twentyFive_dvd_five : ¬ (25 : ℤ_[5]) ∣ 5 := by
  have h := PadicInt.pow_p_dvd_int_iff (p := 5) 2 5
  norm_num at h
  exact h

/-- **Example 5.3, sentence 1.** For `B = ℤ_[5]` and `I = (5)`, `B ⧸ I = 𝔽₅`; and `a ^ (1 / 5) = a`,
since the only `b ∈ 𝔽₅` with `b ^ 5 = a` is `a` itself. -/
theorem quotient_five :
    Nonempty (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5])} ≃+* ZMod 5) ∧
      ∀ a b : ZMod 5, b ^ 5 = a ↔ b = a :=
  ⟨⟨quotientEquiv 5⟩, fun _ b ↦ by rw [ZMod.pow_card]⟩

/-- **Example 5.3, sentence 2.** `[a]` is the limit of `y ^ (5 ^ n)` for every integer `y` with
residue `a`. -/
theorem tendsto_pow_five_pow (a : ZMod 5) (y : ℤ) (hy : (y : ZMod 5) = a) :
    Tendsto (fun n : ℕ ↦ (y : ℤ_[5]) ^ 5 ^ n) atTop (𝓝 (teichmullerRep 5 a)) :=
  tendsto_pow_teichmullerRep 5 a y hy

/-- **Example 5.3, sentence 3.** For `a = 2` the sequence begins `2`, `2 ^ 5 = 32`, `2 ^ 25`, so
`[2]` is congruent to `2`, `7` and `57` modulo `5`, `25` and `125`. -/
theorem teichmullerRep_two_congr :
    (2 : ℤ) ^ 5 = 32 ∧ (5 : ℤ_[5]) ∣ teichmullerRep 5 2 - 2 ∧
      (25 : ℤ_[5]) ∣ teichmullerRep 5 2 - 7 ∧ (125 : ℤ_[5]) ∣ teichmullerRep 5 2 - 57 := by
  -- `[2] ≡ 2 ^ (5 ^ n)` modulo `5 ^ (n + 1)`, for `n = 0, 1, 2`
  have h (n : ℕ) : (5 : ℤ_[5]) ^ (n + 1) ∣ teichmullerRep 5 2 - 2 ^ 5 ^ n := by
    simpa using pow_dvd_teichmullerRep_sub 5 2 2 (by simp) n
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num at h0 h1 h2
  refine ⟨by norm_num, h0, ?_, ?_⟩
  · -- `2 ^ 5 = 32 ≡ 7` modulo `25`
    exact dvd_sub_of_dvd_sub 1 h1 (by norm_num)
  · -- `2 ^ 25 = 33554432 ≡ 57` modulo `125`
    exact dvd_sub_of_dvd_sub 268435 h2 (by norm_num)

/-- **Example 5.3, sentence 4.** `[4] = lim (-1) ^ (5 ^ n) = -1`, so `[2] ^ 2 = [4] = -1`; the
representative `[2]` is the square root of `-1` in `ℤ_[5]` that is congruent to `2` modulo `5`; and
`57 ^ 2 = 3249 ≡ -1 (mod 125)`. -/
theorem teichmullerRep_two_sq :
    teichmullerRep 5 4 = -1 ∧ teichmullerRep 5 2 ^ 2 = teichmullerRep 5 4 ∧
      teichmullerRep 5 2 ^ 2 = -1 ∧
      (∀ z : ℤ_[5], z ^ 2 = -1 ∧ (5 : ℤ_[5]) ∣ z - 2 ↔ z = teichmullerRep 5 2) ∧
      (57 : ℤ) ^ 2 = 3249 ∧ 3249 ≡ -1 [ZMOD 125] := by
  -- `[4]` is the limit of `(-1) ^ (5 ^ n) = -1`, since `-1` has residue `4` and `5 ^ n` is odd
  have h4 : teichmullerRep 5 4 = -1 := by
    have h := tendsto_pow_five_pow 4 (-1) (by decide)
    have hc : (fun n : ℕ ↦ ((-1 : ℤ) : ℤ_[5]) ^ 5 ^ n) = fun _ ↦ -1 := by
      funext n
      push_cast
      exact Odd.neg_one_pow (Odd.pow (by decide))
    rw [hc] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  -- `[2] ^ 2 = [2 ^ 2] = [4]`
  have h24 : teichmullerRep 5 2 ^ 2 = teichmullerRep 5 4 := by
    rw [← map_pow]
    rfl
  refine ⟨h4, h24, h24.trans h4, fun z ↦ ⟨fun ⟨hz, h5⟩ ↦ ?_, ?_⟩, by norm_num, by decide⟩
  · -- `z ^ 2 = [2] ^ 2` gives `z = ± [2]`, and `-[2] ≢ 2` modulo `5`
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hz.trans (h24.trans h4).symm) with h | h
    · exact h
    · refine absurd ?_ not_five_dvd_four
      have h2 := teichmullerRep_two_congr.2.1
      rw [h] at h5
      have := dvd_add h2 h5
      rw [show teichmullerRep 5 2 - 2 + (-teichmullerRep 5 2 - 2) = -4 by ring] at this
      exact (dvd_neg).1 this
  · rintro rfl
    exact ⟨h24.trans h4, teichmullerRep_two_congr.2.1⟩

/-- **Example 5.3, sentence 5.** The representatives of the nonzero residues are the fourth roots of
unity `1 = [1]`, `[2]`, `-1 = [4]` and `-[2] = [3]`. -/
theorem teichmullerRep_fourth_roots :
    (teichmullerRep 5 1 = 1 ∧ teichmullerRep 5 3 = -teichmullerRep 5 2 ∧
      teichmullerRep 5 4 = -1) ∧
      teichmullerRep 5 '' {a | a ≠ 0} = {z | z ^ 4 = 1} ∧
      {z : ℤ_[5] | z ^ 4 = 1} = {1, teichmullerRep 5 2, -1, -teichmullerRep 5 2} := by
  obtain ⟨h4, -, h2, -⟩ := teichmullerRep_two_sq
  have h1 : teichmullerRep 5 1 = 1 := map_one _
  -- `[3] = [2 * 4] = [2] * [4] = -[2]`
  have h3 : teichmullerRep 5 3 = -teichmullerRep 5 2 := by
    rw [show (3 : ZMod 5) = 2 * 4 by decide, map_mul, h4, mul_neg_one]
  -- `z ^ 4 - 1 = (z - 1) (z + 1) (z - [2]) (z + [2])`, since `[2] ^ 2 = -1`
  have hroots : {z : ℤ_[5] | z ^ 4 = 1} = {1, teichmullerRep 5 2, -1, -teichmullerRep 5 2} := by
    ext z
    have hz : z ^ 4 - 1 =
        (z - 1) * (z + 1) * ((z - teichmullerRep 5 2) * (z + teichmullerRep 5 2)) := by
      linear_combination (z ^ 2 - 1) * h2
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← sub_eq_zero, hz]
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    tauto
  refine ⟨⟨h1, h3, h4⟩, ?_, hroots⟩
  rw [hroots]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    fin_cases a
    · exact absurd rfl ha
    · exact Or.inl h1
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨4, by decide, h4⟩
    · exact ⟨3, by decide, h3⟩

/-- **Example 5.3, sentence 6.** The map `[·]` is not additive, since `[1] + [1] = 2 ≠ [2]`. -/
theorem teichmullerRep_not_additive :
    teichmullerRep 5 1 + teichmullerRep 5 1 = 2 ∧ (2 : ℤ_[5]) ≠ teichmullerRep 5 2 ∧
      teichmullerRep 5 (1 + 1) ≠ teichmullerRep 5 1 + teichmullerRep 5 1 := by
  have h1 : teichmullerRep 5 1 + teichmullerRep 5 1 = 2 := by rw [map_one]; norm_num
  -- if `[2] = 2`, then `25 ∣ [2] - 7 = -5`
  have h2 : (2 : ℤ_[5]) ≠ teichmullerRep 5 2 := by
    intro h
    have h7 := teichmullerRep_two_congr.2.2.1
    rw [← h, show (2 : ℤ_[5]) - 7 = -5 by norm_num, dvd_neg] at h7
    exact not_twentyFive_dvd_five h7
  refine ⟨h1, h2, ?_⟩
  rw [h1, show (1 + 1 : ZMod 5) = 2 by decide]
  exact h2.symm

end Five

end CohenExamples.TeichmullerFive
