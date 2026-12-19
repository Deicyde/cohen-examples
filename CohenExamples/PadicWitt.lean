/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import CohenExamples.TeichmullerFive

/-!
# The `p`-adic integers as Witt vectors (Example 4.8)

This file proves Example 4.8 of *The Cohen Structure Theorem*, which recognizes `ℤ_[p]` as the
ring of Witt vectors `W(𝔽_p)` and compares Teichmüller expansions with digit expansions. The
Teichmüller representatives `[a]` are `teichmullerRep p a` from `CohenExamples.TeichmullerFive`.

* `complete_mem_nonZeroDivisors_quotient`: `ℤ_[p]` is complete for `(p)`, `p` is not a zero
  divisor in it, and `ℤ_[p] ⧸ p ℤ_[p] = 𝔽_p`. The next sentence of the example, `W(𝔽_p) ≅ ℤ_[p]`,
  is Mathlib's `WittVector.equiv`.
* `teichmullerRep_ne_digit`: for `p > 2`, every digit `d` with `2 ≤ d < p` has `[d] ≠ d`, so the
  Teichmüller expansion of `d` is not its digit expansion `d + 0 * p + 0 * p ^ 2 + ⋯`; in
  particular `[2] ≠ 2`.
* `two_teichmuller_expansion`: in `ℤ_[5]`, `2 - [2] ≡ -55 (mod 125)`, and the Teichmüller
  expansion of `2` begins `[2] + [4] * 5 + [3] * 5 ^ 2`: these are the only first three
  Teichmüller digits that agree with `2` modulo `5 ^ 3`.
-/

@[expose] public section

namespace CohenExamples.PadicWitt

open TeichmullerFive

section General

variable (p : ℕ) [Fact p.Prime]

/-- **Example 4.8, sentence 1.** The ring `ℤ_[p]` is complete for `(p)`, `p` is not a zero divisor
in it, and `ℤ_[p] ⧸ p ℤ_[p] = 𝔽_p`. -/
theorem complete_mem_nonZeroDivisors_quotient :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] ∧ (p : ℤ_[p]) ∈ nonZeroDivisors ℤ_[p] ∧
      Nonempty (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])} ≃+* ZMod p) :=
  ⟨inferInstance,
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero),
    ⟨quotientEquiv p⟩⟩

/-- For every natural number `d ≥ 2`, the Teichmüller representative of the residue of `d` is not
`d`: it satisfies `[d] ^ p = [d ^ p] = [d]`, while `d ^ p ≠ d`. -/
theorem teichmullerRep_natCast_ne (d : ℕ) (hd : 2 ≤ d) : teichmullerRep p d ≠ d := by
  intro h
  -- `[d] ^ p = [d ^ p] = [d]`, since `d ^ p = d` in `𝔽_p`
  have h1 : teichmullerRep p d ^ p = teichmullerRep p d := by rw [← map_pow, ZMod.pow_card]
  rw [h] at h1
  -- so `d ^ p = d` in `ℕ`, which fails since `d ≥ 2` and `p ≥ 2`
  have h2 : d ^ p = d := by exact_mod_cast h1
  have h3 : d ^ 1 < d ^ p := Nat.pow_lt_pow_right (by omega) (Fact.out : p.Prime).one_lt
  rw [pow_one] at h3
  omega

/-- **Example 4.8, sentence 3.** For `p > 2`, the Teichmüller expansion of a `p`-adic integer is
usually not its expansion in the digits `0, …, p - 1`: there are digits `d` with `2 ≤ d < p`, and
each of them has `[d] ≠ d`, so the Teichmüller expansion of `d` is not `d + 0 * p + 0 * p ^ 2 + ⋯`.
For instance `[2] ≠ 2`. -/
theorem teichmullerRep_ne_digit (hp : 2 < p) :
    (∃ d : ℕ, 2 ≤ d ∧ d < p) ∧ (∀ d : ℕ, 2 ≤ d → d < p → teichmullerRep p d ≠ d) ∧
      teichmullerRep p 2 ≠ 2 :=
  ⟨⟨2, le_rfl, hp⟩, fun d hd _ ↦ teichmullerRep_natCast_ne p d hd,
    by simpa using teichmullerRep_natCast_ne p 2 le_rfl⟩

end General

/-- `125 ∣ x` in `ℤ_[5]` exactly when `x` vanishes modulo `5 ^ 3`. -/
theorem dvd_iff_toZModPow_eq_zero (x : ℤ_[5]) :
    (125 : ℤ_[5]) ∣ x ↔ PadicInt.toZModPow 3 x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_num

/-- The residues of `[0], [1], [2], [3], [4]` modulo `5 ^ 3` are `0, 1, 57, -57, -1`. -/
theorem toZModPow_teichmullerRep (b : ZMod 5) :
    PadicInt.toZModPow 3 (teichmullerRep 5 b) = ![0, 1, 57, -57, -1] b := by
  obtain ⟨-, -, h57⟩ := teichmullerRep_two_congr.2
  obtain ⟨-, h3, h4⟩ := teichmullerRep_fourth_roots.1
  have h2 : PadicInt.toZModPow 3 (teichmullerRep 5 2) = 57 := by
    rw [← sub_eq_zero, ← map_ofNat (PadicInt.toZModPow 3) 57, ← map_sub,
      ← dvd_iff_toZModPow_eq_zero]
    exact h57
  obtain rfl | rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by
    revert b
    decide
  · rw [map_zero, map_zero]
    rfl
  · rw [map_one, map_one]
    rfl
  · rw [h2]
    rfl
  · rw [h3, map_neg, h2]
    rfl
  · rw [h4, map_neg, map_one]
    rfl

/-- **Example 4.8, sentence 4.** In `ℤ_[5]`, `2 - [2] ≡ -55 (mod 125)` by Example 4.3, and the
Teichmüller expansion of `2` begins `2 = [2] + [4] * 5 + [3] * 5 ^ 2 + ⋯`: this holds modulo
`5 ^ 3`, and `2, 4, 3` are the only residues `b₀, b₁, b₂` with
`2 ≡ [b₀] + [b₁] * 5 + [b₂] * 5 ^ 2` modulo `5 ^ 3`. -/
theorem two_teichmuller_expansion :
    (125 : ℤ_[5]) ∣ 2 - teichmullerRep 5 2 - -55 ∧
      (125 : ℤ_[5]) ∣
        2 - (teichmullerRep 5 2 + teichmullerRep 5 4 * 5 + teichmullerRep 5 3 * 5 ^ 2) ∧
      ∀ b₀ b₁ b₂ : ZMod 5, (125 : ℤ_[5]) ∣
        2 - (teichmullerRep 5 b₀ + teichmullerRep 5 b₁ * 5 + teichmullerRep 5 b₂ * 5 ^ 2) →
        b₀ = 2 ∧ b₁ = 4 ∧ b₂ = 3 := by
  -- reduce everything modulo `5 ^ 3`, where `[0], …, [4]` are `0, 1, 57, -57, -1`
  simp only [dvd_iff_toZModPow_eq_zero, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat,
    toZModPow_teichmullerRep]
  refine ⟨by decide, by decide, ?_⟩
  decide

end CohenExamples.PadicWitt
