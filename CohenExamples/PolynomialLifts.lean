/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Example 1.2: lifts from a polynomial algebra

Example 1.2 of *The Cohen Structure Theorem* says that a polynomial algebra `R[X_j : j ∈ J]` is
formally smooth over `R`; that statement is Mathlib's instance
`Algebra.instFormallySmoothMvPolynomial`. This file proves the rest of the example.

* `CohenExamples.PolynomialLifts.exists_lift`: "Indeed, given `f` as in 1.1, lift each `f(X_j)` to
  some `b_j ∈ B`. The `R`-algebra homomorphism `g` with `g(X_j) = b_j` lifts `f` …". The proof
  makes the two steps, and it uses no hypothesis on the ideal `I`.
* `CohenExamples.PolynomialLifts.lift_add`: "… each `b_j` may be changed by any element of `I`".
* `CohenExamples.PolynomialLifts.exists_lift_ne`: "the lift is far from unique": when `I ≠ 0` and
  there is a variable, two different lifts exist.
-/

@[expose] public section

namespace CohenExamples.PolynomialLifts

open MvPolynomial

variable {R B σ : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Every `R`-algebra homomorphism from a polynomial algebra to `B ⧸ I` lifts to `B`, for every
ideal `I` of `B`: lift each `f (X j)` to some `b j ∈ B`, and take the homomorphism with
`X j ↦ b j`. No hypothesis on `I` is needed. -/
theorem exists_lift (I : Ideal B) (f : MvPolynomial σ R →ₐ[R] B ⧸ I) :
    ∃ g : MvPolynomial σ R →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp g = f := by
  -- Lift each `f (X j)` to some `b j ∈ B`.
  choose b hb using fun j ↦ Ideal.Quotient.mk_surjective (I := I) (f (X j))
  -- The homomorphism `g` with `g (X j) = b j` lifts `f`: its composite with `B → B ⧸ I` agrees
  -- with `f` on every variable.
  refine ⟨aeval b, algHom_ext fun j ↦ ?_⟩
  simp [hb]

/-- Changing the value of a lift at each variable by an element of `I` gives another lift. -/
theorem lift_add {I : Ideal B} {f : MvPolynomial σ R →ₐ[R] B ⧸ I}
    {g : MvPolynomial σ R →ₐ[R] B} (hg : (Ideal.Quotient.mkₐ R I).comp g = f)
    (i : σ → B) (hi : ∀ j, i j ∈ I) :
    (Ideal.Quotient.mkₐ R I).comp (aeval fun j ↦ g (X j) + i j) = f := by
  subst hg
  refine algHom_ext fun j ↦ ?_
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hi j)]

/-- The lift is far from unique: if `I ≠ 0` and there is at least one variable, then `f` has two
different lifts. -/
theorem exists_lift_ne {I : Ideal B} (hI : I ≠ ⊥) [Nonempty σ]
    (f : MvPolynomial σ R →ₐ[R] B ⧸ I) :
    ∃ g g' : MvPolynomial σ R →ₐ[R] B, g ≠ g' ∧
      (Ideal.Quotient.mkₐ R I).comp g = f ∧ (Ideal.Quotient.mkₐ R I).comp g' = f := by
  classical
  obtain ⟨g, hg⟩ := exists_lift I f
  obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨j⟩ := ‹Nonempty σ›
  -- Change the value at `X j` by `a ∈ I`, and nothing else.
  let i : σ → B := fun k ↦ if k = j then a else 0
  have hi : ∀ k, i k ∈ I := fun k ↦ by
    by_cases hk : k = j <;> simp [i, hk, haI]
  refine ⟨g, aeval fun k ↦ g (X k) + i k, fun h ↦ ha ?_, hg, lift_add hg i hi⟩
  simpa [i] using congr(($h) (X j))

end CohenExamples.PolynomialLifts
