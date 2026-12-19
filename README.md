# The examples of *The Cohen Structure Theorem*, in Lean

Lean 4 proofs of the worked examples in the expository paper
*The Cohen Structure Theorem*
([annotated PDF](https://deicyde.github.io/cohen-structure-theorem/),
[source](https://github.com/Deicyde/cohen-structure-theorem)),
and of its Theorem 4.7, Corollary 4.8 and Theorem 4.10, which no library
that the paper links to states. In the annotated PDF, each sentence of an
example or of these three results links to the declaration here that proves
it.

The proofs use [Mathlib](https://github.com/leanprover-community/mathlib4) and
[TauCeti](https://github.com/TauCetiProject/TauCeti), at the commits that the
paper's other links use: TauCeti
[`37f5e9dc`](https://github.com/TauCetiProject/TauCeti/tree/37f5e9dce5ac83d2825198ac72d7f5d64eb26c85)
and the Mathlib commit that it pins.

| Example | Title | File |
| --- | --- | --- |
| 1.3 | Polynomial algebras | [`PolynomialLifts.lean`](CohenExamples/PolynomialLifts.lean) |
| 1.4 | Not formally smooth | [`NotFormallySmooth.lean`](CohenExamples/NotFormallySmooth.lean) |
| 1.9 | Lifts to the dual numbers | [`DualNumbers.lean`](CohenExamples/DualNumbers.lean) |
| 1.11 | Two coefficient fields | [`TwoCoefficientFields.lean`](CohenExamples/TwoCoefficientFields.lean) |
| 1.12 | Completeness is needed | [`NoCoefficientField.lean`](CohenExamples/NoCoefficientField.lean) |
| 1.13 | A coefficient field of the completion | [`CompletionCoefficientField.lean`](CohenExamples/CompletionCoefficientField.lean) |
| 1.14 | No coefficient field contains the given field | [`ImperfectSubfield.lean`](CohenExamples/ImperfectSubfield.lean) |
| 2.2 | Successive approximation by hand | [`SuccessiveApproximation.lean`](CohenExamples/SuccessiveApproximation.lean) |
| 3.3 | A cusp | [`Cusp.lean`](CohenExamples/Cusp.lean) |
| 3.4 | A power series ring over the complex numbers | [`ComplexPowerSeries.lean`](CohenExamples/ComplexPowerSeries.lean) |
| 4.3 | Teichmüller representatives of the 5-adic integers | [`TeichmullerFive.lean`](CohenExamples/TeichmullerFive.lean) |
| 4.9 | The p-adic integers | [`PadicWitt.lean`](CohenExamples/PadicWitt.lean) |
| 4.11 | A ramified extension of the p-adic integers | [`RamifiedExtension.lean`](CohenExamples/RamifiedExtension.lean) |
| 5.2 | Two coefficient rings | [`CompletedLocalization.lean`](CohenExamples/CompletedLocalization.lean), [`TwoCoefficientRings.lean`](CohenExamples/TwoCoefficientRings.lean) |

| Result | Title | File |
| --- | --- | --- |
| Theorem 4.7 | The universal property of Witt vectors | [`WittUniversal.lean`](CohenExamples/WittUniversal.lean) |
| Corollary 4.8 | Witt vectors are left adjoint to tilting | [`WittAdjunction.lean`](CohenExamples/WittAdjunction.lean) |
| Theorem 4.10 | The structure theorem for a perfect residue field | [`PerfectResidueField.lean`](CohenExamples/PerfectResidueField.lean) |

[`Basic.lean`](CohenExamples/Basic.lean) states the definition of a
coefficient field, from the introduction, which several examples use.

A few sentences link to Mathlib instead: that polynomial algebras are
formally smooth (Example 1.3), that $W(\mathbb F_p)\cong\mathbb Z_p$
(Example 4.9), and, in Example 2.2, the sentence about the proof of
Theorem 2.1.

## Where the proofs differ from the text

* Example 1.9 defines the extension of the inclusion directly, instead of
  applying Lemma 1.7.
* Example 2.2(b) checks the errors of $F_2$, $F_3$ and $F_4$ and that they
  are the truncations of the limit $F$; it does not trace them through the
  proof of Theorem 2.1.
* Example 4.9 makes "usually" precise for the digits $2,\dots,p-1$
  themselves, and checks the expansion of $2$ modulo $5^3$.
* Theorem 4.7 proves uniqueness by comparing two lifts $g$ and $g'$: by
  Lemma 4.1 they agree on each Teichmüller representative modulo
  $I^{n+1}$, instead of both taking the value $c^\sharp$ of
  Proposition 4.2. In $B/(I^{n+1}+pB)$ it defines the homomorphism
  $a\mapsto c^\sharp$ by its formula $y^{p^n}$, for any $y$ that reduces to
  $f(a^{1/p^n})$, which needs no limit there.
* Corollary 4.8 states the adjunction through the bijection
  $\operatorname{Hom}(S,B^\flat)\to\operatorname{Hom}(W(S),B)$ and its two
  naturality squares, in $S$ and in $B$; it does not bundle the two
  categories. Like Mathlib's construction of Fontaine's map, it assumes that
  $p$ is not a unit of $B$, which only excludes $B=0$.
* Example 4.11 obtains the surjection from Theorem 2.1 directly, instead of
  through Theorem 4.10 and $W(\mathbb F_p)\cong\mathbb Z_p$.

## Build

Install [elan](https://github.com/leanprover/elan), then run

```sh
lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean
```

The first command downloads Mathlib's compiled files. The second compiles
the TauCeti modules that the examples import, then the examples, treating
every warning as an error. The last checks that every declaration here uses
no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, so that no
proof uses `sorry`. The [build workflow](.github/workflows/build.yml) runs
all three on every push.

## License

[Apache-2.0](LICENSE).
