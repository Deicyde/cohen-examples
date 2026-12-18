# The examples of *The Cohen Structure Theorem*, in Lean

Lean 4 proofs of the worked examples in the expository paper
*The Cohen Structure Theorem*
([annotated PDF](https://deicyde.github.io/cohen-structure-theorem/),
[source](https://github.com/Deicyde/cohen-structure-theorem)).
In the annotated PDF, each sentence of an example links to the declaration
here that proves it.

The proofs use [Mathlib](https://github.com/leanprover-community/mathlib4) and
[TauCeti](https://github.com/TauCetiProject/TauCeti), at the commits that the
paper's other links use: TauCeti
[`37f5e9dc`](https://github.com/TauCetiProject/TauCeti/tree/37f5e9dce5ac83d2825198ac72d7f5d64eb26c85)
and the Mathlib commit that it pins.

| Example | Title | File |
| --- | --- | --- |
| 1.2 | Polynomial algebras | [`PolynomialLifts.lean`](CohenExamples/PolynomialLifts.lean) |
| 1.3 | Neither formally smooth nor formally unramified | [`NotFormallySmooth.lean`](CohenExamples/NotFormallySmooth.lean) |
| 1.8 | Lifts to the dual numbers | [`DualNumbers.lean`](CohenExamples/DualNumbers.lean) |
| 2.4 | Two coefficient fields | [`TwoCoefficientFields.lean`](CohenExamples/TwoCoefficientFields.lean) |
| 2.5 | Completeness is needed | [`NoCoefficientField.lean`](CohenExamples/NoCoefficientField.lean) |
| 2.6 | A coefficient field of the completion | [`CompletionCoefficientField.lean`](CohenExamples/CompletionCoefficientField.lean) |
| 2.7 | No coefficient field contains the given field | [`ImperfectSubfield.lean`](CohenExamples/ImperfectSubfield.lean) |
| 3.2 | Successive approximation by hand | [`SuccessiveApproximation.lean`](CohenExamples/SuccessiveApproximation.lean) |
| 4.3 | A cusp | [`Cusp.lean`](CohenExamples/Cusp.lean) |
| 4.4 | A power series ring over the complex numbers | [`ComplexPowerSeries.lean`](CohenExamples/ComplexPowerSeries.lean) |
| 5.3 | Teichmüller representatives of the 5-adic integers | [`TeichmullerFive.lean`](CohenExamples/TeichmullerFive.lean) |
| 5.8 | The p-adic integers | [`PadicWitt.lean`](CohenExamples/PadicWitt.lean) |
| 5.10 | A ramified extension of the p-adic integers | [`RamifiedExtension.lean`](CohenExamples/RamifiedExtension.lean) |
| 6.2 | Two coefficient rings | [`CompletedLocalization.lean`](CohenExamples/CompletedLocalization.lean), [`TwoCoefficientRings.lean`](CohenExamples/TwoCoefficientRings.lean) |

[`Basic.lean`](CohenExamples/Basic.lean) states Definition 2.1, coefficient
fields, which several examples use.

A few sentences link to Mathlib instead: that polynomial algebras are
formally smooth (Example 1.2), that $W(\mathbb F_p)\cong\mathbb Z_p$
(Example 5.8), and, in Example 3.2, the sentence about the proof of
Theorem 3.1.

## Where the proofs differ from the text

* Example 1.8 defines the extension of the inclusion directly, instead of
  applying Lemma 1.6.
* Example 3.2(b) checks the errors of $F_2$, $F_3$ and $F_4$ and that they
  are the truncations of the limit $F$; it does not trace them through the
  proof of Theorem 3.1.
* Example 5.8 makes "usually" precise for the digits $2,\dots,p-1$
  themselves, and checks the expansion of $2$ modulo $5^3$.
* Example 5.10 obtains the surjection from Theorem 3.1 directly, instead of
  through Theorem 5.9 and $W(\mathbb F_p)\cong\mathbb Z_p$.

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
