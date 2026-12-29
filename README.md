# The complexity of voter deletion near alignment

**[Read the preprint (PDF)](preprint.pdf)** · [Verification archive on Zenodo](https://doi.org/10.5281/zenodo.25689066)

**Anup Kumar** · [ORCID 0009-0006-0409-2784](https://orcid.org/0009-0006-0409-2784)

Lean 4 proofs and executable checks for the paper of the same title. A committee votes on binary issues by strict majority. The question is whether deleting voters can make a given Boolean condition true. The parameter is the minimum number of voters one must set aside to order the rest with at most one change per issue. Those exceptions remain eligible for the final vote.

## Reproduce the checks

Install [Lean with Elan](https://lean-lang.org/install/) and Python 3.9 or later. The [toolchain file](lean-toolchain) pins Lean 4.33.1. The programs use the Lean and Python standard libraries. Elan may download the pinned toolchain on first use.

```sh
git clone --branch v1.0.0 https://github.com/akz4ol/voter-deletion-near-alignment.git
cd voter-deletion-near-alignment
./verify.sh
```

If a downloaded archive loses the executable bit, run `sh verify.sh`. The script builds the library, checks 29 distinct theorem dependency reports in [Audit.lean](Audit.lean) and runs five Lean programs and two Python programs. It exits with a nonzero status on failure. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

## Guide to the proofs

| Question | Starting files |
| --- | --- |
| Which voters determine the majority? | [Aligned](Aligned.lean), [Recognition](Recognition.lean), [Almost](Almost.lean) |
| How do we find an aligned core and solve 2-CNF? | [Width](Width.lean), [TwoCNF](TwoCNF.lean) |
| Why is width three already hard? | [Clique](Clique.lean), [ThreeCNF](ThreeCNF.lean) |
| What happens at fixed width? | [Membership](Membership.lean), [Dichotomy](Dichotomy.lean) |
| How are arbitrary circuits handled? | [Circuits](Circuits.lean) |
| How does grid avoidance give the unrestricted CNF upper bound? | [Boxes](Boxes.lean), [Grid](Grid.lean) |

The Lean development checks central decision equivalences and selected size bounds. The paper gives the running-time analysis, endpoint compression, scenario merging, alternative weighted argument and links to standard complexity classes. The regression tests cover finite instances.

[GridCheck.py](GridCheck.py) compares geometric certificates with direct point tests, including a 257-bit endpoint. [ReviewCheck.py](ReviewCheck.py) compares the core algorithm with exhaustive search, checks a small width-three reduction and tests the weighted encoding.

## AI assistance and reuse

OpenAI’s ChatGPT and Codex assisted with literature searches, proposing and developing reductions and proofs, writing and debugging Lean code, preparing executable tests, and drafting and revising the manuscript and documentation.

See [CITATION.cff](CITATION.cff) for software citation metadata. The verification software is distributed under the [MIT License](LICENSE).

## Citing the preprint

Kumar, Anup (2026). *[The complexity of voter deletion near alignment](preprint.pdf)*. Preprint.

The DOI above identifies the verification software. The MIT license covers the code. The manuscript is © 2026 Anup Kumar and is available to read without a separate reuse license.
