# Open Conjecture Formalizations

Lean 4 formalizations of open mathematical conjectures, alongside a curated
index of notable conjectures transcribed from
[Wikipedia's List of Conjectures](https://en.wikipedia.org/wiki/List_of_conjectures).

## Formalizations

Most existing conjecture formalizations live in standalone repositories and are
included here as git submodules. New formalizations may also be developed
directly in this repository under `<field>/<slug>/`.

To clone everything (including current submodules):

```sh
git clone --recurse-submodules git@github.com:SamuelSchlesinger/open-conjecture-formalizations.git
```

| Conjecture | Field | Repository |
|---|---|---|
| [Agoh–Giuga](https://samuelschlesinger.github.io/agoh-giuga-conjecture/docs/) | Number Theory | [agoh-giuga-conjecture](https://github.com/SamuelSchlesinger/agoh-giuga-conjecture) |
| [Carmichael Totient](https://samuelschlesinger.github.io/carmichael-totient-conjecture/docs/) | Number Theory | [carmichael-totient-conjecture](https://github.com/SamuelSchlesinger/carmichael-totient-conjecture) |
| [Collatz](https://samuelschlesinger.github.io/collatz-conjecture/docs/) | Number Theory | [collatz-conjecture](https://github.com/SamuelSchlesinger/collatz-conjecture) |
| [Erdős–Straus](https://samuelschlesinger.github.io/erdos-straus-conjecture/docs/) | Number Theory | [erdos-straus-conjecture](https://github.com/SamuelSchlesinger/erdos-straus-conjecture) |
| [Catalan-Mersenne](number-theory/catalan-mersenne/README.md) | Number Theory | In-repo directory (`number-theory/catalan-mersenne`) |
| [Legendre](https://samuelschlesinger.github.io/legendre-conjecture/docs/) | Number Theory | [legendre-conjecture](https://github.com/SamuelSchlesinger/legendre-conjecture) |
| [New Mersenne](number-theory/new-mersenne/README.md) | Number Theory | In-repo directory (`number-theory/new-mersenne`) |
| [Oppermann](https://samuelschlesinger.github.io/oppermann-conjecture/docs/) | Number Theory | [oppermann-conjecture](https://github.com/SamuelSchlesinger/oppermann-conjecture) |
| [Fortune](number-theory/fortune/README.md) | Number Theory | In-repo directory (`number-theory/fortune`) |
| [Strong Goldbach](https://samuelschlesinger.github.io/goldbach-conjecture/docs/) | Number Theory | [goldbach-conjecture](https://github.com/SamuelSchlesinger/goldbach-conjecture) |
| [Twin Prime](https://samuelschlesinger.github.io/twin-prime-conjecture/docs/) | Number Theory | [twin-prime-conjecture](https://github.com/SamuelSchlesinger/twin-prime-conjecture) |
| [Dittert](combinatorics/dittert/README.md) | Combinatorics | In-repo directory (`combinatorics/dittert`) |
| [Frankl](combinatorics/frankl/README.md) | Combinatorics | In-repo directory (`combinatorics/frankl`) |
| [Gold Partition](combinatorics/gold-partition/README.md) | Combinatorics | In-repo directory (`combinatorics/gold-partition`) |
| [Hadamard](https://samuelschlesinger.github.io/hadamard-conjecture/docs/) | Combinatorics | [hadamard-conjecture](https://github.com/SamuelSchlesinger/hadamard-conjecture) |
| [Herzog–Schönheim](https://samuelschlesinger.github.io/herzog-schonheim-conjecture/docs/) | Algebra | [herzog-schonheim-conjecture](https://github.com/SamuelSchlesinger/herzog-schonheim-conjecture) |
| [Sensitivity](https://samuelschlesinger.github.io/sensitivity-conjecture/docs/) | Combinatorics | [sensitivity-conjecture](https://github.com/SamuelSchlesinger/sensitivity-conjecture) |
| [Reconstruction](https://samuelschlesinger.github.io/reconstruction-conjecture/docs/) | Graph Theory | [reconstruction-conjecture](https://github.com/SamuelSchlesinger/reconstruction-conjecture) |

## Conjecture Index

### [Open Problems](open-problems/README.md)

Conjectures that remain unproven, organized by mathematical field:

Up-to-date accounting lives on the field pages:

1. [Number Theory](open-problems/number-theory.md)
2. [Graph Theory](open-problems/graph-theory.md)
3. [Algebra](open-problems/algebra.md)
4. [Geometry & Topology](open-problems/geometry-and-topology.md)
5. [Analysis](open-problems/analysis.md)
6. [Combinatorics & Order Theory](open-problems/combinatorics.md)
7. [Other Fields](open-problems/other.md)

### [Conjectures Now Proved](proved.md)

Conjectures that have been resolved and are now theorems, listed chronologically
from 1962 to 2019.

### [Disproved Conjectures](disproved.md)

Conjectures that have been shown to be false via counterexample.

### [Refutations of Conventional Wisdom](refutations.md)

Historical examples of widely-accepted mathematical beliefs that were later
shown to be false.

## Acknowledgments

This project is developed with AI assistance (Claude by Anthropic). The Lean
formalizations, conjecture transcriptions, documentation, site design, CI
infrastructure, and repository framework have been produced through human–AI
collaboration. All formal proofs are machine-checked by Lean regardless of how
they were authored.

## License

Unless otherwise noted, you may use this project under either the
[MIT License](https://github.com/SamuelSchlesinger/open-conjecture-formalizations/blob/main/LICENSE)
or the [Apache License, Version 2.0](https://github.com/SamuelSchlesinger/open-conjecture-formalizations/blob/main/LICENSE-APACHE),
at your option. Git submodules retain their own licenses.
