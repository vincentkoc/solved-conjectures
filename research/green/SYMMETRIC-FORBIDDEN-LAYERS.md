# Forbidden distances for symmetric sets of the binary cube

Let \(A\subseteq\mathbb F_2^n\) be invariant under coordinate permutations. Fix a vector \(z\) of Hamming weight \(d\). Write \(B_n(s)=\sum_{0\le i<s}\binom ni\), taking \(B_n(s)=0\) for \(s\le0\). The maximum of \(|A|\) subject to \(z\notin A+A\) is as follows. [Permutation characterization](symmetric-forbidden-layers/Green51CoordinateOrbits.lean) · [Even distances](symmetric-forbidden-layers/Green51RadialDistanceCapacity.lean) · [Odd distances](symmetric-forbidden-layers/Green51OddDirectionCapacity.lean)

| Ambient dimension | Forbidden weight | Maximum cardinality |
| --- | --- | --- |
| \(2m\) | \(2s\) | \(B_{2m}(s)+B_{2m}(\min(s,2m+1-3s))\) |
| \(2m+1\) | \(2s\) | \(2[B_{2m}(s)+B_{2m}(\min(s-1,2m+1-3s))]\) |
| \(n\ge1\) | odd | \(2^{n-1}\) |

In even dimension the occupied layers must have indices \(i<s\) or \(2m-i\) with \(i<s\). If both layers at index \(i\) occur and \(i+s>2m-2s\), neither layer at the larger index \(2m-2s-i\) can occur. Charging each such pair to its missing index gives the upper bound. Taking all low layers together with the allowable reflected prefix gives equality. In odd dimension, slicing at one coordinate gives an upper bound, and alternating low layers together with their reflections attain it. [Weighted count](symmetric-forbidden-layers/Green51ReflectedLayerBudget.lean) · [Odd-dimensional construction](symmetric-forbidden-layers/Green51AlternatingLayerExtremizers.lean)

## Consequences for Green 51

In dimension \(n=2m\), suppose \(s<m\) and \(3s\ge 2m+1\). For every \(B_n(s)<k\le B_n(s+1)\), the smallest possible largest affine-flat dimension in \(A+A\), over symmetric inputs with \(|A|\ge k\), is exactly \(2s\). The capacity bound forces every even weight through \(2s\) to occur. The even words supported on \(2s+1\) coordinates give the required flat. A radius-\(s\) Hamming ball attains the minimum. [Finite staircase](symmetric-forbidden-layers/Green51SymmetricBallStaircase.lean)

For each \(C>0\) there is an integer \(b\le C\sqrt{2\pi}+3\) such that all sufficiently large symmetric inputs of density greater than \(1/2-C/\sqrt n\) have an affine flat of codimension at most \(b\) in their double. The earlier Hamming-ball lower examples force \(b\ge\lfloor C\sqrt{2\pi}\rfloor+1\) even for this restricted class. Kohlmeyer and Kruer give a quadratic upper bound in \(C\) for unrestricted inputs. Balogh, Chen and Li study independence parameters of the exact-distance graph for fixed forbidden distance. [Symmetric density theorem](symmetric-forbidden-layers/Green51RadialSumsets.lean) · [Lower examples](HAMMING-CRITICAL-COEFFICIENTS.md) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf) · [Balogh, Chen and Li](https://arxiv.org/abs/2604.05607)

Maximum-flow calculations reproduced the formula at 2,116 positive even distances through dimension 92. Direct cube addition on all 1,020 radial families in dimensions one through eight agreed with the capacities. Enumerating all 8,283,456 affine flats in those cubes also recovered the claimed minimum at all 108 tested even-dimensional cardinality thresholds.

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51RadialSumsets` in the pinned Formal Conjectures Lake environment. [Canonical Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
