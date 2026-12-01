# Green 31. Distinct XORs in a binary Sidon set

Let $S$ be a set of $s\ge2$ binary vectors. Suppose their coordinatewise **integer** sums determine the unordered pair of summands, including repeated summands. Let $q_i$ count the elements of $S$ with bit $i$ equal to one. Put $m=s(s-1)$ and $D=\sum_i 2q_i(s-q_i)$. Then the number of distinct nonzero XORs satisfies
$$|(S+S)\setminus\{0\}|\ \ge\ m\,2^{-D/m}.$$
Equality occurs precisely for a single cube edge or four distinct points in an XOR parallelogram with every pair at Hamming distance two. Such a parallelogram varies on three coordinates. Both possibilities occur. Addition in the displayed sumset is in the binary group. [Pinned integer Sidon predicate and existence question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/31.lean)

For every binary Sidon set, including the empty set, $s^2\le 2^{1+n/2}|S+S|$. Hence every sequence witnessing the pinned $0.51$ target would eventually satisfy $2|S_n+S_n|\ge 2^{0.01n}|S_n|$. Existence of such a sequence remains open.

## Proof

For a nonzero XOR $u$, record the first point of an ordered pair on the support of $u$. Two pairs with the same record give the same signed integer difference. The Sidon property identifies the pairs, giving at most $2^{\mathrm{wt}(u)}$ orientations. Summing $2^{-\mathrm{wt}(u)}$ over ordered distinct pairs therefore gives at most the number of distinct XORs. Each coordinate contributes $2q_i(s-q_i)$ to the sum of distances. Convexity of $x\mapsto 2^{-x}$ gives the bound. Equality requires constant pairwise distance and saturation of every orientation count.

Flip one orientation bit of a realized pair $(a,b)$. Saturation gives another pair $(c,d)$ with the same XOR. The bit change gives $d(a,c)+d(a,b)=d(a,d)+2$. If $a=d$, the common distance is one, and the parity of triangle distances excludes a third point. Otherwise the common distance is two, and the four points are distinct. Each varying coordinate contributes four to their six pairwise distances, so exactly three coordinates vary. A fifth point at distance two from all four would require $8=6+4t$, where $t$ is its distance from their frozen coordinates. Conversely an edge saturates its single XOR and the plane saturates each of its three XORs.

For the unrestricted bound, include the $s$ diagonal pairs as a zero fibre and give them weight $s$. Its capacity is at least $s$ since $s\le2^s$. The resulting mean weight is $1+D/s^2\le 1+n/2$. The same convexity estimate proves the assertion.

## Scope and verification

Cohen, Litsyn and Zémor use oriented differences and the Johnson scheme for the $0.5753$ size upper bound. The corresponding OMA proof already contains the oriented-pair count. The conclusions here concern XOR growth, its coordinate dependence, and its equality cases. The LTS exponent-normalization reduction transfers an integer-power hypothesis for the same sequence. [Cohen–Litsyn–Zémor](https://cris.tau.ac.il/en/publications/binary-bsub2sub-sequences-a-new-upper-bound/) · [OMA size upper bound](https://github.com/lefttosolve2/open-math-agents/pull/4411) · [LTS reduction](https://github.com/lefttosolve2/open-math-agents/pull/114412) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1587)

The declarations are `Green31XorBiasProfile.xor_profile`, `Green31SharpXorProfile.sharp_iff`, `Green31UnrestrictedDoubling.doubling_bound` and `Green31WitnessGrowth.every_witness`. The finite check compared the equality criterion with the two shapes on every binary Sidon set of size at least two in dimensions one through four. Among 8,337 sets it found 49 edges and 18 planes. Lean 4.33.1 independently rebuilt and kernel-replayed 12 modules at DeepMind `f606af16`, including both sharp examples. The 53 named axiom reports include the five private bit lemmas. The literal integer-sum predicate and the target sequence were checked in a separate comparison. Replay SHA-256 `ea5950c99c462a028e817dbda156881380b9f936c7bddb098026400073eba5f6`.
