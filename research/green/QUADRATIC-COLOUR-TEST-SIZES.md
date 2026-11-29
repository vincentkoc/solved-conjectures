# How many quadratic colour classes determine the common sumset?

Fix \(r,s\ge1\), put \(k=\binom{s+1}{2}\), and take any \(n\ge rk\). There is a balanced partition of \(\mathbb F_2^n\) into \(K=2^{rs}\) cells defined by \(rs\) quadratic coordinates. The intersection of all the doubled cells \(A_i+A_i\) is a linear space \(H\) of codimension \(rk\). For this same partition:

- The smallest number of cells whose doubled sets already intersect in exactly \(H\) is \(s\).
- Every selection obtained by deleting strictly fewer than \(2K/2^s\) cells still has intersection \(H\).
- A deletion of exactly \(2K/2^s\) cells makes the intersection strictly larger.

Taking \(r=1\) gives \(s\) cells among \(2^s\) that already force codimension \(\binom{s+1}{2}\). Taking \(s=2\) gives \(4^r\) cells. Two suitably chosen cells force codimension \(3r\), and so does every strict majority of the cells. [Numbered partitions](quadratic-colour-test-sizes/Green53SharpPartitionTests.lean) · [Quadratic coordinates](quadratic-colour-test-sizes/Green53SharpQuadraticTests.lean)

## Which selections work?

For one block, use the triangular quadratic construction. There are \(s\) types of labels. A selection has the full common intersection exactly when it meets every type. In the extension \((a,t,x)\mapsto(a,f(x)+at)\), the fibres with first coordinate zero inherit the old types. All fibres with first coordinate one acquire one new type. A doubled fibre of the new type contains \((0,b,h)\) exactly when \(b=f(x)+f(x+h)\) is soluble. If the new type is missing, every \((0,b,0)\) survives. If an old nonzero direction \(h\) survives, choosing \(b=f(0)+f(h)\) preserves it in the new type as well. Each type contains at least two labels, and one contains exactly two. [Selector criterion](quadratic-colour-test-sizes/Green53CompleteColourTests.lean) · [Types](quadratic-colour-test-sizes/Green53QuadraticTestClasses.lean) · [Balanced models](quadratic-colour-test-sizes/Green53MinimalQuadraticTestModels.lean)

For \(r\) blocks a selection of joint labels succeeds precisely when its projection on each block meets all \(s\) types. The projection bound requires at least \(s\) labels. Taking constant tuples from one representative of each type attains the bound at once in all blocks. Missing a type in one block removes at least two disjoint evaluation fibres, each of size \(K/2^s\). Removing just the two fibres of a type of size two attains equality. [Exact selection criterion](quadratic-colour-test-sizes/Green53ExactQuadraticColourMenus.lean) · [Minimum](quadratic-colour-test-sizes/Green53MarginalTestSizes.lean) · [Deletion threshold](quadratic-colour-test-sizes/Green53SharpColourDeletions.lean)

The original Green 53 question asks for some colour in an arbitrary partition. Here the partition is constructed explicitly and the question concerns intersections of selected cells’ doubled sets. The all-colour codimension and the classical unitriangular matrix construction are discussed in the preceding note. [Quadratic pattern profiles](QUADRATIC-PATTERN-PROFILES.md) · [Pinned Green 53](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/53.lean)

Finite checks enumerated all 65,812 selections for one through four output bits, and all 33,620,498 ordered same-colour pairs for one through five bits. The counts of minimum selections through four bits were 2, 4, 16 and 128. The ordinary replay entry point is Green53SharpPartitionTests.
