# Feasible weak rectangle nets that require auxiliary points

Fix a richness threshold $k\ge2$. There is an integer $b=b(k)\ge2$ such that, for **every** $n$, some $n$-point set $A\subseteq\mathbb R^2$ admits a weak net of size at most $\lfloor n/2\rfloor$ and every weak net $B$ for that same input satisfies

$$\left\lfloor\frac{n}{2b}\right\rfloor(b+1)\le |B|+b\,|B\setminus A|.$$

Here a net hits every closed axis-parallel rectangle containing at least $k$ points of $A$, including degenerate rectangles. For $n\ge 8b(2b+1)$ and $2|B|\le n+\lfloor n/(8b)\rfloor$, this gives $|B\setminus A|\ge n/(8b^2)$. The conclusion applies at the literal threshold $1000$. At threshold two one may take $b=2$. At threshold one, singleton rectangles require $A\subseteq B$. The universal existence of half-size weak nets for arbitrary inputs remains open. [Pinned Green 76](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/76.lean), [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1731).

The unconditional theorem is **Green76WeakNetsNeedAuxiliary.required**. Its strong-net input is the Pach–Tardos obstruction, in the immutable OMA formalization credited to caa1982. The geometric and extremal transfers are ordinary notebook modules. [Pach and Tardos, Lemma 3.1 in the preprint](https://arxiv.org/abs/1012.1240), [OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/2597).

## Constructing the hard inputs

For a net $B$ on $A$, charge $|B|+c|B\setminus A|$, with $c$ a nonnegative integer. If every strong net for $A$ uses at least $s$ points, every weak net costs at least $s$ whenever $c\ge s-1$. Place translated copies in disjoint vertical slabs. Intersect a query rectangle with one slab to obtain a rectangle for the local input. The two restricted net costs add. If both coordinates of the first input lie strictly below those of the second, one point between their boxes hits every rectangle meeting both inputs. Thus we can also combine two known feasible nets at a cost of at most one extra point.

Write $\tau(A)$ for the minimum strong-net size. Pach and Tardos supply a finite $k$-rich input with $2\tau(A)>|A|$ for every positive $k$. Repeating it gives inputs with arbitrarily large excess $2\tau(A)-|A|$. Adding one input point raises this integer by at most one, since adjoining that point to a previous strong net covers all newly rich rectangles. Consequently every positive integer excess is attained.

For $k\ge3$, put $s=k-1$ points on each of the four open coordinate rays. The origin hits every $k$-rich rectangle. Every pair of rays can be isolated by a closed rectangle, which contains $2s\ge k$ sites, so a strong net must occupy at least three rays. Choose an input $H$ with excess $8s-10$. Put two four-ray configurations after $H$ in diagonal order. The combined input has size $2b$ for $b=\tau(H)+5$. An optimal strong net in $H$, two origins and two bridge points give a weak net of size at most $b-1$. With penalty $b$ the cost lower bound is $\tau(H)+6=b+1$. At $k=2$, four sites around one origin already give the seed with $b=2$.

Repeat the seed and use a horizontal chain for the remainder. Alternate sites hit every interval containing two chain points. The one-point saving per full seed pays for the bridges. This gives the feasible net and the charged lower bound on the same configuration at every cardinality.

## Limiting cost

Let $w_{k,c}(n)$ be the maximum, over $n$-point inputs, of the minimum charged cost. The separated-slab argument proves superadditivity. For $k>0$, Fekete's lemma gives the all-size limit

$$D_k(c)=\lim_{n\to\infty}\frac{w_{k,c}(n)}{n}
       =\sup_{n\ge1}\frac{w_{k,c}(n)}{n}.$$

The literal Green 76 half-budget question is equivalent to $D_{1000}(0)\le1/2$. Its unspecified-threshold variant is equivalent to $D_k(0)\le1/2$ for some positive $k$. At any fixed $k>0$, having a strong half-budget solution on all inputs is equivalent to $D_k(c)\le1/2$ for every integer penalty $c$. Hence some finite penalty has limiting density strictly greater than $1/2$ at every such $k$. These are **Green76WeightedNetLimit.limit**, **Green76HalfBudgetDensity.weak_iff**, **Green76HalfBudgetDensity.exists_constant_iff**, **Green76HalfBudgetDensity.strong_iff**, and **Green76WeakNetsNeedAuxiliary.above_half**.

The published strong lower bound concerns nets whose points belong to the input. The weak-net and constant-threshold reductions in OMA study unrestricted net size and the number of hits in rich rectangles. The statement here forces a positive fraction of outside points even on feasible half-budget inputs. [Strong-net formalization](https://github.com/lefttosolve2/open-math-agents/pull/2597), [weak-net reduction](https://github.com/lefttosolve2/open-math-agents/pull/118766), [constant-threshold reduction](https://github.com/lefttosolve2/open-math-agents/pull/16653), [richness iteration](https://github.com/lefttosolve2/open-math-agents/pull/18978).

## Replay

Use Lean 4.33.1 at the Formal Conjectures pin above. Set `FC`, `NOTEBOOK` and `OMA` to the corresponding Git checkouts. The fourteen ordinary notebook modules contain the bounds and the construction. The companion module specializes them to the independently replayed OMA source. Materialize both inputs in a disposable directory.

```sh
work=$(mktemp -d)
git -C "$NOTEBOOK" archive HEAD research scripts/replay-research | tar -x -C "$work"
proof=proofs/Green76.green_76.variants.subset.lean
revision=5170b3f015263901e52f421cee523b21386dfeae
test "$(git -C "$OMA" rev-parse "$revision:$proof")" = 118253857acfd46570bf667a5b98c1b2708304ce
git -C "$OMA" show "$revision:$proof" > "$work/Green76PublishedStrongNetObstruction.lean"
cp "$work/research/green/Green76WeakNetsNeedAuxiliary.lean.in" \
   "$work/research/green/Green76WeakNetsNeedAuxiliary.lean"
(cd "$FC" && lake env lean --root="$work" -DmaxHeartbeats=0 -DmaxRecDepth=10000 \
   -o "$work/Green76PublishedStrongNetObstruction.olean" "$work/Green76PublishedStrongNetObstruction.lean")
(cd "$FC" && lake env sh -c 'export RESEARCH_REPLAY_PATH="$1:$LEAN_PATH"
  unset LEAN_PATH
  exec lean --stdin' _ "$work") <<'LEAN'
import LeanChecker
#eval show IO Unit from do
  let some path ← IO.getEnv "RESEARCH_REPLAY_PATH" | throw (IO.userError "missing replay path")
  Lean.initSearchPath (← Lean.findSysroot) (System.SearchPath.parse path)
  replayFromImports `Green76PublishedStrongNetObstruction
LEAN
(cd "$FC" && lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  exec python3 "$1/scripts/replay-research" Green76WeakNetsNeedAuxiliary' _ "$work")
```

## Verification

Lean 4.33.1 independently compiled and kernel-replayed all 15 notebook modules. The pinned-host comparison and the fresh objects agreed on 74 named axiom reports. Each used only `propext`, `Classical.choice`, and `Quot.sound`. The upstream identity inventory covered 282 source files and 1,410 object components. A separate kernel replay of the original OMA source audited 24 declarations. The notebook and OMA replay logs have SHA-256 digests `fa21d641388b63a453928ffabf462484d054870a6d37000e0905a95b805acc77` and `28d81ddf1893f93408c30bc1427de6afcb7eeb5f7947b80823ec3afdbfcf8782`, respectively. Finite checks also exercised the four-ray examples with one through six sites per ray and horizontal chain remainders of sizes one through eighteen.
