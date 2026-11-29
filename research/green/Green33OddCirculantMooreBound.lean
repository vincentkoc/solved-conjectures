import Green33AllEvenSquareOrders
import Green33UndirectedOrders
import Green33TorsionDeficitCount

/-! Odd-degree, diameter-two circulants cannot attain the abelian order
bound beyond degree three. The exact order loses at least two vertices. -/
namespace Green33TotientObstruction
open Finset Green33UndirectedOrders Green33ReflectionRigidity Green33SingerBlockingLayers
open scoped Pointwise Classical

private theorem even_degree_of_odd_order {q:ℕ+} {S:Finset (ZMod q)}
    (h:DiameterTwo S) (odd:q.val%2=1) : Even S.card := by
  let R:=S.filter (fun x=>x.val<(-x).val)
  have neg_closed {x:ZMod q} (hx:x∈S) : -x∈S := by
    rw [←h.2.1];simpa using hx
  have split:R ∪ -R=S:=by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with a|b
      · exact (mem_filter.mp a).1
      have n:-x∈R:=by simpa using b
      simpa using neg_closed (mem_filter.mp n).1
    intro hx
    have nx:x≠0:=fun e=>h.1 (e ▸ hx)
    have valx:=x.val_lt
    let _ : NeZero x:=⟨nx⟩
    have diff:x.val≠(-x).val:=by rw [ZMod.val_neg_of_ne_zero];omega
    rcases lt_or_gt_of_ne diff with a|b
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,a⟩)
    apply mem_union_right _
    have n:-x∈R:=mem_filter.mpr ⟨neg_closed hx,by simpa using b⟩
    simpa using n
  have dis:Disjoint R (-R):=by
    apply disjoint_left.mpr
    intro x hx hn
    have nx:-x∈R:=by simpa using hn
    have a: x.val<(-x).val:=(mem_filter.mp hx).2
    have b:(-x).val<x.val:=by simpa using (mem_filter.mp nx).2
    omega
  exact ⟨R.card,by rw [←split,card_union_of_disjoint dis,card_neg]⟩

/-- This applies to every symmetric connection set within the odd budget,
including a graph whose actual degree or diameter is smaller. -/
theorem odd_degree_order (m:ℕ) (large:2 < m) {q:ℕ+} (S:Finset (ZMod q))
    (h:DiameterTwo S) (degree:S.card≤2*m-1) : q.val+2≤2*m^2 := by
  let _ : NeZero m:=⟨by omega⟩
  let D:=insert 0 S
  have dc:D.card=S.card+1:=card_insert_of_notMem h.1
  have stable:reflected D 0:=by
    intro x hx
    rw [zero_sub]
    rcases mem_insert.mp hx with rfl|hs
    · simp [D]
    apply mem_insert_of_mem
    rw [←h.2.1];simpa using hs
  have part:reflectedPart D 0=D:=filter_eq_self.mpr stable
  have zero:0∈Green33TorsionDeficit.fixed D 0:=mem_filter.mpr ⟨mem_insert_self _ _,zero_add _⟩
  have positive:=card_pos.mpr ⟨_,zero⟩
  have raw:=Green33TorsionDeficit.fixed_budget D 0 part h.2.2
  rw [ZMod.card] at raw
  have budget:D.card≤2*m:=by omega
  have cap:=Nat.pow_le_pow_left budget 2
  have le:q.val≤2*m^2:=by nlinarith only [raw,positive,cap]
  have strict:q.val<2*m^2:=by
    apply lt_of_le_of_ne le
    intro same
    rcases q with ⟨q,hq⟩
    change q=2*m^2 at same
    subst q
    exact (Nat.not_succ_le_self _) ((reflected_minimum m large D h.2.2 0 stable).trans budget)
  by_contra! fail
  have odd:q.val%2=1:=by omega
  obtain ⟨v,hv⟩:=even_degree_of_odd_order h odd
  have small:D.card+1≤2*m:=by omega
  have less:=Nat.pow_le_pow_left small 2
  nlinarith only [raw,positive,less,fail,dc,Nat.zero_le S.card,large]

/-- The notebook's maximum uses exact degree and exact diameter two. -/
theorem odd_circulant_maximum (m:ℕ) (large:2 < m) :
    circulantOrder (2*m-1)+2≤2*m^2 := by
  let d:=2*m-1
  let feasible (n:ℕ):Prop:=n=0 ∨ ∃ N:ℕ+,N.val=n ∧ d+1<n ∧ ∃ S:Finset (ZMod N),S.card=d ∧ DiameterTwo S
  have hit:feasible (circulantOrder d):=by
    unfold circulantOrder
    apply (fun {P:ℕ→Prop} [DecidablePred P] (defn:∀ n,P n ↔ feasible n) =>
      (defn _).mp (Nat.findGreatest_spec (Nat.zero_le ((d+1)^2)) ((defn 0).mpr (Or.inl rfl))))
    intro n;rfl
  rcases hit with e|⟨q,e,_,S,card,h⟩
  · change circulantOrder d+2≤2*m^2
    rw [e];nlinarith
  change circulantOrder d+2≤2*m^2
  rw [←e]
  exact odd_degree_order m large S h card.le

/-- Degree three attains the classical bound. In degree five the
two-vertex improvement is already sharp (Dougherty and Faber). -/
theorem low_degree_examples :
    (∃ S:Finset (ZMod (8:ℕ+)), S.card=3 ∧ DiameterTwo S) ∧ circulantOrder 5=16 := by
  constructor
  · exact ⟨{1,4,7},by decide,by unfold DiameterTwo;decide⟩
  let S:Finset (ZMod (16:ℕ+)):={1,3,8,13,15}
  have h:DiameterTwo S:=by unfold DiameterTwo;dsimp only [S];decide
  have card:S.card=5:=by dsimp only [S];decide
  have below:=le_circulantOrder h (by rw [card];decide)
  rw [card] at below
  have above:=odd_circulant_maximum 3 (by decide)
  change circulantOrder 5+2≤18 at above
  change 16≤circulantOrder 5 at below
  omega

#print axioms low_degree_examples
#print axioms odd_degree_order
#print axioms odd_circulant_maximum
end Green33TotientObstruction
