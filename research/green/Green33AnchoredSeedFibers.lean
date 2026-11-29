import Green33AnchoredRadixPairs

/-! Lift a finite seed with individual arm lengths and shared repair
progressions. Only the layers missed by distinct seed pairs need repairs. -/
namespace Green33AnchoredRepair
open Finset Green33ApproximateCovers
open scoped Pointwise
variable {M : ℕ+}

noncomputable def index (A : Finset (ZMod M)) (a : ZMod M) : ℕ :=
  if h:a∈A then (A.equivFin ⟨a,h⟩).val else 0

theorem index_lt (A : Finset (ZMod M)) {a : ZMod M} (ha : a∈A) : index A a<A.card := by
  simpa only [index,dif_pos ha] using (A.equivFin ⟨a,ha⟩).isLt

theorem index_inj (A : Finset (ZMod M)) {a b : ZMod M} (ha : a∈A) (hb : b∈A)
    (same : index A a=index A b) : a=b := by
  simp only [index,dif_pos ha,dif_pos hb] at same
  exact congrArg Subtype.val (A.equivFin.injective (Fin.ext same))

theorem seed_pair {s Q l : ℕ} [NeZero Q] (A : Finset (ZMod M))
    (hs : s=A.card.factorial*M.val) (width : s*l+1=Q)
    (length : ZMod M→ℕ) (wide : ∀ a∈A,s+Q≤length a) {a b : ZMod M}
    (ha : a∈A) (hb : b∈A) (hab : a≠b) (x : ZMod (Q^2)) :
    let T:=arms A (fun a=>weight s Q (index A a)) length
    (x,a+b)∈T+T := by
  let T:=arms A (fun a=>weight s Q (index A a)) length
  have step {a b:ZMod M} (ha:a∈A) (hb:b∈A) (lt:index A a < index A b) : (x,a+b)∈T+T := by
    have sp : 0<s:=hs ▸ Nat.mul_pos A.card.factorial_pos M.pos
    have dv : index A b-index A a∣s:=by
      rw [hs]
      exact dvd_mul_of_dvd_left (Nat.dvd_factorial (Nat.sub_pos_of_lt lt)
        ((Nat.sub_le ..).trans (index_lt A hb).le)) _
    obtain ⟨t,ht,u,hu,e⟩:=Green33StrictCoverLift.progression_pair sp lt dv width x
    exact mem_add.mpr ⟨_,mem_arm _ _ _ ha (ht.trans_le (wide _ ha)),
      _,mem_arm _ _ _ hb (hu.trans_le (wide _ hb)),Prod.ext e rfl⟩
  have ne : index A a≠index A b:=fun h=>hab (index_inj A ha hb h)
  rcases lt_or_gt_of_ne ne with h|h
  · exact step ha hb h
  · simpa only [add_comm b a] using step hb ha h

theorem product_lift {s Q l : ℕ} [NeZero Q] (A L : Finset (ZMod M))
    (hs : s=A.card.factorial*M.val) (width : s*l+1=Q)
    (length radix : ZMod M→ℕ) (stride : ZMod M→ZMod (Q^2))
    (wide : ∀ a∈A,s+Q≤length a)
    (repair : ∀ z∉strictSums A,∃ a∈A,∃ u∈L,
      a+u=z ∧ 0<radix u ∧ radix u≤length a ∧ stride u=weight s Q (index A a)*(radix u:ZMod (Q^2))) :
    ∃ B : Finset (ZMod (Q^2) × ZMod M),B+B=univ ∧
      B.card≤(∑ a∈A,length a)+∑ u∈L,(Q^2/radix u+1) := by
  let T:=arms A (fun a=>weight s Q (index A a)) length
  let P:=arms L stride (fun u=>Q^2/radix u+1)
  refine ⟨T∪P,eq_univ_of_forall ?_,(card_union_le ..).trans (Nat.add_le_add (arms_card ..) (arms_card ..))⟩
  rintro ⟨x,z⟩
  by_cases hit:z∈strictSums A
  · obtain ⟨a,ha,b,hb,ne,rfl⟩:=mem_strictSums.mp hit
    exact add_subset_add (subset_union_left (s₂:=P)) (subset_union_left (s₂:=P))
      (seed_pair A hs width length wide ha hb ne x)
  · obtain ⟨a,ha,u,hu,rfl,pos,fit,e⟩:=repair _ hit
    obtain ⟨t,ht,j,hj,pair⟩:=radix_pair width (index A a) (radix u) pos x
    exact mem_add.mpr ⟨_,mem_union_left P (mem_arm _ _ _ ha (ht.trans_le fit)),
      _,mem_union_right T (mem_arm _ _ _ hu hj),Prod.ext (by
        change weight s Q (index A a)*(t:ZMod (Q^2))+stride u*(j:ZMod (Q^2))=x
        rw [e];exact pair) rfl⟩

#print axioms index_lt
#print axioms index_inj
#print axioms seed_pair
#print axioms product_lift
end Green33AnchoredRepair
