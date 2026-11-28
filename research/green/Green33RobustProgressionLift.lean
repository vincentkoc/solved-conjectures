import Green33RobustLayers
import Green33StrictReduction
import Green33StrictCoverLift

/-! Strict sum coverage under arbitrary independent translations of quotient layers. -/
open Finset Green33RobustLayers Green33LayerSlides Green33StrictReduction
open scoped Pointwise
namespace Green33RobustLifts
variable {H C:Type*} [AddCommGroup H] [AddCommGroup C]
  [DecidableEq H] [DecidableEq C] [Fintype H]

/-- A single full cross-sum for each quotient label certifies strict
coverage after every layer shift, with no parity assumption on the quotient. -/
theorem strict_of_pairs (π:H→+C) (s:C→H) (right:Function.RightInverse s π) (B:C→Finset π.ker)
    (covers:∀ c:C,∃ i j:C,i≠j ∧ i+j=c ∧ B i+B j=univ) (h:C→π.ker) :
    StrictCover (displaced π (assemble π s right B) h) := by
  let T:=assemble π s right B
  have label (i:C) (a:π.ker):π (s i+(a:H))=i:=by
    rw [map_add,right,AddMonoidHom.mem_ker.mp a.property,add_zero]
  have inserted (i:C) (a:π.ker) (ha:a∈B i):
      (s i+(a:H))+(h i:H)∈displaced π T h := by
    have hp:a∈piece π s T i:=by rwa [show piece π s T i=B i from piece_assemble π s right B i]
    have ha':s i+(a:H)∈T:=(mem_filter.mp hp).2
    exact mem_image.mpr ⟨_,ha',by rw [label i a]⟩
  intro x
  obtain ⟨i,j,ne,ij,full⟩:=covers (π x)
  let target:π.ker:=⟨x-(s i+s j)-((h i:H)+(h j:H)),by
    simp only [AddMonoidHom.mem_ker,map_sub,map_add,right _,AddMonoidHom.mem_ker.mp (h _).property]
    rw [ij];abel⟩
  have hit:target∈B i+B j:=by rw [full];exact mem_univ _
  obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp hit
  refine ⟨_,inserted i a ha,_,inserted j b hb,?_,?_⟩
  · intro same
    have e:=congrArg π same
    apply ne
    simpa only [map_add,right _,AddMonoidHom.mem_ker.mp a.property,AddMonoidHom.mem_ker.mp b.property,
      AddMonoidHom.mem_ker.mp (h _).property,add_zero] using e
  · have e:=congrArg (fun k:π.ker=>(k:H)) eq
    change (a:H)+(b:H)=x-(s i+s j)-((h i:H)+(h j:H)) at e
    linear_combination (norm := abel) e
#print axioms strict_of_pairs

def segment (s Q i:ℕ) : Finset (ZMod (Q^2)) :=
  (range (s+Q)).image fun t:ℕ => ((s+i*Q:ℕ):ZMod (Q^2))*(t:ZMod (Q^2))

theorem segment_pair {s Q i j l:ℕ} [NeZero Q] (pos:0<s) (ij:i<j)
    (gap:j-i∣s) (width:s*l+1=Q) : segment s Q i+segment s Q j=univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨t,ht,u,hu,eq⟩:=Green33StrictCoverLift.progression_pair pos ij gap width x
  exact mem_add.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr ht),_,mem_image_of_mem _ (mem_range.mpr hu),eq⟩

theorem segment_size {s Q l:ℕ} (i:ℕ) (pos:0<s) (wide:0<l) (width:s*l+1=Q) :
    (segment s Q i).card=s+Q := by
  have cop:s.Coprime Q:=by
    rw [←width,Nat.add_comm,Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  have unit:IsUnit ((s+i*Q:ℕ):ZMod (Q^2)):=(ZMod.isUnit_iff_coprime _ _).mpr
    (((Nat.coprime_add_mul_right_left _ _ _).mpr cop).pow_right 2)
  have ge:s<Q:=by nlinarith [Nat.mul_le_mul_left s wide]
  have size:s+Q≤Q^2:=by nlinarith
  unfold segment
  rw [card_image_of_injOn,card_range]
  intro a ha b hb eq
  have same:(a:ZMod (Q^2))=(b:ZMod (Q^2)):=unit.mul_right_inj.mp eq
  exact (ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le size)).symm.trans
    ((congrArg ZMod.val same).trans (ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le size)))
#print axioms segment_pair
#print axioms segment_size


variable {H C:Type*} [AddCommGroup H] [AddCommGroup C]
  [DecidableEq H] [DecidableEq C] [Fintype H] [Fintype C]

/-- A strict seed selects the occupied layers. Each occupied layer is one
progression in the cyclic kernel; its direction is indexed by the seed. -/
noncomputable def parts {Q:ℕ} (π:H→+C) (e:ZMod (Q^2)≃+π.ker) (A:Finset C) (c:C) : Finset π.ker :=
  if hc:c∈A then (segment (A.card.factorial) Q (A.equivFin ⟨c,hc⟩).val).image e else ∅

omit [AddCommGroup C] [DecidableEq C] [Fintype C] in
private theorem indexed_pair {Q l:ℕ} [NeZero Q] {A:Finset C} (a b:A) (ab:a≠b)
    (width:A.card.factorial*l+1=Q) :
    segment A.card.factorial Q (A.equivFin a).val+segment A.card.factorial Q (A.equivFin b).val=univ := by
  let I:=A.equivFin
  have pair (i j:Fin A.card) (lt:i<j) :
      segment A.card.factorial Q i.val+segment A.card.factorial Q j.val=univ :=
    segment_pair (Nat.factorial_pos _) lt (Nat.dvd_factorial
      (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans j.isLt.le)) width
  rcases lt_or_gt_of_ne (show I a≠I b from fun h => ab (I.injective h)) with ord|ord
  · exact pair _ _ ord
  · rw [add_comm];exact pair _ _ ord

omit [Fintype C] in
theorem lifted_strict {Q l:ℕ} [NeZero Q] (π:H→+C) (s:C→H) (right:Function.RightInverse s π)
    (e:ZMod (Q^2)≃+π.ker) (A:Finset C) (strict:StrictCover A)
    (width:A.card.factorial*l+1=Q) (h:C→π.ker) :
    StrictCover (displaced π (assemble π s right (parts π e A)) h) := by
  apply strict_of_pairs
  intro c
  obtain ⟨a,ha,b,hb,ne,ab⟩:=strict c
  refine ⟨a,b,ne,ab,?_⟩
  simp only [parts,dif_pos ha,dif_pos hb]
  have whole:=indexed_pair (Q:=Q) (⟨a,ha⟩:A) ⟨b,hb⟩ (fun eq => ne (congrArg Subtype.val eq)) width
  apply eq_univ_of_forall
  intro x
  have mem:e.symm x∈_:=whole.symm ▸ mem_univ _
  obtain ⟨u,hu,v,hv,uv⟩:=mem_add.mp mem
  exact mem_add.mpr ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,
    (e.map_add u v).symm.trans ((congrArg e uv).trans (e.apply_symm_apply _))⟩

theorem lifted_size {Q l:ℕ} (π:H→+C) (s:C→H) (right:Function.RightInverse s π)
    (e:ZMod (Q^2)≃+π.ker) (A:Finset C) (wide:0<l) (width:A.card.factorial*l+1=Q) :
    (assemble π s right (parts π e A)).card=A.card*(A.card.factorial+Q) := by
  rw [←piece_total π s right,show (∑ c:C,(piece π s (assemble π s right (parts π e A)) c).card)=
      ∑ c:C,(parts π e A c).card by simp only [piece_assemble]]
  have size (c:C) : (parts π e A c).card=if c∈A then A.card.factorial+Q else 0 := by
    by_cases hc:c∈A
    · rw [parts,dif_pos hc,if_pos hc,card_image_of_injective _ e.injective]
      exact segment_size _ (Nat.factorial_pos _) wide width
    · simp [parts,hc]
  simp [size,sum_ite_mem]
#print axioms lifted_strict
#print axioms lifted_size

end Green33RobustLifts
