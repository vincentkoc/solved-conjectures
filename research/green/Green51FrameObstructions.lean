import Green51FrameMaps

/-! # Forbidden extensions from short zero sums -/

open Finset Green50Downsets Green51SystematicChecks Green51FrameMaps Green51TenDimensions
open scoped Classical Pointwise
namespace Green51FrameObstructions
local notation "V" => Cube 12

def paritySum : List ℕ → ℕ
  | [] => 0
  | a::as => a ^^^ paritySum as

private theorem sum_decode (l : List ℕ) (nd : (l.map (point 12)).Nodup) :
    point 12 (paritySum l)=∑ x∈sites l,x := by
  induction l with
  | nil => funext i; simp [sites,paritySum,point]
  | cons a l ih =>
    have h := List.nodup_cons.mp nd
    have out : point 12 a∉sites l := by simpa [sites] using h.1
    rw [paritySum,Green51SystematicChecks.point_xor,ih h.2]
    have ins : sites (a::l)=insert (point 12 a) (sites l) := by simp [sites]
    rw [ins,sum_insert out]

def forbidden (a : List ℕ) : List ℕ :=
  a ++ ((a.sublistsLen 3) ++ (a.sublistsLen 5)).map paritySum

/-- A new site equal to a three- or five-site sum completes a zero sum of
four or six distinct sites. Its double therefore contains a linear three-space. -/
theorem outside (a : List ℕ) (nd : (a.map (point 12)).Nodup) (x : ℕ)
    (fresh : point 12 x∉sites a) (large : 5≤(sites a).card)
    (avoid : ¬∃ p,FlatAt (insert (point 12 x) (sites a)) p) : x∉forbidden a := by
  intro h
  rcases List.mem_append.mp h with old | h
  · exact fresh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,old,rfl⟩))
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
  have H : l.Sublist a ∧ (l.length=3 ∨ l.length=5) := by
    rcases List.mem_append.mp hl with h|h
    · exact ⟨(List.mem_sublistsLen.mp h).1,Or.inl (List.mem_sublistsLen.mp h).2⟩
    · exact ⟨(List.mem_sublistsLen.mp h).1,Or.inr (List.mem_sublistsLen.mp h).2⟩
  have sub : sites l ⊆ sites a := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,H.1.subset hw,rfl⟩)
  have dis : point 12 x∉sites l := fun q => fresh (sub q)
  have nl : (l.map (point 12)).Nodup := (H.1.map _).nodup nd
  have card : (sites l).card=l.length := (List.toFinset_card_of_nodup nl).trans (List.length_map ..)
  have zz : point 12 x = ∑ y∈sites l,y := eq ▸ sum_decode l nl
  apply avoid
  refine ⟨0,(flat_zero _).mpr ((Green51SparseDimensions.linear_three_iff _
    (large.trans (card_le_card (subset_insert _ _)))).mpr ?_)⟩
  refine ⟨insert (point 12 x) (sites l),insert_subset_insert _ sub,?_,?_⟩
  · rw [card_insert_of_notMem dis,card]
    rcases H.2 with h|h <;> omega
  · rw [sum_insert dis,←zz,ZModModule.add_self]

end Green51FrameObstructions
#print axioms Green51FrameObstructions.outside
