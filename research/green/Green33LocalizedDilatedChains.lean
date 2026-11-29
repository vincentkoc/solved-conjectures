import Green33TriplingFiberLabels

/-! Two steps of the affine map retain a label only at a repeated
diagonal sum or at a tripling fixed point inside the basis. -/
namespace Green33TernaryDeficit
open Finset Green33DilatedProfile Green33CoreSpectrum Green33ReflectionRigidity Green33Multiplicity
open scoped Pointwise Classical

theorem localized_chain {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T:ℕ) (two:∀ t:G,(univ.filter (fun y:G=>y+y=t)).card≤T)
    (D:Finset G) (c z:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) :
    dilated D z≤T*(D.card-dilated D z)+(D.filter (fun y=>triple y=z)).card+T*(H+5) := by
  let f (y:G):=z-(y+y)
  let B:=D.filter (fun y=>f y∈D)
  let E:=univ.filter (fun s=>signedError D c s≠0)
  let A:=D.filter (fun y:G=>triple y=z)
  let U:=univ.filter (fun y:G=>y+y∈insert c E)
  let V:=B.filter (fun y=>f y∈D \ B)
  have e:E.card≤H+4:=error_support D c full stable H (by simpa using bd)
  have ub:U.card≤T*(E.card+1):=(by
    apply card_le_mul_card_image_of_maps_to (f:=fun y:G=>y+y) (t:=insert c E) (fun y hy=>(mem_filter.mp hy).2)
    intro t _
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (two t) : U.card≤T*(insert c E).card).trans
    (Nat.mul_le_mul_left T (card_insert_le _ _))
  have vb:V.card≤T*(D \ B).card:=by
    apply card_le_mul_card_image_of_maps_to (f:=f) (fun y hy=>(mem_filter.mp hy).2)
    intro a _
    apply le_trans _ (two (z-a))
    apply card_le_card
    intro y hy
    have h:f y=a:=(mem_filter.mp hy).2
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    dsimp only [f] at h;rw [←h];abel
  have inc:B⊆V∪A∪U:=by
    intro y hy
    by_cases inV:y∈V
    · exact mem_union_left _ (mem_union_left _ inV)
    have gy:f y∈D:=(mem_filter.mp hy).2
    have yy:y∈D:=(mem_filter.mp hy).1
    have good:f y∈B:=by
      by_contra no
      exact inV (mem_filter.mpr ⟨hy,mem_sdiff.mpr ⟨gy,no⟩⟩)
    have second:f (f y)∈D:=(mem_filter.mp good).2
    by_cases same:f y=y
    · apply mem_union_left;apply mem_union_right
      apply mem_filter.mpr;refine ⟨yy,?_⟩
      dsimp only [triple]
      have h:=sub_eq_iff_eq_add.mp same
      rw [h];abel
    apply mem_union_right
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    by_cases cent:y+y=c
    · rw [cent];exact mem_insert_self _ _
    apply mem_insert_of_mem;apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have d:1≤diagonalReps D (y+y):=card_pos.mpr ⟨y,mem_filter.mpr ⟨yy,rfl⟩⟩
    have alt:f y+f (f y)=y+y:=by dsimp [f];abel
    have two:1<reps D (y+y):=one_lt_card.mpr
      ⟨(f y,f (f y)),mem_filter.mpr ⟨mem_product.mpr ⟨gy,second⟩,alt⟩,
       (y,y),mem_filter.mpr ⟨mem_product.mpr ⟨yy,yy⟩,rfl⟩,fun eq=>same (congrArg Prod.fst eq)⟩
    have dr:(1:ℝ)≤diagonalReps D (y+y):=by exact_mod_cast d
    have rr:(2:ℝ)≤reps D (y+y):=by exact_mod_cast two
    dsimp only [signedError];rw [if_neg cent];linarith
  have card:=card_le_card inc
  have ca:=card_union_le (V∪A) U
  have cv:=card_union_le V A
  have cb:=card_sdiff_add_card_eq_card (filter_subset (fun y=>f y∈D) D)
  have eq:dilated D z=B.card:=dilated_input_card D z
  change (D \ B).card+B.card=D.card at cb
  have vcap:V.card≤T*(D.card-B.card):=by rwa [card_sdiff_of_subset (filter_subset ..)] at vb
  have ucap:U.card≤T*(H+5):=ub.trans (Nat.mul_le_mul_left T (by omega))
  change dilated D z≤T*(D.card-dilated D z)+A.card+T*(H+5)
  rw [eq]
  omega

#print axioms localized_chain
end Green33TernaryDeficit
