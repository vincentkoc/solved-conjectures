import Green33DilatedCounts

/-! Two steps of the affine map y ↦ z−2y compete with the diagonal
representation of 2y. The estimate counts both preimages at even orders. -/
namespace Green33DilatedProfile
open Finset Green33CoreSpectrum Green33ReflectionRigidity Green33Multiplicity
open scoped Pointwise Classical

theorem triple_fiber (q:ℕ+) (z:ZMod q) :
    (univ.filter (fun y:ZMod q=>y+y+y=z)).card≤3 := by
  let E:=univ.filter (fun y:ZMod q=>y+y+y=z)
  have val (y:ZMod q) (hy:y∈E) : (3*y.val)%q.val=z.val := by
    have eq : ((3*y.val:ℕ):ZMod q)=z := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val]
      have h: y+y+y=z := (mem_filter.mp hy).2
      rw [←h];push_cast;ring
    simpa only [ZMod.val_natCast] using congrArg ZMod.val eq
  have bound:=card_le_card_of_injOn (s:=E) (t:=range 3) (fun y:ZMod q=>3*y.val/q.val)
    (by intro y _;apply mem_range.mpr;apply (Nat.div_lt_iff_lt_mul q.pos).mpr;have:=ZMod.val_lt y;omega)
    (by
      intro x hx y hy h
      apply ZMod.val_injective
      have a:=Nat.mod_add_div (3*x.val) q.val
      have b:=Nat.mod_add_div (3*y.val) q.val
      change 3*x.val/q.val=3*y.val/q.val at h
      rw [val x hx,h] at a
      rw [val y hy] at b
      omega)
  simpa [E] using bound

/-- In the reflected small-deficit regime a translate of the doubling
map can keep at most about two thirds of the input labels. -/
theorem chain_cap_of_fibers {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (two:∀ t:G,(univ.filter (fun y:G=>y+y=t)).card≤2)
    (three:∀ t:G,(univ.filter (fun y:G=>y+y+y=t)).card≤3)
    (D:Finset G) (c z:G)
    (stable:reflectedPart D c=D) (full:D+D=univ) (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) :
    3*dilated D z≤2*D.card+2*H+13 := by
  let f (y:G):=z-(y+y)
  let B:=D.filter (fun y=>f y∈D)
  let E:=univ.filter (fun s=>signedError D c s≠0)
  let A:=univ.filter (fun y:G=>y+y+y=z)
  let U:=univ.filter (fun y:G=>y+y∈insert c E)
  let V:=B.filter (fun y=>f y∈D \ B)
  have e:E.card≤H+4:=error_support D c full stable H (by simpa using bd)
  have ub:U.card≤2*(E.card+1):=(by
    apply card_le_mul_card_image_of_maps_to (f:=fun y:G=>y+y) (t:=insert c E) (fun y hy=>(mem_filter.mp hy).2)
    intro t _
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (two t) : U.card≤2*(insert c E).card).trans
    (Nat.mul_le_mul_left 2 (card_insert_le _ _))
  have vb:V.card≤2*(D \ B).card:=by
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
      apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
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
  have aa:A.card≤3:=three z
  have eq:dilated D z=B.card:=dilated_input_card D z
  change (D \ B).card+B.card=D.card at cb
  omega

theorem chain_cap {q:ℕ+} (D:Finset (ZMod q)) (c z:ZMod q)
    (stable:reflectedPart D c=D) (full:D+D=univ) (H:ℕ) (bd:D.card^2≤2*q.val+H) :
    3*dilated D z≤2*D.card+2*H+13 :=
  chain_cap_of_fibers (cyclic_fiber q) (triple_fiber q) D c z stable full H (by simpa using bd)

#print axioms triple_fiber
#print axioms chain_cap_of_fibers
#print axioms chain_cap
end Green33DilatedProfile
