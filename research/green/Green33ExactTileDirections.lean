import Green33ExactTileOutputs

/-! Changing the common difference of an exact interval rectangle. -/
namespace Green33ExactInterval
open Finset Green33IntervalBlocks Green33TranslateOverlap
open scoped Pointwise
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem mapped_rect (e : ZMod N ≃+ ZMod N) (X Y : Finset (ZMod N)) :
    (rect X Y).map e.toEmbedding = rect (X.map e.toEmbedding) (Y.map e.toEmbedding) := by
  ext t
  constructor
  · intro ht
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ht
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨(e x,e y),mem_product.mpr ⟨mem_map.mpr ⟨x,(mem_product.mp hp).1,rfl⟩,
      mem_map.mpr ⟨y,(mem_product.mp hp).2,rfl⟩⟩,(map_add e x y).symm⟩
  · intro ht
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (mem_product.mp hp).1
    obtain ⟨y,hy,rfl⟩ := mem_map.mp (mem_product.mp hp).2
    exact mem_map.mpr ⟨x+y,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,map_add e x y⟩

omit [NeZero N] in
private theorem mapped_cell (e : ZMod N ≃+ ZMod N) (z d : ZMod N) (L : ℕ) :
    (cell z d L).map e.toEmbedding=cell (e z) (e d) L := by
  simp only [cell,map_eq_image,image_image]
  apply image_congr
  intro j _
  change e (z+j•d)=e z+j•e d
  rw [map_add,map_nsmul]

omit [NeZero N] in
private theorem mapped_inj (e : ZMod N ≃+ ZMod N) (X Y : Finset (ZMod N))
    (inj : Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((X ×ˢ Y : Finset _):Set _)) :
    Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((X.map e.toEmbedding ×ˢ Y.map e.toEmbedding : Finset _):Set _) := by
  rintro ⟨u,v⟩ hu ⟨w,t⟩ hw eq
  obtain ⟨x,hx,rfl⟩ := mem_map.mp (mem_product.mp hu).1
  obtain ⟨y,hy,rfl⟩ := mem_map.mp (mem_product.mp hu).2
  obtain ⟨a,ha,rfl⟩ := mem_map.mp (mem_product.mp hw).1
  obtain ⟨b,hb,rfl⟩ := mem_map.mp (mem_product.mp hw).2
  have sum : x+y=a+b := e.injective (by simpa using eq)
  have out := @inj (x,y) (mem_product.mpr ⟨hx,hy⟩) (a,b) (mem_product.mpr ⟨ha,hb⟩) sum
  exact Prod.ext (congrArg e (congrArg Prod.fst out)) (congrArg e (congrArg Prod.snd out))

/-- Normalizing a unit step by its inverse takes every certified output to
an ordinary interval output of the correspondingly normalized label set. -/
theorem map_step_outputs (S : Finset (ZMod N)) (d : (ZMod N)ˣ) :
    let e := (AddAut.mulRight d).symm
    (stepOutputs S d).map e.toEmbedding ⊆ intervalOutputs (S.map e.toEmbedding) := by
  classical
  intro e v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  obtain ⟨X,xs,Y,ys,hit,inj,z,L,large,ln,eq⟩ := (mem_filter.mp hx).2
  have im := congrArg (fun Z : Finset (ZMod N) => Z.map e.toEmbedding) eq
  rw [mapped_rect,mapped_cell] at im
  have unit : e d=1 := by simp [e]
  apply mem_filter.mpr
  refine ⟨mem_univ _, X.map e.toEmbedding,map_subset_map.mpr xs,Y.map e.toEmbedding,map_subset_map.mpr ys,?_,
    mapped_inj e X Y inj,e z,L,large,ln,by rwa [unit] at im⟩
  rw [←mapped_rect]
  exact mem_map.mpr ⟨x,hit,rfl⟩

omit [NeZero N] in
private theorem normalize_starts (S : Finset (ZMod N)) (d : (ZMod N)ˣ) :
    let e := (AddAut.mulRight d).symm
    starts (S.map e.toEmbedding) 1 ⊆ (starts S (d:ZMod N)).map e.toEmbedding := by
  intro e u hu
  obtain ⟨inside,shift⟩ := mem_filter.mp hu
  obtain ⟨x,hx,rfl⟩ := mem_map.mp inside
  have unit : e d=1 := by simp [e]
  have other : e.toEmbedding (x+d)∈S.map e.toEmbedding := by simpa [map_add,unit] using shift
  exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa using other⟩,rfl⟩

/-- A separate quantitative bound for every unit direction. -/
theorem step_output_bound (S : Finset (ZMod N)) (d : (ZMod N)ˣ) (sparse : 3*(S.card+1)^2≤8*N+4) :
    (stepOutputs S d).card≤2*(starts S (d:ZMod N)).card*S.card := by
  let e := (AddAut.mulRight d).symm
  let T := S.map e.toEmbedding
  have sz : T.card=S.card := card_map ..
  have bound := interval_output_bound T (by rwa [sz])
  have inc := card_le_card (map_step_outputs S d)
  have counts := card_le_card (normalize_starts S d)
  rw [card_map] at inc counts
  change _≤2*(starts T 1).card*T.card at bound
  rw [sz] at bound
  exact inc.trans (bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ counts)))

/-- Labels incident to an internal step in direction d. -/
def stepEndpoints (S : Finset (ZMod N)) (d : ZMod N) : Finset (ZMod N) :=
  starts S d ∪ (starts S d).image (·+d)

omit [NeZero N] in
private theorem two_site_image (a b d : ZMod N) :
    rect {a,a+d} {b}=cell (a+b) d 2 := by
  ext z
  simp [rect,cell,show range 2=({0,1}:Finset ℕ) from by decide,add_assoc,add_left_comm,add_comm]

/-- Every endpoint sum has a two-site rectangle with a singleton second
factor. The two sites are distinct whenever the step is nonzero. -/
theorem endpoint_witnesses (S : Finset (ZMod N)) (d : ZMod N) (large : 2≤N) :
    stepEndpoints S d+S⊆stepOutputs S d := by
  classical
  intro x hx
  obtain ⟨u,hu,b,hb,rfl⟩ := mem_add.mp hx
  have rep (a : ZMod N) (ha : a∈starts S d) (pick : u=a ∨ u=a+d) : u+b∈stepOutputs S d := by
    obtain ⟨base,next⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,{a,a+d},insert_subset base (singleton_subset_iff.mpr next),{b},singleton_subset_iff.mpr hb,
      mem_image.mpr ⟨(u,b),mem_product.mpr ⟨by simpa using pick,mem_singleton_self _⟩,rfl⟩,?_,a+b,2,by omega,large,two_site_image ..⟩
    rintro ⟨p,q⟩ hp ⟨r,t⟩ hr eq
    obtain rfl := mem_singleton.mp (mem_product.mp hp).2
    obtain rfl := mem_singleton.mp (mem_product.mp hr).2
    exact Prod.ext (add_right_cancel eq) rfl
  rcases mem_union.mp hu with start|finish
  · exact rep u start (Or.inl rfl)
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp finish
    exact rep a ha (Or.inr rfl)

omit [NeZero N] in
private theorem map_endpoints (S : Finset (ZMod N)) (d : (ZMod N)ˣ) :
    let e := (AddAut.mulRight d).symm
    endpoints (S.map e.toEmbedding) ⊆ (stepEndpoints S d).map e.toEmbedding := by
  intro e x hx
  have startsMap := normalize_starts S d
  have unit : e d=1 := by simp [e]
  rcases mem_union.mp hx with start|finish
  · obtain ⟨a,ha,rfl⟩ := mem_map.mp (startsMap start)
    exact mem_map.mpr ⟨a,mem_union_left _ ha,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp finish
    obtain ⟨a,ha,rfl⟩ := mem_map.mp (startsMap hu)
    refine mem_map.mpr ⟨a+d,mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩),?_⟩
    change e (a+d)=e a+1
    rw [map_add,unit]

/-- Exact classification: arbitrarily long rectangles with changing summands
explain precisely the sums already explained by a two-site rectangle. -/
theorem step_outputs_eq (S : Finset (ZMod N)) (d : (ZMod N)ˣ)
    (large : 2≤N) (sparse : 3*(S.card+1)^2≤8*N+4) :
    stepOutputs S d=stepEndpoints S d+S := by
  apply Subset.antisymm _ (endpoint_witnesses S d large)
  intro x hx
  let e := (AddAut.mulRight d).symm
  let T := S.map e.toEmbedding
  have norm : e x∈intervalOutputs T := map_step_outputs S d (mem_map.mpr ⟨x,hx,rfl⟩)
  have bound := subset_endpoints T (by simpa [T] using sparse) norm
  obtain ⟨p,hp,q,hq,eq⟩ := mem_add.mp bound
  obtain ⟨a,ha,rfl⟩ := mem_map.mp (map_endpoints S d hp)
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
  have sum : a+b=x := e.injective ((map_add e a b).trans eq)
  exact sum ▸ add_mem_add ha hb

#print axioms map_step_outputs
#print axioms step_output_bound
#print axioms stepEndpoints
#print axioms endpoint_witnesses
#print axioms step_outputs_eq
end Green33ExactInterval
