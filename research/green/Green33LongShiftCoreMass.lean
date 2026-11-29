import Green33LongShiftFibers

/-! Count opposite mixed repairs with their actual common sum multiplicities. -/
namespace Green33LongShift
open Finset Green33AsymmetricGap Green33ReflectionRigidity Green33Multiplicity
open Green33SidonProfile Green33BipartiteEnergy Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Pairing an uncovered sum with its reflection charges a common sum of
the core and the unmatched labels, with both ordered multiplicities. -/
theorem weighted_holes (A : Finset G) (full : A+A=univ) (c : G) :
    let C := reflectedPart A c
    let U := A\C
    (univ\(C+C)).card ≤ 2*U.card^2 + ∑ s, reps U s * reps C s := by
  let C := reflectedPart A c
  let U := A\C
  let Y := U+U
  let H := univ\(C+C)
  let flip (z:G) := c+c-z
  let W (p:G×G) := (C ×ˢ C).filter fun v => v.1+v.2=p.1+p.2
  let V (p:G×G) := (W p).image fun v => p.1+(c-v.1)
  have cf {x:G} (h:x∈C) : c-x∈C := (reflect_mem_iff A c x).mpr h
  have cover {z:G} (h:z∉C+C) (ny:z∉Y) : ∃ a∈U, ∃ x∈C, a+x=z := by
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (show z∈A+A from full ▸ mem_univ _)
    by_cases ca : a∈C <;> by_cases cb : b∈C
    · exact (h (mem_add.mpr ⟨a,ca,b,cb,e⟩)).elim
    · exact ⟨b,mem_sdiff.mpr ⟨hb,cb⟩,a,ca,by rwa [add_comm]⟩
    · exact ⟨a,mem_sdiff.mpr ⟨ha,ca⟩,b,cb,e⟩
    · exact (ny (mem_add.mpr ⟨a,mem_sdiff.mpr ⟨ha,ca⟩,b,mem_sdiff.mpr ⟨hb,cb⟩,e⟩)).elim
  have sub : H ⊆ (Y∪Y.image flip)∪(U ×ˢ U).biUnion V := by
    intro z hz
    by_cases hit : z∈Y∪Y.image flip
    · exact mem_union_left _ hit
    have ny : z∉Y := fun e => hit (mem_union_left _ e)
    have fy : flip z∉Y := fun e => hit (mem_union_right _ (mem_image.mpr
      ⟨flip z,e,by dsimp [flip];abel⟩))
    have nc := (mem_sdiff.mp hz).2
    have fc : flip z∉C+C := by
      rintro h
      obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp h
      apply nc (mem_add.mpr ⟨c-x,cf hx,c-y,cf hy,?_⟩)
      change x+y=c+c-z at e
      linear_combination (norm:=abel) -e
    obtain ⟨a,ha,x,hx,l⟩ := cover nc ny
    obtain ⟨b,hb,y,hy,r⟩ := cover fc fy
    refine mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩)
    refine mem_image.mpr ⟨(c-x,c-y),mem_filter.mpr ⟨mem_product.mpr ⟨cf hx,cf hy⟩,?_⟩,?_⟩
    · change c-x+(c-y)=a+b
      change b+y=c+c-z at r
      linear_combination (norm:=abel) -l-r
    · change a+(c-(c-x))=z
      simpa using l
  have weights : (∑ p∈U ×ˢ U,reps C (p.1+p.2))=∑ s,reps U s*reps C s := by
    let P := U ×ˢ U
    let f (p:G×G) := p.1+p.2
    have z := sum_fiberwise_of_maps_to (s:=P) (t:=univ) (g:=f) (fun _ _ => mem_univ _)
      (fun p => reps C (f p))
    calc
      _ = ∑ s,∑ p∈P.filter (fun p => f p=s),reps C (f p) := z.symm
      _ = _ := by
        apply sum_congr rfl
        intro s _
        trans ∑ _p∈P.filter (fun p => f p=s),reps C s
        · exact sum_congr rfl fun p h => congrArg (reps C) (mem_filter.mp h).2
        · simp [P,f,reps,nsmul_eq_mul]
  have sets := (card_le_card sub).trans (card_union_le ..)
  have bound := (card_biUnion_le (s:=U ×ˢ U) (t:=V)).trans
    (sum_le_sum fun p _ => (card_image_le : (V p).card≤(W p).card))
  change _≤∑ p∈U ×ˢ U,reps C (p.1+p.2) at bound
  rw [weights] at bound
  have y : Y.card≤U.card^2 := by simpa [Y,pow_two] using (card_add_le (s:=U) (t:=U))
  have small := card_union_le Y (Y.image flip)
  have img := card_image_le (s:=Y) (f:=flip)
  change H.card≤2*U.card^2+∑ s,reps U s*reps C s
  omega

/-- Recover the size of the reflected core and charge the order deficit
to common sums of the two disjoint parts of the basis. -/
theorem weighted_order (A : Finset G) (full : A+A=univ) (c : G) :
    let C := reflectedPart A c
    let U := A\C
    2*(A.card:ℝ)*U.card ≤ gap A + 5*(U.card:ℝ)^2 + 2 +
      2*(∑ s, (reps U s:ℝ)*reps C s) := by
  let C := reflectedPart A c
  let U := A\C
  have holes : ((univ\(C+C)).card:ℝ) ≤ 2*(U.card:ℝ)^2 +
      ∑ s, (reps U s:ℝ)*reps C s := by exact_mod_cast weighted_holes A full c
  have size : 2*((C+C).card:ℝ)≤(C.card:ℝ)^2+2 := by exact_mod_cast core_support A c
  have q : ((univ\(C+C)).card:ℝ)+((C+C).card:ℝ)=Fintype.card G := by
    exact_mod_cast ((card_sdiff_add_card_eq_card (subset_univ (C+C))).trans card_univ)
  have k : (U.card:ℝ)+C.card=A.card := by exact_mod_cast card_sdiff_add_card_eq_card (show C⊆A from filter_subset ..)
  change 2*(A.card:ℝ)*U.card ≤ (A.card:ℝ)^2-2*Fintype.card G + 5*(U.card:ℝ)^2+2+_
  rw [←k]
  nlinarith only [holes,size,q]

#print axioms weighted_holes
#print axioms weighted_order
end Green33LongShift
