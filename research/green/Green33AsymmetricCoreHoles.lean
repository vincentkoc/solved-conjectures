import Green33AsymmetricDifferenceCap

/-! Covering the missing sums of a symmetric core with unpaired labels. -/
namespace Green33AsymmetricGap
open Finset Green33SidonProfile Green33ReflectionRigidity Green33Multiplicity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Each occupied sum needs an unordered pair and the center needs at least
half the core's labels in pairs. This bound allows holes. -/
theorem core_support (A : Finset G) (c : G) :
    let C := reflectedPart A c
    2*(C+C).card≤C.card^2+2 := by
  let C := reflectedPart A c
  have allC : reflectedPart C c=C := by
    ext x
    exact mem_filter.trans (and_iff_left_of_imp (reflect_mem_iff A c x).mpr)
  have p := twice_unordered C c
  rw [←card_reflectedPart,allC] at p
  have needed : ((C+C).erase c).card ≤ ∑ z∈univ.erase c,unorderedReps C z := by
    calc
      _ = ∑ _ ∈(C+C).erase c,(1:ℕ) := by simp
      _ ≤ ∑ z∈(C+C).erase c,unorderedReps C z := sum_le_sum fun z hz => positive_pair C (mem_erase.mp hz).2
      _ ≤ _ := sum_le_sum_of_subset (erase_subset_erase _ (subset_univ _))
  have big := sum_erase_add univ (fun z => unorderedReps C z) (mem_univ c)
  rw [pair_mass] at big
  have pairs : 2*(C.card+1).choose 2=C.card^2+C.card := by
    apply Nat.cast_injective (R:=ℝ);push_cast [Nat.cast_choose_two];ring
  have drop : (C+C).card≤((C+C).erase c).card+1 := by
    by_cases hc : c∈C+C
    · exact (card_erase_add_one hc).symm.le
    · simp [erase_eq_of_notMem hc]
  change 2*(C+C).card≤C.card^2+2
  omega

/-- A hole of C+C and its reflection must both be supplied by the other labels.
Opposite mixed translates meet in at most D points as no two unpaired labels are partners. -/
theorem core_holes (A : Finset G) (full : A+A=univ) (c : G) (D : ℕ)
    (cap : ∀ t≠0,diffReps A t≤D) :
    let C := reflectedPart A c
    (univ\(C+C)).card≤(unpaired A c)^2*(D+2) := by
  let C := reflectedPart A c
  let U := A\C
  let Y := U+U
  let H := univ\(C+C)
  let f (z:G) := c+c-z
  let X (p:G×G) := univ.filter (fun z => z-p.1∈C ∧ z-(c-p.2)∈C)
  have cs : C⊆A := filter_subset ..
  have flip (z) (hz:z∈H) : f z∈H := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro add
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp add
    apply (mem_sdiff.mp hz).2
    refine mem_add.mpr ⟨c-a,(reflect_mem_iff A c a).mpr ha,c-b,(reflect_mem_iff A c b).mpr hb,?_⟩
    change a+b=c+c-z at eq
    linear_combination (norm:=abel) -eq
  have mixed (z) (hz:z∈H) (ny:z∉Y) : ∃ a∈U,z-a∈C := by
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (show z∈A+A from full ▸ mem_univ _)
    by_cases ca : a∈C <;> by_cases cb : b∈C
    · exact ((mem_sdiff.mp hz).2 (mem_add.mpr ⟨a,ca,b,cb,e⟩)).elim
    · exact ⟨b,mem_sdiff.mpr ⟨hb,cb⟩,by simpa [←e] using ca⟩
    · exact ⟨a,mem_sdiff.mpr ⟨ha,ca⟩,by simpa [←e] using cb⟩
    · exact (ny (mem_add.mpr ⟨a,mem_sdiff.mpr ⟨ha,ca⟩,b,mem_sdiff.mpr ⟨hb,cb⟩,e⟩)).elim
  have sub : H⊆(Y∪Y.image f)∪(U ×ˢ U).biUnion X := by
    intro z hz
    by_cases h : z∈Y∪Y.image f
    · exact mem_union_left _ h
    have ny : z∉Y := fun y => h (mem_union_left _ y)
    have nf : f z∉Y := fun y => h (mem_union_right _ (mem_image.mpr ⟨f z,y,by dsimp [f];abel⟩))
    obtain ⟨a,ha,left⟩ := mixed z hz ny
    obtain ⟨b,hb,right⟩ := mixed (f z) (flip z hz) nf
    apply mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩)
    refine mem_filter.mpr ⟨mem_univ _,left,?_⟩
    have := (reflect_mem_iff A c (f z-b)).mpr right
    rwa [show c-(f z-b)=z-(c-b) by dsimp [f];abel] at this
  have mass (p:G×G) (hp:p∈U ×ˢ U) : (X p).card≤D := by
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have neq : c-(a+b)≠0 := by
      intro e
      have ab := sub_eq_zero.mp e
      apply (mem_sdiff.mp ha).2
      exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,by rw [ab];simpa using (mem_sdiff.mp hb).1⟩
    refine LE.le.trans (b:=diffReps A (c-(a+b))) ?_ (cap _ neq)
    apply card_le_card_of_injOn (fun z => (z-a,z-(c-b)))
    · intro z m
      obtain ⟨_,l,r⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_product.mpr ⟨cs l,cs r⟩,by dsimp;abel⟩
    · intro z _ v _ eq
      have e := congrArg (fun p:G×G=>p.1) eq
      exact sub_left_injective e
  have b := (card_le_card sub).trans (card_union_le ..)
  have u := card_union_le Y (Y.image f)
  have y : Y.card≤U.card^2 := by simpa [Y,pow_two] using (card_add_le (s:=U) (t:=U))
  have image := card_image_le (f:=f) (s:=Y)
  have many := (card_biUnion_le (s:=U ×ˢ U) (t:=X)).trans (sum_le_sum mass)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_product] at many
  change H.card≤U.card^2*(D+2)
  simp only [pow_two,Nat.mul_add] at *
  omega

/-- Removing the unpaired labels gives a finite order deficit, uniformly in the center. -/
theorem core_order (A : Finset G) (full : A+A=univ) (c : G) (D : ℕ)
    (cap : ∀ t≠0,diffReps A t≤D) :
    let u := (unpaired A c:ℝ)
    let k := (A.card:ℝ)
    2*k*u ≤ k^2-2*Fintype.card G+(2*D+5:ℝ)*u^2+2 := by
  let C := reflectedPart A c
  have support : 2*((C+C).card:ℝ)≤(C.card:ℝ)^2+2 := by exact_mod_cast core_support A c
  have holes : ((univ\(C+C)).card:ℝ)≤(unpaired A c:ℝ)^2*(D+2) := by exact_mod_cast core_holes A full c D cap
  have allC : ((univ\(C+C)).card:ℝ)+((C+C).card:ℝ)=Fintype.card G := by
    exact_mod_cast ((card_sdiff_add_card_eq_card (subset_univ (C+C))).trans card_univ)
  have count : (unpaired A c:ℝ)+C.card=A.card := by rw [card_reflectedPart];exact_mod_cast missing_balance A c
  dsimp only
  rw [←count]
  nlinarith only [support,holes,allC]

#print axioms core_support
#print axioms core_holes
#print axioms core_order
end Green33AsymmetricGap
