import Green33OddResidualStructure

/-! Concentration of the two kinds of ordered pairs in the same subgroup coset. -/
namespace Green33Coset
open Finset Green33OddResidual Green33LongShift Green33AsymmetricGap
open Green33Multiplicity Green33ReflectionRigidity Green33SidonProfile
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def coset (H : AddSubgroup G) (v:G) : Finset G :=
  shift (H:Set G).toFinset v

theorem mem_coset {H : AddSubgroup G} {v s:G} : s∈coset H v ↔ s-v∈H := by
  simp [coset,mem_shift]

theorem card_coset (H : AddSubgroup G) (v:G) : (coset H v).card=Nat.card H := by
  rw [coset,shift,card_image_of_injective _ (add_right_injective v)]
  simp [Nat.card_eq_fintype_card]

def outside (K : Finset G) (c:G) := univ.erase c \ K

/-- At least seven eighths of the residual size appear as distinct good
targets in the sum of the dense coset with itself. -/
theorem good_targets (U Y : Finset G) (b:G) (H : AddSubgroup G)
    (hb:b∈good U Y) (many:15*U.card≤16*(good U Y).card)
    (fiber:∀ z∈good U Y,z-b∈H) :
    7*U.card≤8*(coset H (b+b)∩Y).card := by
  let B := good U Y
  have sub : B⊆U := filter_subset ..
  have lost : misses B Y b≤misses U Y b := card_le_card (filter_subset_filter _ sub)
  have loss : 16*misses U Y b≤U.card := (mem_filter.mp hb).2
  have total := translate_count B Y b
  have incl : shift B b∩Y⊆coset H (b+b)∩Y := by
    intro z hz
    obtain ⟨p,hp,e⟩ := mem_image.mp (mem_inter.mp hz).1
    refine mem_inter.mpr ⟨mem_coset.mpr ?_,(mem_inter.mp hz).2⟩
    change b+p=z at e
    rw [←e,show b+p-(b+b)=p-b by abel]
    exact fiber p hp
  have cmp := card_le_card incl
  change 15*U.card≤16*B.card at many
  omega

/-- If all of B lies in b+H, all its ordered sums are charged inside 2b+H. -/
theorem coset_pairs (B U : Finset G) (b:G) (H : AddSubgroup G) (sub:B⊆U)
    (fiber:∀ z∈B,z-b∈H) : B.card^2≤∑ s∈coset H (b+b),reps U s := by
  let K := coset H (b+b)
  have inc : B ×ˢ B⊆(U ×ˢ U).filter (fun p:G×G => p.1+p.2∈K) := by
    rintro ⟨z,w⟩ h
    obtain ⟨hz,hw⟩ := mem_product.mp h
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨sub hz,sub hw⟩,mem_coset.mpr ?_⟩
    change z+w-(b+b)∈H
    rw [show z+w-(b+b)=(z-b)+(w-b) by abel]
    exact H.add_mem (fiber z hz) (fiber w hw)
  have count := card_le_card inc
  rw [card_product,←sum_card_fiberwise_eq_card_filter (U ×ˢ U) K (fun p:G×G=>p.1+p.2)] at count
  simpa only [pow_two,reps] using count


/-- The center and the coset carrying the residual sums are disjoint. The sum-pair
budget left over after this coset pays for both residual and core pairs. -/
theorem charge_bound (A : Finset G) (full : A+A=univ) (c b:G) (H : AddSubgroup G)
    (apart:b+b-c∉H)
    (fiber:∀ z∈good (A\reflectedPart A c) (target A c),z-b∈H) :
    let U := A\reflectedPart A c
    let B := good U (target A c)
    let K := coset H (b+b)
    let J := K∩target A c
    (63:ℝ)/64*U.card*J.card+(B.card:ℝ)^2+(∑ s∈outside K c,(waste A s:ℝ)) ≤
      gap A+U.card+2+2*(Nat.card H) := by
  let C := reflectedPart A c
  let U := A\C
  let B := good U (target A c)
  let K := coset H (b+b)
  let J := K∩target A c
  let T := univ.erase c
  have sub : K⊆T := by
    intro s hs
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    apply apart
    simpa only [neg_sub] using H.neg_mem (mem_coset.mp hs)
  have pair := coset_pairs B U b H (filter_subset ..) fiber
  have pairR : (B.card:ℝ)^2≤∑ s∈K,(reps U s:ℝ) := by exact_mod_cast pair
  have big (s:G) (hs:s∈J) : (63:ℝ)/64*U.card≤reps C s := by
    have cmp : 63*U.card≤64*reps C s := (mem_filter.mp (mem_inter.mp hs).2).2
    have cmpR : 63*(U.card:ℝ)≤64*reps C s := by exact_mod_cast cmp
    linarith
  have weight := (sum_le_sum big).trans (sum_le_sum_of_subset_of_nonneg
    (show J⊆K from inter_subset_left) (fun s _ _ => Nat.cast_nonneg (α:=ℝ) (reps C s)))
  rw [sum_const,nsmul_eq_mul] at weight
  have per (s:G) (_:s∈K) : (reps C s:ℝ)+reps U s≤waste A s+2 := by
    have one := disjoint_reps A C (filter_subset ..) s
    have two := twice_unordered A s
    have z : reps C s+reps U s≤waste A s+2 := by
      dsimp only [waste];change reps C s+reps U s≤_ at one;omega
    exact_mod_cast z
  have costs := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at costs
  have split := sum_sdiff (f:=fun s:G=>(waste A s:ℝ)) sub
  change (∑ s∈outside K c,(waste A s:ℝ))+(∑ s∈K,(waste A s:ℝ))= _ at split
  have all := off_waste A full c
  change (∑ s∈T,(waste A s:ℝ))≤gap A+U.card+2 at all
  have kc : (K.card:ℝ)=Nat.card H := by exact_mod_cast card_coset H (b+b)
  change (63:ℝ)/64*U.card*J.card+(B.card:ℝ)^2+(∑ s∈outside K c,(waste A s:ℝ)) ≤ _
  nlinarith only [weight,pairR,costs,split,all,kc]

#print axioms charge_bound
#print axioms good_targets
#print axioms coset_pairs
end Green33Coset
