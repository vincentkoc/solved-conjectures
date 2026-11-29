import Green33LongShiftJointBudget

/-! In a cyclic group, only boundedly many shifts have bounded order. -/
namespace Green33LongShift
open Finset Green33AsymmetricGap Green33ReflectionRigidity Green33Multiplicity
open Green33SidonProfile Green33BipartiteEnergy Green33TranslateOverlap Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem translated_core (A : Finset G) (c s : G) :
    reps (reflectedPart A c) s=diffReps (reflectedPart A c) (s-c) := by
  rw [←card_reflectedPart,←finish_card]
  congr 1
  ext a
  simp only [reflectedPart,Finset.mem_filter]
  constructor
  · rintro ⟨⟨ax,ac⟩,sx,sr⟩
    exact ⟨⟨ax,ac⟩,by rwa [show a-(s-c)=c-(s-a) by abel],by rwa [show c-(a-(s-c))=s-a by abel]⟩
  · rintro ⟨⟨ax,ac⟩,x,sr⟩
    exact ⟨⟨ax,ac⟩,by rwa [show s-a=c-(a-(s-c)) by abel],by rwa [show c-(s-a)=a-(s-c) by abel]⟩

noncomputable def shortSums (c : G) (L : ℕ) := univ.filter fun s:G => addOrderOf (s-c)≤L

/-- The bound depends only on L. It also applies to translates of the set of short shifts. -/
theorem short_card [IsAddCyclic G] (c : G) (L : ℕ) : (shortSums c L).card≤L^2 := by
  let K (i:ℕ) := univ.filter fun t:G => (i+1)•t=0
  have maps (s:G) (hs:s∈shortSums c L) : s-c∈(range L).biUnion K := by
    let d := addOrderOf (s-c)
    have pos : 0<d := addOrderOf_pos _
    have le : d≤L := (mem_filter.mp hs).2
    refine mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [show d-1+1=d by omega]
    exact addOrderOf_nsmul_eq_zero _
  have bound := card_le_card_of_injOn (fun s => s-c) maps (sub_left_injective.injOn)
  have each (i:ℕ) (hi:i∈range L) : (K i).card≤L :=
    (IsAddCyclic.card_nsmul_eq_zero_le (α:=G) (Nat.succ_pos i)).trans (mem_range.mp hi)
  have z := (card_biUnion_le (s:=range L) (t:=K)).trans (sum_le_sum each)
  simpa [pow_two] using bound.trans z

theorem high_cost (A : Finset G) (full : A+A=univ) (c : G) (L : ℕ) :
    ((L:ℝ)-2)*(high (reflectedPart A c) c L).card ≤ gap A+unpaired A c+2 := by
  let C := reflectedPart A c
  let S := high C c L
  have cs : C⊆A := filter_subset ..
  have point (s:G) (hs:s∈S) : (L:ℝ)-2≤waste A s := by
    have lt : L<reps C s := (mem_filter.mp hs).2
    have d := disjoint_reps A C cs s
    have m := twice_unordered A s
    have h : L≤waste A s+2 := by dsimp only [waste];omega
    exact_mod_cast (show (L:ℤ)-2≤waste A s by omega)
  have cost := (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg
    (show S⊆univ.erase c from filter_subset ..) (fun s _ _ => Nat.cast_nonneg (α:=ℝ) (waste A s)))
  simpa only [sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ)] using cost.trans (off_waste A full c)

theorem residual_zero (A : Finset G) (c : G) : reps (A\reflectedPart A c) c=0 := by
  rw [←card_reflectedPart,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨ax,nx⟩ := mem_sdiff.mp a
  exact nx (mem_filter.mpr ⟨ax,(mem_sdiff.mp b).1⟩)

theorem split_mass [IsAddCyclic G] (A : Finset G) (c : G) (L D : ℕ)
    (cap : ∀ t:G, L<addOrderOf t → diffReps (reflectedPart A c) t≤D) :
    let C := reflectedPart A c
    let U := A\C
    (∑ s,reps U s*reps C s) ≤ L*U.card^2 + L^2*maxDifference A*U.card +
      D*(∑ s∈high C c L,reps U s) := by
  let C := reflectedPart A c
  let U := A\C
  let S := high C c L
  let B := shortSums c L
  let M := maxDifference A
  have cs : C⊆A := filter_subset ..
  have point (s:G) (_:s∈univ) : reps U s*reps C s≤L*reps U s+
      (if s∈B then M*U.card else 0)+(if s∈S then D*reps U s else 0) := by
    by_cases eq : s=c
    · subst s;have z : reps U c=0 := residual_zero A c
      rw [z,zero_mul];omega
    by_cases hi : L<reps C s
    · have hs : s∈S := mem_filter.mpr ⟨mem_erase.mpr ⟨eq,mem_univ _⟩,hi⟩
      rw [if_pos hs]
      by_cases bad : s∈B
      · rw [if_pos bad]
        have cm : reps C s≤M := by
          rw [translated_core]
          apply LE.le.trans (b:=diffReps A (s-c)) (card_le_card (filter_subset_filter _ (product_subset_product cs cs)))
          exact le_sup (mem_erase.mpr ⟨sub_ne_zero.mpr eq,mem_univ _⟩)
        have um : reps U s≤U.card := by rw [←card_reflectedPart];exact card_filter_le ..
        have z := Nat.mul_le_mul um cm
        nlinarith only [z,Nat.zero_le (L*reps U s),Nat.zero_le (D*reps U s)]
      · have ord : L<addOrderOf (s-c) := lt_of_not_ge fun h => bad (mem_filter.mpr ⟨mem_univ _,h⟩)
        have m : reps C s≤D := (translated_core A c s).le.trans (cap _ ord)
        rw [if_neg bad]
        nlinarith only [Nat.mul_le_mul_left (reps U s) m,Nat.zero_le (L*reps U s)]
    · have h := Nat.mul_le_mul_left (reps U s) (le_of_not_gt hi)
      nlinarith only [h,Nat.zero_le (if s∈B then M*U.card else 0),Nat.zero_le (if s∈S then D*reps U s else 0)]
  have total := sum_le_sum point
  have sumU : (∑ s,reps U s)=U.card^2 := by
    simpa [reps,pow_two] using sum_card_fiberwise_eq_card_filter (U ×ˢ U) (univ:Finset G) (fun p:G×G=>p.1+p.2)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sumU,←sum_filter,←sum_filter] at total
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum] at total
  change (∑ s,reps U s*reps C s)≤L*U.card^2+L^2*M*U.card+D*(∑ s∈S,reps U s)
  apply total.trans
  have h := Nat.mul_le_mul_right (M*U.card) (short_card c L)
  change B.card*(M*U.card)≤L^2*(M*U.card) at h
  nlinarith only [h]

#print axioms translated_core
#print axioms short_card
#print axioms high_cost
#print axioms residual_zero
#print axioms split_mass
end Green33LongShift
