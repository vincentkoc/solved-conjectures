import Green33CosetCharge

/-! Distinct labels in a single core coset spend ordered pairs outside the
coset containing most residual sums. -/
namespace Green33Coset
open Finset Green33OddResidual Green33LongShift Green33AsymmetricGap Green33Multiplicity
open Green33ReflectionRigidity Green33SidonProfile Green33TailEnergy
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- All distinct pairs in Z contribute to the translate c+H away from c.
This translate is disjoint from the charged coset v+H. -/
theorem section_cost (A Z : Finset G) (c v:G) (H : AddSubgroup G)
    (apart:v-c∉H) (sub:Z⊆reflectedPart A c) (fiber:∀ a∈Z,∀ b∈Z,a-b∈H) :
    (Z.card:ℝ)^2-Z.card ≤ (∑ s∈outside (coset H v) c,(waste A s:ℝ))+2*(Nat.card H) := by
  let C := reflectedPart A c
  let K := coset H v
  let O := outside K c
  let T := O∩coset H c
  let P := (C ×ˢ C).filter fun p:G×G => p.1+p.2∈T
  have count : Z.offDiag.card≤P.card := by
    apply card_le_card_of_injOn (fun p:G×G=>(p.1,c-p.2))
    · rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hp
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨sub ha,(reflect_mem_iff A c b).mpr (sub hb)⟩,?_⟩
      let s := a+(c-b)
      have e : s-c=a-b := by dsimp [s];abel
      have sc : s∈coset H c := mem_coset.mpr (e ▸ fiber a ha b hb)
      have away : s≠c := by intro eq;apply ne;apply sub_eq_zero.mp;rw [←e,eq,sub_self]
      have outsideK : s∉K := by
        intro hv
        apply apart
        have diff := H.sub_mem (mem_coset.mp sc) (mem_coset.mp hv)
        convert diff using 1
        abel
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨away,mem_univ _⟩,outsideK⟩,sc⟩
    · intro p _ q _ eq
      change (p.1,c-p.2)=(q.1,c-q.2) at eq
      exact Prod.ext (Prod.mk.inj eq).1 (sub_right_injective (Prod.mk.inj eq).2)
  have sel : P.card=∑ s∈T,reps C s :=
    (sum_card_fiberwise_eq_card_filter (C ×ˢ C) T (fun p:G×G=>p.1+p.2)).symm
  rw [sel,offDiag_card] at count
  have cnt : (Z.card:ℝ)^2-Z.card≤∑ s∈T,(reps C s:ℝ) := by
    rw [pow_two,←Nat.cast_mul,←Nat.cast_sub (Nat.le_mul_self _)]
    exact_mod_cast count
  have cost (s:G) (_:s∈T) : (reps C s:ℝ)≤waste A s+2 := by
    have a := disjoint_reps A C (filter_subset ..) s
    have b := twice_unordered A s
    have z : reps C s≤waste A s+2 := by dsimp only [waste];omega
    exact_mod_cast z
  have paid := sum_le_sum cost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at paid
  have mass := sum_le_sum_of_subset_of_nonneg (show T⊆O from inter_subset_left)
    (fun s _ _ => Nat.cast_nonneg (α:=ℝ) (waste A s))
  have cap : (T.card:ℝ)≤Nat.card H := by
    exact_mod_cast (card_le_card (show T⊆coset H c from inter_subset_right)).trans_eq (card_coset H c)
  linarith only [cnt,paid,mass,cap]

#print axioms section_cost
end Green33Coset
