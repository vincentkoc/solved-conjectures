import Green33CosetSections

/-! Localization of the ordered pair count from the starts of a long shift. -/
namespace Green33Coset
open Finset Green33LongShift Green33AsymmetricGap Green33Multiplicity
open Green33ReflectionRigidity Green33SidonProfile Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- For a shift of order above 256, every off-target ordered pair costs
at least 100/101 of a unit of twice the unordered surplus. -/
theorem long_local (A K : Finset G) (c t:G) (away:c∉K) (long:256<addOrderOf t) :
    let C := reflectedPart A c
    let D := diffReps C t
    (D:ℝ)^2-2*D ≤ (∑ s∈K,((shiftedPairs C t s).card:ℝ))+
      1.01*(∑ s∈outside K c,(waste A s:ℝ)) := by
  let C := reflectedPart A c
  let B := starts C t
  let X (s:G) := (shiftedPairs C t s).card
  let O := outside K c
  let T := univ.erase c
  have cs : C⊆A := filter_subset ..
  have rate (s:G) (_:s∈O) : (X s:ℝ)≤1.01*waste A s := by
    have cnt : 100*X s≤101*waste A s := by
      by_cases small : reps C s≤256
      · have one := low_shift C t s (small.trans_lt long)
        have two : unorderedReps C s≤unorderedReps A s := card_le_card (filter_subset_filter _ (sym2_mono cs))
        dsimp only [X,waste]
        omega
      · have one := shifted_le C t s
        have two := disjoint_reps A C cs s
        have three := twice_unordered A s
        dsimp only [X,waste];omega
    have realCount : 100*(X s:ℝ)≤101*waste A s := by exact_mod_cast cnt
    linarith
  have loc := sum_le_sum rate
  rw [←mul_sum] at loc
  have inc : K⊆T := by intro s hs;exact mem_erase.mpr ⟨fun e=>away (e ▸ hs),mem_univ _⟩
  have all : (∑ s,X s)=B.card*B.card-B.card := by
    simpa [X,B,shiftedPairs,offDiag_card] using
      sum_card_fiberwise_eq_card_filter B.offDiag (univ:Finset G) (fun p:G×G=>p.1+p.2-t)
  have cent : X c≤B.card := by
    apply card_le_card_of_injOn Prod.fst _ (first_inj C t c)
    exact fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1
  have split := sum_sdiff (f:=X) inc
  have tot := sum_erase_add univ X (mem_univ c)
  rw [all] at tot
  change (∑ s∈O,X s)+(∑ s∈K,X s)=∑ s∈T,X s at split
  change (∑ s∈T,X s)+X c=_ at tot
  have n : B.card*B.card ≤ (∑ s∈K,X s)+(∑ s∈O,X s)+2*B.card := by
    have p:=Nat.le_mul_self B.card;omega
  have nr : (B.card:ℝ)^2≤(∑ s∈K,(X s:ℝ))+(∑ s∈O,(X s:ℝ))+2*B.card := by
    rw [pow_two];exact_mod_cast n
  have eq : B.card=diffReps C t := finish_card C t
  change (diffReps C t:ℝ)^2-2*diffReps C t ≤ (∑ s∈K,(X s:ℝ))+1.01*(∑ s∈O,(waste A s:ℝ))
  rw [←eq]
  linarith only [nr,loc]

/-- Once the first start is fixed, all partners contributing to a specified
coset lie in one core section. -/
theorem row_cost (A : Finset G) (c t v:G) (H : AddSubgroup G) (apart:v-c∉H) (a:G) :
    let B := starts (reflectedPart A c) t
    let Z := B.filter fun b=>a+b-t∈coset H v
    (Z.card:ℝ)^2-Z.card≤(∑ s∈outside (coset H v) c,(waste A s:ℝ))+2*(Nat.card H) := by
  apply section_cost _ _ _ _ _ apart ((filter_subset ..).trans (filter_subset ..))
  intro b hb d hd
  have x := mem_coset.mp (mem_filter.mp hb).2
  have y := mem_coset.mp (mem_filter.mp hd).2
  convert H.sub_mem x y using 1
  abel


omit [Fintype G] in
/-- A uniform cap on the number of partners of each start controls all
distinct ordered start pairs hitting K. -/
theorem sum_rows (C K : Finset G) (t:G) (m:ℝ)
    (bound:∀ a∈starts C t,((starts C t).filter fun b=>a+b-t∈K).card≤m) :
    (∑ s∈K,((shiftedPairs C t s).card:ℝ)) ≤ (diffReps C t:ℝ)*m := by
  let B := starts C t
  let f (p:G×G) := p.1+p.2-t
  have sub : B.offDiag⊆B ×ˢ B := by
    intro p hp
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
    exact mem_product.mpr ⟨ha,hb⟩
  have cnt : (∑ s∈K,(shiftedPairs C t s).card)≤∑ a∈B,(B.filter fun b=>a+b-t∈K).card := by
    change (∑ s∈K,(B.offDiag.filter fun p=>f p=s).card)≤_
    rw [sum_card_fiberwise_eq_card_filter B.offDiag K f]
    refine (card_le_card (filter_subset_filter _ sub)).trans_eq ?_
    simp only [card_eq_sum_ones,sum_filter,sum_product,f]
  have nr : (∑ s∈K,((shiftedPairs C t s).card:ℝ))≤
      ∑ a∈B,((B.filter fun b=>a+b-t∈K).card:ℝ) := by exact_mod_cast cnt
  have lim := nr.trans (sum_le_sum bound)
  have eq : B.card=diffReps C t := finish_card C t
  simpa only [sum_const,nsmul_eq_mul,←eq] using lim

#print axioms sum_rows
#print axioms long_local
#print axioms row_cost
end Green33Coset
