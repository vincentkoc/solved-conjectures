import Green33OddResidualStructure

/-! A symmetric core with holes has an explicit off-center pair budget.
Every nonzero shift spends its distinct translated pairs from this budget. -/
namespace Green33CoreDefect
open Finset Green33LongShift Green33AsymmetricGap Green33Multiplicity
open Green33ReflectionRigidity Green33SidonProfile Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Removing the cost of the central representations leaves only two units
of slack per hole in the sumset. -/
theorem partial_budget (C : Finset G) (c:G) (stable:reflectedPart C c=C) :
    (∑ s∈univ.erase c,(waste C s:ℝ)) ≤
      (C.card:ℝ)^2-2*Fintype.card G+2*(univ\(C+C)).card+2 := by
  have pt (s:G) (_:s∈univ) : waste C s+(if s∈C+C then 2 else 0)≤2*unorderedReps C s := by
    dsimp only [waste]
    split_ifs with h
    · have := positive_pair C h;omega
    · omega
  have sum:=sum_le_sum pt
  rw [sum_add_distrib,←sum_filter,←mul_sum,pair_mass] at sum
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  have diag:=twice_unordered C c
  have bal:=missing_balance C c
  have zero : unpaired C c=0 := by simp [unpaired,stable]
  have cent : C.card≤waste C c+2 := by
    dsimp only [waste];omega
  have all:=sum_erase_add univ (waste C) (mem_univ c)
  have q := (card_sdiff_add_card_eq_card (subset_univ (C+C))).trans card_univ
  have pairs : 2*(C.card+1).choose 2=C.card^2+C.card := by
    apply Nat.cast_injective (R:=ℝ);push_cast [Nat.cast_choose_two];ring
  have fin : (∑ s∈univ.erase c,waste C s)+2*Fintype.card G≤C.card^2+2*(univ\(C+C)).card+2 := by omega
  have rr : (∑ s∈univ.erase c,(waste C s:ℝ))+2*Fintype.card G ≤
      (C.card:ℝ)^2+2*(univ\(C+C)).card+2 := by exact_mod_cast fin
  linarith

omit [Fintype G] in
/-- For any nonzero shift, two distinct starts give two distinct unordered
representations at their crossed sum. This bound tolerates holes in C+C. -/
theorem start_surplus (C : Finset G) (s t:G) (nt:t≠0) :
    (shiftedPairs C t s).card≤2*waste C s := by
  rcases (shiftedPairs C t s).eq_empty_or_nonempty with hz|⟨⟨x,y⟩,hp⟩
  · simp [hz]
  obtain ⟨xy,sum⟩:=mem_filter.mp hp
  obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp xy
  obtain ⟨ax,sx⟩:=mem_filter.mp hx
  obtain ⟨ay,sy⟩:=mem_filter.mp hy
  change x+y-t=s at sum
  have two : 1<unorderedReps C s := by
    apply one_lt_card.mpr
    refine ⟨Sym2.mk x (y-t),mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ax,sy⟩,?_⟩,
      Sym2.mk (x-t) y,mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨sx,ay⟩,?_⟩,?_⟩
    · change x+(y-t)=s;rw [←sum];abel
    · change (x-t)+y=s;rw [←sum];abel
    · intro eq
      rcases Sym2.eq_iff.mp eq with h|h
      · exact nt (by simpa using h.1.symm)
      · exact ne h.1
  have le:=shifted_le C t s
  have cap:=twice_unordered C s
  dsimp only [waste];omega

theorem partial_difference (C : Finset G) (c t:G) (stable:reflectedPart C c=C) (nt:t≠0) :
    let d := (diffReps C t:ℝ)
    d*(d-2)≤2*((C.card:ℝ)^2-2*Fintype.card G+2*(univ\(C+C)).card+2) := by
  let B := starts C t
  let X (s:G) := (shiftedPairs C t s).card
  have all : (∑ s,X s)=B.card*B.card-B.card := by
    simpa [X,B,shiftedPairs,offDiag_card] using
      sum_card_fiberwise_eq_card_filter B.offDiag (univ:Finset G) (fun p:G×G=>p.1+p.2-t)
  have cent : X c≤B.card := by
    apply card_le_card_of_injOn Prod.fst _ (first_inj C t c)
    exact fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1
  have others:=sum_le_sum (s:=univ.erase c) (fun s _=>start_surplus C s t nt)
  rw [←mul_sum] at others
  have eq:=sum_erase_add univ X (mem_univ c)
  rw [all] at eq
  change (∑ s∈univ.erase c,X s)≤_ at others
  have raw : B.card*B.card≤2*(∑ s∈univ.erase c,waste C s)+2*B.card := by
    have := Nat.le_mul_self B.card;omega
  have r : (B.card:ℝ)^2≤2*(∑ s∈univ.erase c,(waste C s:ℝ))+2*B.card := by
    rw [pow_two];exact_mod_cast raw
  have size : B.card=diffReps C t := finish_card C t
  rw [size] at r
  dsimp only
  nlinarith only [r,partial_budget C c stable]

#print axioms partial_budget
#print axioms start_surplus
#print axioms partial_difference
end Green33CoreDefect
