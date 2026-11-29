import Green33AllMultiplesRepair

/-! Count the positive orders attaining the repaired coefficient.
The seed may miss any number of strict sums. -/
namespace Green33AllCofactorRepair
open Finset Filter Green33ApproximateCovers Green33StrictReduction
open scoped Pointwise

def goodAt (N : ℕ+) (c ε : ℝ) : Prop :=
  ∃ B:Finset (ZMod N),B+B=univ ∧ |(B.card:ℝ)/Real.sqrt N-c|<ε

noncomputable def ordinaryGoodOrders (c ε : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun n=>∃ hn:0<n,goodAt ⟨n,hn⟩ c ε

/-- A complete seed needs no repair. A seed with missing strict sums reuses
one original direction for the high digit of the repair. -/
noncomputable def repairedCost {M : ℕ+} (A : Finset (ZMod M)) : ℝ :=
  if (strictSums A)ᶜ.card=0 then (A.card:ℝ)
  else (A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card

theorem seed_ratio_with_repairs {M : ℕ+} (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (ε : ℝ) (eps : 0 < ε) :
    ∀ᶠ N : ℕ+ in atTop, M.val∣N.val → ∃ B : Finset (ZMod N), StrictCover B ∧
      |(B.card:ℝ)/Real.sqrt N-repairedCost A/Real.sqrt M| < ε := by
  by_cases empty : (strictSums A)ᶜ.card=0
  · have complete : StrictCover A := by
      intro x
      apply mem_strictSums.mp
      by_contra absent
      have pos := card_pos.mpr (show (strictSums A)ᶜ.Nonempty from ⟨x,mem_compl.mpr absent⟩)
      omega
    simpa only [repairedCost,if_pos empty] using Green33SeedMultiples.seed_ratio complete ε eps
  simpa only [repairedCost,if_neg empty] using repaired_strict_ratio A nonempty (Nat.pos_of_ne_zero empty) ε eps

theorem strict_repaired_count {M : ℕ+} (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (ε : ℝ) (eps : 0<ε) :
    ∃ C:ℕ,∀ X:ℕ,X/M.val≤(Green33DenseModulus.goodOrders (repairedCost A/Real.sqrt M) ε X).card+C := by
  classical
  let c:=repairedCost A/Real.sqrt M
  obtain ⟨J,all⟩:=eventually_atTop.mp (seed_ratio_with_repairs A nonempty ε eps)
  refine ⟨J.val,?_⟩
  intro X
  let f:ℕ↪ℕ:=⟨(M.val*·),fun _ _ eq=>Nat.eq_of_mul_eq_mul_left M.pos eq⟩
  have sub : (Ico J.val (X/M.val+1)).map f⊆Green33DenseModulus.goodOrders c ε X := by
    intro m hm
    obtain ⟨l,hl,rfl⟩:=mem_map.mp hm
    obtain ⟨lo,hi⟩:=mem_Ico.mp hl
    let N:ℕ+:=⟨M.val*l,Nat.mul_pos M.pos (J.pos.trans_le lo)⟩
    have large : J≤N:=lo.trans (Nat.le_mul_of_pos_left _ M.pos)
    obtain ⟨B,full,close⟩:=all N large (dvd_mul_right ..)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,N.pos,B,full,close⟩
    change M.val*l<X+1
    have p:=(Nat.le_div_iff_mul_le M.pos).mp (show l≤X/M.val by omega)
    exact Nat.lt_succ_of_le (by simpa [Nat.mul_comm] using p)
  have cap:=card_le_card sub
  rw [card_map,Nat.card_Ico] at cap
  change X/M.val≤(Green33DenseModulus.goodOrders c ε X).card+J.val
  omega

theorem repaired_count {M : ℕ+} (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (missing : 0<(strictSums A)ᶜ.card) (ε : ℝ) (eps : 0<ε) :
    ∃ C:ℕ,∀ X:ℕ,X/M.val≤(ordinaryGoodOrders
      (((A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card)/Real.sqrt M) ε X).card+C := by
  classical
  obtain ⟨C,cap⟩ := strict_repaired_count A nonempty ε eps
  refine ⟨C,fun X => ?_⟩
  rw [repairedCost,if_neg (Nat.ne_of_gt missing)] at cap
  apply (cap X).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro n hn
  obtain ⟨range,positive,B,full,close⟩ := mem_filter.mp hn
  have ordinary {N : ℕ+} (T : Finset (ZMod N)) (hT : StrictCover T) : T+T=univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨s,hs,t,ht,_,eq⟩ := hT z
    exact mem_add.mpr ⟨s,hs,t,ht,eq⟩
  exact mem_filter.mpr ⟨range,positive,B,ordinary (N:=⟨n,positive⟩) B full,close⟩

#print axioms seed_ratio_with_repairs
#print axioms strict_repaired_count
#print axioms repaired_count
end Green33AllCofactorRepair
