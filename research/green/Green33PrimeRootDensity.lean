import Green33SquareFiberReadout
/-! At a fixed odd prime factor the square sizes with bounded defect are
sparse in their square roots, uniformly over the finite abelian groups. -/
namespace Green33SquareRootSieve
open Finset Filter Green33AbelianDefect Green33CoreSpectrum
open scoped Classical Topology

noncomputable def rootPrimeCount (H a p V b:ℕ):ℕ:=((range V).filter fun v=>occursAt H p (a*(v+b)^2)).card

/-- For any positive block width there is a fixed initial loss. At most
one sufficiently late root per block is allowed for each sign pattern. -/
theorem prime_blocks (H a:ℕ) (ap:0 < a) {p:ℕ} (prime:p.Prime) (odd:Odd p) (D:ℕ) (dp:0 < D) :
    let pn:ℕ+:=⟨p,prime.pos⟩
    let C:=Fintype.card (Finset (Freq (ZMod pn)))
    ∃ N:ℕ,∀ V b:ℕ,rootPrimeCount H a p V b ≤ N+C*(V/D) := by
  classical
  let pn:ℕ+:=⟨p,prime.pos⟩
  let P:=Finset (Freq (ZMod pn))
  let half:=cyclic_half pn odd
  let W:ℝ:=Fintype.card (Freq (ZMod pn))*(((H:ℝ)+6)/2)
  let good (S:P):ℕ→Prop:=nearInteger ((Real.sqrt (a:ℝ):ℂ)*mask (pattern S) 1) (mask (offset half S) 1) W
  have wn:0 ≤ W:=by dsimp [W];positivity
  have nz:(1:ZMod pn)≠0:=by
    have ep:1 < Fintype.card (ZMod pn):=by rw [ZMod.card];exact prime.one_lt
    haveI:Nontrivial (ZMod pn):=Fintype.one_lt_card_iff_nontrivial.mp ep
    exact one_ne_zero
  have each (S:P):∃ M:ℕ,∀ V b:ℕ,((range V).filter (fun v=>good S (v+b))).card ≤ M+V/D+1 := by
    have it:=mask_integrals S half 1 nz
    have radical:IsIntegral ℤ (Real.sqrt (a:ℝ):ℂ) := by
      refine .of_pow (by decide : 0 < 2) ?_
      rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
      exact isIntegral_natCast _
    exact block_count _ _ W wn (radical.mul it.1) it.2 D dp
  choose M fits using each
  obtain ⟨L,readout⟩:=class_readout H a ap prime odd
  refine ⟨L+∑ S:P,(M S+1),fun V b=>?_⟩
  let candidates (S:P):=(range V).filter (fun v=>good S (v+b))
  have sub:(range V).filter (fun v=>occursAt H p (a*(v+b)^2))⊆range L∪univ.biUnion candidates := by
    intro v mem
    obtain ⟨idx,ex⟩:=mem_filter.mp mem
    by_cases early:v+b < L
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · obtain ⟨S,hit⟩:=readout (v+b) (le_of_not_gt early) ex
      exact mem_union_right _ (mem_biUnion.mpr ⟨S,mem_univ _,mem_filter.mpr ⟨idx,hit⟩⟩)
  have raw:rootPrimeCount H a p V b ≤ L+∑ S:P,(candidates S).card := by
    apply (card_le_card sub).trans
    exact (card_union_le ..).trans (by rw [card_range];exact Nat.add_le_add_left (card_biUnion_le ..) _)
  have sum:(∑ S:P,(candidates S).card) ≤ ∑ S:P,((M S+1)+(V/D)) := by
    exact sum_le_sum (fun S _=>(fits S V b).trans (by omega))
  rw [sum_add_distrib] at sum
  simp only [sum_const,card_univ,nsmul_eq_mul] at sum
  exact raw.trans (by simpa [P,pn,add_assoc] using Nat.add_le_add_left sum L)

/-- Every interval of V successive roots has vanishing witness proportion as V grows,
at a fixed odd prime divisor and fixed positive squareclass multiplier. -/
theorem prime_density (H a:ℕ) (ap:0 < a) (b:ℕ→ℕ) {p:ℕ} (prime:p.Prime) (odd:Odd p) :
    Tendsto (fun V:ℕ=>(rootPrimeCount H a p V (b V):ℝ)/V) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let pn:ℕ+:=⟨p,prime.pos⟩
  let C:=Fintype.card (Finset (Freq (ZMod pn)))
  obtain ⟨D,large⟩:=exists_nat_gt ((2*C:ℝ)/ε+1)
  have dp:0 < D:=by
    by_contra! none
    have pos:0 ≤ (2*C:ℝ)/ε:=by positivity
    have dz:D=0:=by omega
    rw [dz,Nat.cast_zero] at large;linarith
  obtain ⟨N,block⟩:=prime_blocks H a ap prime odd D dp
  have beyond:∀ᶠ V:ℕ in atTop,2*N/ε < (V:ℝ):=tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [beyond,eventually_ge_atTop 1] with V late non
  have vp:0 < (V:ℝ):=by exact_mod_cast non
  have c:(C:ℝ) ≤ (ε/2)*D := by
    have b:= (div_lt_iff₀ ep).mp (show (2*C:ℝ)/ε < D by linarith only [large])
    linarith
  have bulk:=mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) (V/D))
  have div:((D:ℝ)*((V/D:ℕ):ℝ)) ≤ V:=by exact_mod_cast (Nat.mul_div_le V D)
  have factor:=mul_le_mul_of_nonneg_left div (show 0 ≤ ε/2 by positivity)
  have bd:(rootPrimeCount H a p V (b V):ℝ) ≤ N+C*((V/D:ℕ):ℝ):=by exact_mod_cast block V (b V)
  have sm:=(div_lt_iff₀ ep).mp late
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) vp.le)]
  apply (div_lt_iff₀ vp).mpr
  nlinarith only [bulk,factor,sm,bd]

#print axioms prime_blocks
#print axioms prime_density
end Green33SquareRootSieve
