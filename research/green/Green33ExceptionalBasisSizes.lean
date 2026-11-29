import Green33ExceptionalOrderSieve

/-! Translate the all-order sieve to the natural density of exact basis
sizes that can witness a rounded asymmetric exception. -/
namespace Green33OrderSieve
open Finset Filter Green33LongShift Green33ReflectionRigidity
open scoped Classical Topology Pointwise

def eligibleSize (k:ℕ) : Prop :=
  ∃ q:ℕ+,∃ A:Finset (ZMod q),A.card=k ∧ A+A=univ ∧
    k≤⌈Real.sqrt (2*(q:ℝ))⌉₊ ∧ ∀ c,reflectedPart A c≠A

noncomputable def sizeCount (K:ℕ) : ℕ := ((range K).filter eligibleSize).card

/-- The order bound and the ceiling inequality leave at most two sizes per
exceptional order, even in the finite initial range. -/
theorem size_comparison (K:ℕ):sizeCount K≤2*exceptionCount (K^2+2) := by
  classical
  let E:=(range (K^2+2)).filter roundedException
  let budget (n:ℕ):=⌈Real.sqrt (2*((n+1:ℕ):ℝ))⌉₊
  have sub:(range K).filter eligibleSize⊆E.image budget∪E.image (fun n=>budget n-1) := by
    intro k hk
    obtain ⟨idx,q,A,hk,full,rounded,asym⟩:=mem_filter.mp hk
    have small:k<K:=mem_range.mp idx
    have order:=order_bound A full
    rw [ZMod.card,hk] at order
    have kp:0<k := by
      by_contra! zero
      have empty:=card_eq_zero.mp (show A.card=0 by omega)
      have z:(0:ZMod q)∈A+A:=full ▸ mem_univ _
      simp [empty] at z
    have rord:2*(q:ℝ)≤(k:ℝ)^2+2 := by exact_mod_cast order
    have kr:(1:ℝ)≤k := by exact_mod_cast kp
    have less:Real.sqrt (2*(q:ℝ))≤((k+1:ℕ):ℝ) := by
      push_cast
      exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [rord,kr]⟩
    have upper:⌈Real.sqrt (2*(q:ℝ))⌉₊≤k+1 := Nat.ceil_le.mpr less
    obtain ⟨n,rfl⟩ : ∃ n:ℕ,q=Nat.succPNat n := ⟨q.val-1,Subtype.ext (by
      change q.val=q.val-1+1
      exact (Nat.sub_add_cancel q.property).symm)⟩
    have item:n∈E := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_,A,full,hk ▸ rounded,asym⟩
      change 2*(n+1)≤k^2+2 at order
      have sq:=Nat.pow_lt_pow_left small (by decide :(2:ℕ)≠0)
      omega
    change k≤budget n at rounded
    change budget n≤k+1 at upper
    rcases eq_or_lt_of_le rounded with e|l
    · exact mem_union_left _ (mem_image.mpr ⟨n,item,e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n,item,show budget n-1=k by omega⟩)
  have raw:=(card_le_card sub).trans (card_union_le ..)
  have left:=(card_image_le (s:=E) (f:=budget))
  have right:=(card_image_le (s:=E) (f:=fun n=>budget n-1))
  change ((range K).filter eligibleSize).card≤2*E.card
  omega

/-- The exact cardinalities of rounded asymmetric full cyclic bases have
natural density zero among all cardinality budgets. -/
theorem size_density_zero :
    Tendsto (fun K:ℕ=>(sizeCount K:ℝ)/K) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨L,large⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp exceptional_little_o
    (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (1:ℕ)] with K kl kp
  have nle:K≤K^2+2 := by nlinarith
  have h:=large (K^2+2) (kl.trans nle)
  let N:=K^2+2
  change dist ((exceptionCount N:ℝ)/Real.sqrt N) 0<ε/4 at h
  have np:0<(N:ℝ) := by dsimp [N];positivity
  have rpos:=Real.sqrt_pos_of_pos np
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) rpos.le)] at h
  have b:=(div_lt_iff₀ rpos).mp h
  have kr:(1:ℝ)≤K := by exact_mod_cast kp
  have roots:Real.sqrt (N:ℝ)≤2*K := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · dsimp only [N];push_cast;nlinarith only [kr,sq_nonneg ((K:ℝ)-1)]
  have w:=mul_le_mul_of_nonneg_left roots (by positivity : 0≤ε/4)
  have v:(sizeCount K:ℝ)≤2*(exceptionCount N:ℝ) := by exact_mod_cast size_comparison K
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  apply (div_lt_iff₀ (by linarith only [kr])).mpr
  linarith only [b,w,v]

#print axioms size_comparison
#print axioms size_density_zero
end Green33OrderSieve
