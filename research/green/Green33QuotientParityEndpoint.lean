import Green33ConsistentLiftBounds
import Green33DivisibleOrder
open Finset Filter Green33ApproximateCovers Green33StrictReduction Green33KernelLaw Green33RobustLifts
open scoped Topology Pointwise
namespace Green33TwoSheetTrades

/-- All variables in this criterion belong to the quotient. Each row
subset with even incidence has to pass its carry-parity test. -/
def ParityLimit : Prop := ∃ m : ℕ → ℕ+, Tendsto (fun i => (m i).val) atTop atTop ∧
  ∃ B S : ∀ i, Finset (ZMod (m i)),
    Tendsto (fun i => ((B i).card : ℝ)/Real.sqrt (m i)) atTop (𝓝 2) ∧
    Tendsto (fun i => ((S i)ᶜ.card : ℝ)/(m i : ℝ)) atTop (𝓝 0) ∧
    ∀ i, consistentRows (B i) (S i)

private theorem scale (m : ℕ → ℕ+) (k : ℕ → ℕ) :
    Tendsto (fun i => (k i : ℝ)/Real.sqrt (m i*(2 : ℕ+)).val) atTop (𝓝 (Real.sqrt 2)) ↔
    Tendsto (fun i => (k i : ℝ)/Real.sqrt (m i)) atTop (𝓝 2) := by
  have pos : 0 < Real.sqrt 2 := by positivity
  have id (i : ℕ) : (k i : ℝ)/Real.sqrt (m i*(2 : ℕ+)).val*Real.sqrt 2=(k i : ℝ)/Real.sqrt (m i) := by
    change _/Real.sqrt (((m i).val*2 : ℕ) : ℝ)*_ = _
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by positivity)]
    field_simp
  constructor
  · intro h
    have t := h.mul_const (Real.sqrt 2)
    rw [Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)] at t
    exact t.congr id
  · intro h
    have t := h.div_const (Real.sqrt 2)
    rw [show (2:ℝ)/Real.sqrt 2=Real.sqrt 2 by
      apply (div_eq_iff pos.ne').mpr; rw [Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]] at t
    exact t.congr fun i => by rw [←id,mul_div_cancel_right₀ _ pos.ne']

private theorem even_seeds (green : OrdinaryLimit) :
    ∃ m : ℕ → ℕ+, ∃ T : ∀ i, Finset (Upstairs (m i)),
      Tendsto (fun i => (m i*(2 : ℕ+)).val) atTop atTop ∧ (∀ i, StrictCover (T i)) ∧
      Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (m i*(2 : ℕ+)).val) atTop (𝓝 (Real.sqrt 2)) := by
  classical
  let δ (i : ℕ) : ℝ := 1/((i : ℝ)+1)
  have pick (i : ℕ) : ∃ m : ℕ+, ∃ A : Finset (Upstairs m),
      i ≤ (m*(2 : ℕ+)).val ∧ StrictCover A ∧ |(A.card : ℝ)/Real.sqrt (m*(2 : ℕ+)).val-Real.sqrt 2| < δ i := by
    obtain ⟨N,big,⟨w,dw⟩,A,strict,near⟩ := frequently_atTop.mp
      (Green33DivisibleOrder.green_iff_divisible_strict.mp green 2 (δ i) (by dsimp [δ]; positivity)) (Nat.succPNat i)
    have wp : 0 < w := by
      by_contra! hw
      have z : w=0 := by omega
      rw [z,mul_zero] at dw
      exact N.ne_zero dw
    let m : ℕ+ := ⟨w,wp⟩
    have eq : N=m*(2 : ℕ+) := Subtype.ext (dw.trans (Nat.mul_comm ..))
    subst N
    exact ⟨m,A,(Nat.le_succ i).trans big,strict,near⟩
  choose m T large strict near using pick
  refine ⟨m,T,tendsto_atTop_mono large tendsto_id,strict,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero (fun i => abs_nonneg _)
    (fun i => (near i).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- Green 33 is equivalent to an almost spanning collection of
consistent quotient parity rows at the critical size. -/
theorem green_iff_parity : OrdinaryLimit ↔ ParityLimit := by
  constructor
  · intro green
    obtain ⟨m,T,large,strict,size⟩ := even_seeds green
    let n (i : ℕ) := m i*(2 : ℕ+)
    let A (i : ℕ) := singleCore (proj (m i)) (T i)
    let B (i : ℕ) := (A i).image (proj (m i))
    let S (i : ℕ) := completeRows (A i)
    have mg : Tendsto (fun i => (m i).val) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [large.eventually (eventually_ge_atTop (b*2))] with i h
      change b*2 ≤ (m i).val*2 at h
      omega
    have full (i : ℕ) : T i+T i=univ := eq_univ_of_forall fun x => by
      obtain ⟨a,ha,b,hb,_,rfl⟩ := strict i x
      exact add_mem_add ha hb
    have dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr
      intro i
      simp [full,ZMod.card,n]
    have trim := trim_limit n m T (fun i => proj (m i)) 2 (fun i => (kernel_order (m i) 2).le) large size dense
    have inc (i : ℕ) : A i ⊆ T i := filter_subset _ _
    have projected (i : ℕ) : (B i).card=(A i).card := card_image_of_injOn (core_inj ..)
    have count (i : ℕ) : (((T i) \ A i).card : ℝ)+(A i).card=(T i).card := by
      exact_mod_cast card_sdiff_add_card_eq_card (inc i)
    have kept := size.sub trim
    rw [sub_zero] at kept
    have bn : Tendsto (fun i => ((B i).card : ℝ)/Real.sqrt (n i)) atTop (𝓝 (Real.sqrt 2)) := by
      apply kept.congr
      intro i
      change ((T i).card : ℝ)/_-(((T i) \ A i).card : ℝ)/_ = _
      rw [←sub_div,projected]
      congr 1
      linarith [count i]
    refine ⟨m,mg,B,S,(scale m _).mp bn,?_,?_⟩
    · have tiny := (trim.mul size).const_mul 2
      simp only [zero_mul,mul_zero] at tiny
      apply squeeze_zero (fun i => by positivity) _ tiny
      intro i
      have cap := (hole_bounds (A i)).1.trans (strict_trim_holes (T i) (A i) (strict i))
      have mp : 0 < (m i : ℝ) := by exact_mod_cast (m i).property
      change ((S i)ᶜ.card : ℝ)/(m i : ℝ) ≤ 2*((((T i) \ A i).card : ℝ)/Real.sqrt (n i) * (_/Real.sqrt (n i)))
      rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity)]
      change _ ≤ 2*(_/(((m i).val*2 : ℕ) : ℝ))
      rw [Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      have h : ((S i)ᶜ.card : ℝ) ≤ (((T i) \ A i).card : ℝ)*(T i).card := by exact_mod_cast cap
      linarith
    · intro i
      obtain ⟨f,eq⟩ := lift_of_injective (A i) (core_inj ..)
      exact (certificate_iff_lift _ _).mpr ⟨f,by rw [eq]⟩
  · rintro ⟨m,mg,B,S,size,dense,consistent⟩
    choose f covered using fun i => (certificate_iff_lift _ _).mp (consistent i)
    let A (i : ℕ) := (B i).image (liftOne (f i))
    have card (i : ℕ) : (A i).card=(B i).card := card_image_of_injective _ (lift_injective _)
    apply green_iff_approximate_strict.mpr
    refine ⟨fun i => m i*(2 : ℕ+),tendsto_atTop_mono (fun i => ?_) mg,A,?_,?_⟩
    · change (m i).val ≤ (m i).val*2
      omega
    · simpa only [card] using (scale m (fun i => (B i).card)).mpr size
    · apply squeeze_zero (fun i => by positivity) _ dense
      intro i
      have u := (hole_bounds (A i)).2.trans (Nat.mul_le_mul_left 2 (card_le_card (compl_subset_compl.mpr (covered i))))
      change ((strictSums (A i))ᶜ.card : ℝ)/(((m i).val*2 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_mul,Nat.cast_ofNat]
      have mp : 0 < (m i : ℝ) := by exact_mod_cast (m i).property
      field_simp
      exact_mod_cast u
#print axioms green_iff_parity
end Green33TwoSheetTrades
