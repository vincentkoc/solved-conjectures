import CunninghamJonesUniversalLayerWindow
import CunninghamJonesCompositeCosts
import CunninghamJonesCompositeDegreeCounts
import CunninghamJonesLogarithmicBudget

/-! A positive proportion of composite degrees up to every fixed subquadratic power of log t. -/
namespace CunninghamChain.JonesFactorCounting
open Filter Finset Real
open scoped Classical Topology
noncomputable section

def stableCompositePower (s : ℝ) (G : ℕ→Prop) (t : ℕ) : Prop :=
  ∀ j : ℕ,G j → (j:ℝ)≤(Nat.log 2 t:ℝ)^s →
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))

private theorem height_le_log {b t : ℕ} (tp : 0 < t) (budget : 14*(b+2)≤Nat.log 2 t) :
    orderHeight b≤t := by
  have p : b+2≤2^(b+2) := (Nat.lt_two_pow_self (n:=b+2)).le
  calc orderHeight b ≤ (2^(b+2))^12*2^b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left p _)
       _ = 2^((b+2)*12+b) := by rw [←pow_mul,←pow_add]
       _ ≤ (2:ℕ)^(Nat.log 2 t) := Nat.pow_le_pow_right (by decide) (by omega)
       _ ≤ t := Nat.pow_log_le_self _ tp.ne'

private theorem promote_parameter_density {P Q : ℕ→Prop}
    (h : Tendsto (fun T : ℕ => (((oddParameters T).filter P).card:ℝ)/(oddParameters T).card) atTop (𝓝 1))
    (promote : ∀ᶠ t : ℕ in atTop,P t → Q t) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter Q).card:ℝ)/(oddParameters T).card) atTop (𝓝 1) := by
  obtain ⟨N,ok⟩ := eventually_atTop.mp promote
  have dg : Tendsto (fun T => (oddParameters T).card) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b+1)] with T big
    rw [odd_parameter_count];omega
  have er := (tendsto_natCast_atTop_atTop.comp dg).const_div_atTop (N:ℝ)
  have low := h.sub er
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
  · intro T
    have inc : (oddParameters T).filter P⊆(oddParameters T).filter Q ∪ range N := by
      intro t ht
      obtain ⟨base,pt⟩ := mem_filter.mp ht
      by_cases le : N≤t
      · exact mem_union_left _ (mem_filter.mpr ⟨base,ok t le pt⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    have nat := (card_le_card inc).trans (card_union_le _ _)
    rw [card_range] at nat
    change _/(↑(oddParameters T).card:ℝ)-N/(oddParameters T).card ≤ _
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by exact_mod_cast nat)) (Nat.cast_nonneg _)
  · intro T
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)

theorem composite_window_density {k : ℕ} (kp : 0 < k) {s : ℝ}
    (power : s*compositeCostExponent k<1) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter
      (stableCompositePower s (compositeDegree k (divisorOrderAllowance k)))).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) := by
  apply promote_parameter_density typical_layer_window
  let g := compositeCostExponent k
  have gn : 0≤g := by unfold g compositeCostExponent;positivity
  have delta : 0<1-s*g := by linarith
  have loglim := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp log_two_tendsto
  have absorb := ((tendsto_rpow_atTop delta).comp loglim).eventually_ge_atTop 168
  filter_upwards [absorb,log_two_tendsto.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with t pay logpos tp
  let L : ℝ := Nat.log 2 t
  change 168≤L^(1-s*g) at pay
  have lp : 0<L := by dsimp [L];exact_mod_cast logpos
  have paid := mul_le_mul_of_nonneg_left pay (Real.rpow_nonneg lp.le (s*g))
  rw [←Real.rpow_add lp,show s*g+(1-s*g)=1 by ring,Real.rpow_one] at paid
  intro stable j good small
  have pos : 0 < j := (composite_degree_not_prime good).1.pos
  apply stable j pos
  apply height_le_log tp
  have old := composite_cost_bound kp good
  have sz : (layerCost j:ℝ)+2≤12*(j:ℝ)^g := by
    unfold layerCost
    rw [Nat.cast_max]
    have p := Nat.cast_nonneg (α:=ℝ) (localFactors j).card
    have q := Nat.cast_nonneg (α:=ℝ) j.sqrt
    rcases le_total (j.sqrt:ℝ) ((localFactors j).card:ℝ) with h|h
    · rw [max_eq_right h];linarith only [old,q]
    · rw [max_eq_left h];linarith only [old,p]
  have cap := Real.rpow_le_rpow (Nat.cast_nonneg j) small gn
  change _ ≤ (L^s)^g at cap
  rw [←Real.rpow_mul lp.le] at cap
  have bound : (14:ℝ)*((layerCost j:ℝ)+2)≤L := by nlinarith only [sz,cap,paid]
  dsimp [L] at bound
  exact_mod_cast bound

theorem positive_density_composite_degrees {s : ℝ} (sp : 0<s) (subsquare : s<2) :
    ∃ (G : ℕ→Prop) (C : ℕ), (∀ j,G j → 1 < j ∧ Odd j ∧ ¬j.Prime) ∧
      (∀ᶠ X : ℕ in atTop,X≤C*((range (X+1)).filter G).card) ∧
      Tendsto (fun T : ℕ => (((oddParameters T).filter (stableCompositePower s G)).card:ℝ)/(oddParameters T).card)
        atTop (𝓝 1) := by
  obtain ⟨k,large⟩ := exists_nat_gt (4*s/(2-s))
  have d : 0<2-s := by linarith
  have kk := (div_lt_iff₀ d).mp large
  have kp : 0 < k := by
    by_contra! h
    have z : k=0 := by omega
    rw [z,Nat.cast_zero,zero_mul] at kk
    linarith
  have pr : 0<(k:ℝ) := by exact_mod_cast kp
  have lim : s*compositeCostExponent k<1 := by
    unfold compositeCostExponent
    apply (mul_lt_mul_iff_of_pos_right pr).mp
    rw [show s*(1/2+2*(k:ℝ)⁻¹)*k=s*k/2+2*s by field_simp]
    nlinarith only [kk]
  exact ⟨compositeDegree k (divisorOrderAllowance k),131072*k,
    fun j h => ⟨by
      obtain ⟨m,q,mp,_,ok,_,rfl⟩ := h
      exact mp.trans_le (Nat.le_mul_of_pos_right _ ok.1.pos),composite_degree_not_prime h⟩,
    composite_pool_lower kp (divisor_allowance_grows kp),composite_window_density kp lim⟩

#print axioms positive_density_composite_degrees
end
end CunninghamChain.JonesFactorCounting
