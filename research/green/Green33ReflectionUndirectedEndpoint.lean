import Green33ReflectionSymmetricCompletion
import Green33UndirectedOrders

/-! Near the counting bound at odd orders, the same moduli admit asymptotically
optimal undirected diameter-two circulants. -/
namespace Green33PolynomialReflection
open Finset Filter Green33ReflectionRigidity Green33UndirectedOrders
open scoped Pointwise Topology

private theorem half_center {M : ℕ+} (odd : Odd M.val) (s : ZMod M) : ∃ c : ZMod M, c+c=s := by
  have unit : IsUnit (2:ZMod M) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 M.val).mpr (Nat.coprime_two_left.mpr odd)
  obtain ⟨v,hv⟩ := unit
  obtain ⟨c,hc⟩ := (Units.mulLeft_bijective v).surjective s
  exact ⟨c,by simpa only [hv,two_mul] using hc⟩

/-- The inverse closure preserves the size limit and the ordinary cover at the same odd orders. -/
theorem odd_connections {N : ℕ→ℕ+} (A : ∀ i,Finset (ZMod (N i)))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (odd : ∀ i,Odd (N i).val) (full : ∀ i,A i+A i=univ)
    (window : Tendsto (fun i => (((A i).card:ℝ)-Real.sqrt 2*Real.sqrt (N i))/
      (N i:ℝ)^((1:ℝ)/10)) atTop (𝓝 0)) :
    ∃ T : ∀ i,Finset (ZMod (N i)), (∀ i,DiameterTwo (T i)) ∧
      Tendsto (fun i => ((T i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2)) := by
  obtain ⟨size,s,miss⟩ := exact_window A grow full window
  choose c center using fun i => half_center (odd i) (s i)
  choose T zero inv cover low high using fun i => symmetric_completion (A i) (full i) (s i) (c i) (center i)
  refine ⟨T,fun i => ⟨zero i,inv i,cover i⟩,?_⟩
  have qp i : 0<(N i:ℝ) := by exact_mod_cast (N i).pos
  have t i : 0<Real.sqrt (N i) := Real.sqrt_pos.mpr (qp i)
  have gt := Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  have nonempty i : (A i).Nonempty := by
    by_contra h
    have empty := not_nonempty_iff_eq_empty.mp h
    have z : (0:ZMod (N i))∈A i+A i := by rw [full];exact mem_univ _
    simpa [empty] using z
  have bound := miss.mul size
  have loss : Tendsto (fun i => (((A i)\reflectedPart (A i) (s i)).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 0) := by
    rw [zero_mul] at bound
    apply bound.congr
    intro i
    have kp : 0<((A i).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty i)
    change _/((A i).card:ℝ)*(((A i).card:ℝ)/_)=_
    field_simp [kp.ne']
  have l := size.sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop gt)
  have h := size.add loss
  rw [sub_zero] at l
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l h
  · intro i
    have r : ((A i).card:ℝ)-1≤(T i).card := by
      have v : ((A i).card:ℝ)≤(T i).card+1 := by exact_mod_cast low i
      linarith
    simpa only [sub_div,Function.comp_apply] using div_le_div_of_nonneg_right r (t i).le
  · intro i
    have r : ((T i).card:ℝ)≤(A i).card+(((A i)\reflectedPart (A i) (s i)).card:ℝ) := by exact_mod_cast high i
    simpa only [add_div] using div_le_div_of_nonneg_right r (t i).le

/-- Unbounded odd orders in the q^(1/10) window would force the undirected
degree–diameter limit, taken over every integer degree, to equal one half. -/
theorem undirected_endpoint {N : ℕ→ℕ+} (A : ∀ i,Finset (ZMod (N i)))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (odd : ∀ i,Odd (N i).val) (full : ∀ i,A i+A i=univ)
    (window : Tendsto (fun i => (((A i).card:ℝ)-Real.sqrt 2*Real.sqrt (N i))/
      (N i:ℝ)^((1:ℝ)/10)) atTop (𝓝 0)) :
    undirectedConstant=1/2 := by
  obtain ⟨T,cover,size⟩ := odd_connections A grow odd full window
  let d i := (T i).card
  have qg := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have sg := Real.tendsto_sqrt_atTop.comp qg
  have dg : Tendsto d atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (size.pos_mul_atTop (by positivity) sg).congr
    intro i
    change ((d i:ℝ)/Real.sqrt (N i))*Real.sqrt (N i)=_
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (N i).pos) : 0<Real.sqrt (N i))]
  obtain ⟨small,square⟩ := Green33TailEnergy.card_limits N d grow size
  have one := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop qg
  have frac := small.add one
  rw [add_zero] at frac
  have exactD : ∀ᶠ i in atTop,d i+1<(N i).val := by
    filter_upwards [frac.eventually_lt_const (by norm_num : (0:ℝ)<1)] with i h
    change (d i:ℝ)/(N i:ℝ)+1/(N i:ℝ)<1 at h
    rw [←add_div,div_lt_one (by exact_mod_cast (N i).pos : 0<(N i:ℝ))] at h
    exact_mod_cast h
  have lower := square.inv₀ (by norm_num : (2:ℝ)≠0)
  have upper := circulant_order_limit.comp dg
  apply le_antisymm (undirected_le_ordinary.trans Green33MaximalOrders.orderConstant_bounds.2)
  apply le_of_tendsto_of_tendsto (by simpa only [inv_div,one_div] using lower :
    Tendsto (fun i => (N i:ℝ)/(d i:ℝ)^2) atTop (𝓝 (1/2))) upper
  filter_upwards [exactD] with i h
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast le_circulantOrder (cover i) h

#print axioms odd_connections
#print axioms undirected_endpoint
end Green33PolynomialReflection
