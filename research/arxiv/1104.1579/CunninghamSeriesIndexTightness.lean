import CunninghamSeriesIndexTailBound

/-! Index tightness in the ordinary prime-counting scale suffices for the
exceptional reciprocal correction on every square band to disappear. -/
namespace CunninghamChain.SeriesDeficit
open Filter Finset Real
open scoped Topology

noncomputable def highIndexPrimes (R x : ℕ) : Finset ℕ :=
  x.primesLE.filter fun p => 2<p ∧ R*orderOf (2:ZMod p)<p-1

/-- For each tolerance, one fixed index cutoff leaves an arbitrarily
small upper count relative to x/log x, for all sufficiently large x. -/
def indexTight : Prop := ∀ ε : ℝ,0<ε → ∃ R : ℕ,∀ᶠ x : ℕ in atTop,
  ((highIndexPrimes R x).card:ℝ)*log x≤ε*x

theorem mass_of_tightness (tight : indexTight) : Tendsto exceptionalMass atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  let t := ε*log 2/16
  have tp : 0<t := by dsimp [t];positivity
  obtain ⟨R,high⟩ := tight t tp
  obtain ⟨K,hK⟩ := eventually_atTop.mp high
  have near := (scaled_count (L:=R+1) (by omega)).eventually_lt
    (tendsto_const_nhds (x:=ε/2)) (by positivity)
  filter_upwards [near,eventually_ge_atTop (max K 2)] with k close large
  have hk : 2≤k := (le_max_right ..).trans large
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lk := Real.log_pos (by exact_mod_cast (show 1<k by omega) : (1:ℝ)<k)
  let E := exceptionalPrimes k
  let J := E.filter (·≤(R+1)*k)
  let Q := E \ J
  have mem {p : ℕ} (hp : p∈E) : p.Prime ∧ k<p ∧ p≤k^2 ∧ orderOf (2:ZMod p)<k := by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨hi,no⟩ := mem_sdiff.mp h
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hi
    exact ⟨prime,lt_of_not_ge (fun lo => no (Nat.mem_primesLE.mpr ⟨lo,prime⟩)),le,e⟩
  have cheap : (∑ p∈J,(p:ℝ)⁻¹)≤(((R+1)*k).primeCounting:ℝ)/k := by
    have jc : J⊆((R+1)*k).primesLE := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,(mem (mem_filter.mp hp).1).1⟩
    have card : (J.card:ℝ)≤((R+1)*k).primeCounting := by
      exact_mod_cast (card_le_card jc).trans_eq (Nat.primesLE_card_eq_primeCounting _)
    calc _ ≤ ∑ _p∈J,(k:ℝ)⁻¹ := sum_le_sum fun p hp => inv_anti₀ kp
            (by exact_mod_cast (mem (mem_filter.mp hp).1).2.1.le)
         _ ≤ _ := by rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv];exact div_le_div_of_nonneg_right card kp.le
  have band : ∀ p∈Q,k<p ∧ p≤k^2 := fun p hp => by
    have v := mem (mem_sdiff.mp hp).1
    exact ⟨v.2.1,v.2.2.1⟩
  have cnt (x : ℕ) (hx : k≤x) : ((Q.filter (·≤x)).card:ℝ)*log k≤t*x := by
    have sub : Q.filter (·≤x)⊆highIndexPrimes R x := by
      intro p hp
      obtain ⟨q,px⟩ := mem_filter.mp hp
      obtain ⟨e,out⟩ := mem_sdiff.mp q
      obtain ⟨prime,lo,_,exc⟩ := mem e
      have big : (R+1)*k<p := lt_of_not_ge fun h => out (mem_filter.mpr ⟨e,h⟩)
      have rr := Nat.mul_le_mul_left R exc.le
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨px,prime⟩,by omega,by
        rw [Nat.add_mul] at big;omega⟩
    have hlog := Real.log_le_log kp (by exact_mod_cast hx : (k:ℝ)≤x)
    have hh := mul_le_mul (Nat.cast_le.mpr (card_le_card sub)) hlog lk.le
      (Nat.cast_nonneg (α:=ℝ) (highIndexPrimes R x).card)
    exact hh.trans (hK x ((le_max_left ..).trans (large.trans hx)))
  have tail := square_window_mass hk Q band tp.le cnt
  have cost : 4*t/log 2=ε/4 := by dsimp [t];field_simp;ring
  rw [cost] at tail
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤exceptionalMass k from
    sum_nonneg fun _ _ => by positivity)]
  change (∑ p∈E,(p:ℝ)⁻¹)<ε
  have js : J⊆E := filter_subset ..
  rw [←sum_sdiff js]
  change (∑ p∈Q,(p:ℝ)⁻¹)+(∑ p∈J,(p:ℝ)⁻¹)<ε
  linarith

#print axioms mass_of_tightness
end CunninghamChain.SeriesDeficit
