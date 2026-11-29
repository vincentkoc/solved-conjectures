import CunninghamHooleyDyadicBands
import CunninghamHooleyResidualFactors
import CunninghamSmallPowerBand

/-! The large-prime obstruction in Hooley's estimate suffices to make the
square-band residual correction vanish. Powers of small primes are treated
using only fixed progressions, after the large-prime cutoff is chosen. -/
namespace CunninghamChain.SeriesDeficit
open Filter Finset Real
open scoped Topology Classical
noncomputable section

def hasLargeFactor (Y p : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ residual p

def obstructionPrimes (Y a : ℕ) : Finset ℕ :=
  (2*a).primesLE.filter fun p => a < p ∧ hasLargeFactor Y p

def largeFactorControl : Prop := ∀ t : ℝ, 0 < t → ∃ Y : ℕ, ∀ᶠ a : ℕ in atTop,
  ((obstructionPrimes Y a).card:ℝ)*log a ≤ t*a

theorem mass_of_large_factor_control (control : largeFactorControl) :
    Tendsto exceptionalMass atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  let t := ε*log 2/48
  have tp : 0<t := by dsimp [t];positivity
  obtain ⟨Y,high⟩ := control t tp
  obtain ⟨K,hK⟩ := eventually_atTop.mp high
  let c := (Y.primesLE.card:ℝ)*(2*exp 2)
  have zero : Tendsto (fun e : ℕ => c*((2:ℝ)^e)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))).const_mul c
  obtain ⟨e,he⟩ := (zero.eventually (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity))).exists
  let R := Y.factorial^e
  have near := (scaled_count (L:=R+1) (by omega)).eventually_lt
    (tendsto_const_nhds (x:=ε/2)) (by positivity)
  filter_upwards [near,small_power_mass Y e,eventually_ge_atTop (max K 2)] with k close small large
  have hk : 2≤k := (le_max_right ..).trans large
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lk := log_pos (by exact_mod_cast (show 1<k by omega) : (1:ℝ)<k)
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
  let G := Q.filter (hasLargeFactor Y)
  let S := Q \ G
  have band : ∀ p∈G,k<p ∧ p≤k^2 := fun p hp => by
    have v := mem (mem_sdiff.mp (mem_filter.mp hp).1).1
    exact ⟨v.2.1,v.2.2.1⟩
  have cnt (a : ℕ) (ha : k≤a) : ((G.filter (fun p => a<p ∧ p≤2*a)).card:ℝ)*log k≤t*a := by
    have sub : G.filter (fun p => a<p ∧ p≤2*a)⊆obstructionPrimes Y a := by
      intro p hp
      obtain ⟨g,lo,hi⟩ := mem_filter.mp hp
      obtain ⟨q,big⟩ := mem_filter.mp g
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hi,(mem (mem_sdiff.mp q).1).1⟩,lo,big⟩
    have hlog := log_le_log kp (by exact_mod_cast ha : (k:ℝ)≤a)
    exact (mul_le_mul (Nat.cast_le.mpr (card_le_card sub)) hlog lk.le
      (Nat.cast_nonneg (α:=ℝ) _)).trans (hK a ((le_max_left ..).trans (large.trans ha)))
  have gb := square_band_of_dyadic hk G band tp.le cnt
  have gcost : 4*(3*t)/log 2=ε/4 := by dsimp [t];field_simp;ring
  rw [gcost] at gb
  have sb := small S (by
    intro p hp
    obtain ⟨q,ng⟩ := mem_sdiff.mp hp
    obtain ⟨ae,out⟩ := mem_sdiff.mp q
    obtain ⟨pr,lo,hi,exc⟩ := mem ae
    have far : (R+1)*k<p := lt_of_not_ge fun h => out (mem_filter.mpr ⟨ae,h⟩)
    have hr := Nat.mul_le_mul_left R exc.le
    have big : R*orderOf (2:ZMod p)<p-1 := by rw [Nat.add_mul] at far;omega
    rcases large_residual_cases (Y:=Y) (e:=e) pr (by omega) big with h|⟨v,pv,vs,dv⟩
    · exact (ng (mem_filter.mpr ⟨q,h⟩)).elim
    · exact ⟨pr,lo,hi,v,Nat.mem_primesLE.mpr ⟨vs,pv⟩,dv⟩)
  change (∑ p∈S,(p:ℝ)⁻¹)≤c*((2:ℝ)^e)⁻¹ at sb
  change c*((2:ℝ)^e)⁻¹<ε/4 at he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤exceptionalMass k from
    sum_nonneg fun _ _ => by positivity)]
  change (∑ p∈E,(p:ℝ)⁻¹)<ε
  rw [←sum_sdiff (show J⊆E from filter_subset ..)]
  change (∑ p∈Q,(p:ℝ)⁻¹)+(∑ p∈J,(p:ℝ)⁻¹)<ε
  rw [←sum_sdiff (show G⊆Q from filter_subset ..)]
  change ((∑ p∈S,(p:ℝ)⁻¹)+(∑ p∈G,(p:ℝ)⁻¹))+(∑ p∈J,(p:ℝ)⁻¹)<ε
  linarith

#print axioms mass_of_large_factor_control
end
end CunninghamChain.SeriesDeficit
