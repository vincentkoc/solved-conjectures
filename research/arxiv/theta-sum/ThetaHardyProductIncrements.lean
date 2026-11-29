import ThetaHardyEndpointWeights
import ThetaPointwiseOrders

/-! Continuous product cutoffs, with a uniform divisor bound on each individual increment. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyProductIncrements
open ThetaHardyEndpointTriangles ThetaHardyEndpointWeights ThetaHardyEndpointRows ThetaHardyHyperbolicEndpoint
open ThetaProfiniteUnits ThetaSignedExtremeSpectrum

def raw (N : ℕ) (x : G) := ∑ z∈triangle N,summand 0 z x

lemma equals (N : ℕ) : (fun x => cutoff N x)=ᵐ[haar]raw N := by
  rw [expand]
  filter_upwards [Lp.coeFn_fun_finsetSum (triangle N) atom,(eventually_all_finset (triangle N)).mpr
    (fun z hz => atom_ae (d:=0) hz)] with x hx hs
  rw [hx]
  exact sum_congr rfl (fun z hz => by simpa only [multiplier,rpow_zero,one_smul] using hs z hz)

lemma layer {z : ℕ×ℕ} {N : ℕ} (h : z∈triangle (N+1) \ triangle N) : z.1*z.2=N+1 := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp h
  obtain ⟨up,bp,hi⟩ := ThetaHardyEndpointTriangles.mem.mp ht
  have lo : ¬z.1*z.2≤N := fun v => hn (ThetaHardyEndpointTriangles.mem.mpr ⟨up,bp,v⟩)
  omega

lemma count (N : ℕ) : (triangle (N+1) \ triangle N).card≤(N+1).divisors.card := by
  have sub : triangle (N+1) \ triangle N ⊆ (N+1).divisorsAntidiagonal :=
    fun z hz => Nat.mem_divisorsAntidiagonal.mpr ⟨layer hz,Nat.succ_ne_zero _⟩
  have c := card_le_card sub
  rwa [←Nat.map_div_right_divisors,card_map] at c

theorem increment (N : ℕ) (x : G) : |raw (N+1) x-raw N x|≤2*(N+1).divisors.card/(N+1:ℕ) := by
  rw [raw,raw,←sum_sdiff_eq_sub (nesting N)]
  apply (abs_sum_le_sum_abs ..).trans
  have e := sum_le_sum (s:=triangle (N+1) \ triangle N) (f:=fun z => |summand 0 z x|) (g:=fun _ => (2:ℝ)/(N+1:ℕ))
    (fun z hz => (by simpa only [Real.norm_eq_abs,add_zero,rpow_one,weight,layer hz,
      mul_one_div] using sum_bound 0 z x : |summand 0 z x|≤2/(N+1:ℕ)))
  apply e.trans
  rw [sum_const,nsmul_eq_mul]
  have c : ((triangle (N+1) \ triangle N).card:ℝ)≤(N+1).divisors.card := by exact_mod_cast count N
  calc _ ≤ ((N+1).divisors.card:ℝ)*(2/(N+1:ℕ)) := mul_le_mul_of_nonneg_right c (by positivity)
       _ = _ := by ring

theorem power {b : ℝ} (hb : 0<b) : ∃ A : ℝ,0<A ∧ ∀ N x,|raw (N+1) x-raw N x|≤A*(↑(N+1):ℝ)^(-1+b) := by
  obtain ⟨C,hC,H⟩ := ThetaPointwiseOrders.divisor_bound hb
  refine ⟨2*C,by positivity,?_⟩
  intro N x
  apply (increment N x).trans
  have np : (0:ℝ)<↑(N+1) := by positivity
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (H (N+1) (Nat.succ_pos _)) (by norm_num : (0:ℝ)≤2)) np.le).trans_eq
  rw [rpow_add np,rpow_neg_one]
  ring

#print axioms equals
#print axioms increment
#print axioms power
end Arxiv.«2501.03234».ThetaHardyProductIncrements
