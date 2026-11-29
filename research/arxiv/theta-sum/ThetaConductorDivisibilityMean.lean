import ThetaConductorTailMeanTransfer

/-! Natural means of single divisibility conditions, including the endpoint at zero. -/
namespace Arxiv.«2501.03234».ThetaConductorDivisibilityMean
open Finset Filter Topology Real ThetaConductorTailMeanTransfer
noncomputable section

def indicator (m n : ℕ) : ℝ := if m∣n then 1 else 0

theorem count (m n : ℕ) : ∑ q∈range (n+1),indicator m q=1+(n/m:ℕ) := by
  rw [sum_range_succ']
  have h : ∑ q∈range n,indicator m (q+1)=((n/m:ℕ):ℝ) := by
    simp only [indicator,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_multiples]
  rw [h];simp [indicator,add_comm]

theorem error {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |(∑ q∈range n,indicator m q)-(n:ℝ)/m|≤1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [count,Nat.cast_succ]
    have hp := Nat.cast_pos (α:=ℝ).mpr hm
    have l : ((n/m:ℕ):ℝ)*m≤n := by exact_mod_cast Nat.div_mul_le_self n m
    have u : n+1≤((n/m:ℕ)+1)*m := Nat.succ_le_of_lt (by have H := Nat.mod_lt n hm;have E := Nat.mod_add_div n m; nlinarith only [H,E])
    have U : (n:ℝ)+1≤(((n/m:ℕ):ℝ)+1)*m := by exact_mod_cast u
    apply abs_le.mpr
    constructor
    · have b := (div_le_iff₀ hp).mpr U
      linarith only [b]
    · have b : ((n/m:ℕ):ℝ)≤((n:ℝ)+1)/m := (le_div_iff₀ hp).mpr (by linarith only [l])
      linarith only [b]

theorem original {m : ℕ} (hm : 0 < m) : Tendsto (mean (indicator m)) atTop (𝓝 (1/(m:ℝ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (1/ε),eventually_gt_atTop (0:ℕ)] with n h hn
  have p := Nat.cast_pos (α:=ℝ).mpr hn
  rw [Real.dist_eq,mean,show (∑ q∈range n,indicator m q)/(n:ℝ)-1/m=
    ((∑ q∈range n,indicator m q)-(n:ℝ)/m)/n by field_simp,abs_div,abs_of_pos p,div_lt_iff₀ p]
  exact (error hm n).trans_lt (by rw [mul_comm];exact (div_lt_iff₀ he).mp h)

theorem intersection {a b : ℕ} (hc : a.Coprime b) (q : ℕ) :
    indicator a q*indicator b q=indicator (a*b) q := by
  have h : a*b∣q ↔ a∣q ∧ b∣q :=
    ⟨fun e => ⟨(dvd_mul_right a b).trans e,(dvd_mul_left b a).trans e⟩,fun ⟨u,v⟩ => hc.mul_dvd_of_dvd_of_dvd u v⟩
  by_cases ha : a∣q <;> by_cases hb : b∣q <;> simp [indicator,h,ha,hb]

#print axioms count
#print axioms error
#print axioms original
#print axioms intersection
end
end Arxiv.«2501.03234».ThetaConductorDivisibilityMean
