import CunninghamSemiprimeBandCost

/-! Choosing a sieve level above four sevenths leaves a positive finite weighted margin. -/
namespace CunninghamChain.SemiprimeSuccessor
open Finset Real

def sampleExponent (a : ℕ) := 7*a-12

theorem level_parameters {θ : ℝ} (level : 4/7<θ) :
    ∃ a : ℕ, 12≤a ∧ ((4*a+1:ℕ):ℝ)<θ*sampleExponent a := by
  have gap : 0<7*θ-4 := by linarith
  obtain ⟨n,grow⟩ := exists_nat_gt ((12*θ+1)/(7*θ-4))
  let a := max 12 n
  have large : 12≤a := le_max_left ..
  have cmp : (12*θ+1)/(7*θ-4)<(a:ℝ) :=
    grow.trans_le (by exact_mod_cast (le_max_right 12 n))
  have prod := (div_lt_iff₀ gap).mp cmp
  refine ⟨a,large,?_⟩
  simp only [sampleExponent,Nat.cast_sub (by omega : 12≤7*a),Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat]
  linarith only [prod]

theorem positive_band_margin {a : ℕ} (ha : 12≤a) :
    (a:ℝ)*bandCost a < (9*a-sampleExponent a)*log 3/4 := by
  have ap : (1:ℝ)≤a := by exact_mod_cast (by omega : 1≤a)
  have az : (0:ℝ)<a := by linarith
  have dp : (0:ℝ)<4*a-1 := by linarith
  let r : ℝ := (2*(a:ℝ)+1)/(4*a-1)
  have unit : r≤1 := (div_le_one dp).mpr (by linarith)
  have surplus : (a:ℝ)*(r-1/2) ≤ 1/2 := by
    have id : r*(4*(a:ℝ)-1)=2*a+1 := div_mul_cancel₀ _ dp.ne'
    have rearr : r-1/2=(3/2)/(4*(a:ℝ)-1) := (eq_div_iff dp.ne').mpr (by linarith)
    rw [rearr,←mul_div_assoc]
    apply (div_le_iff₀ dp).mpr
    linarith
  have loglow : (2/3:ℝ)≤log 3 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)
    norm_num at h ⊢
    linarith
  have logpos : 0≤log 3 := by linarith
  have cmp := mul_le_mul_of_nonneg_right surplus logpos
  have cost := mul_le_mul_of_nonneg_left (band_cost_bound (a:=a) (by omega)) az.le
  have eq : (a:ℝ)*((2*a+1)/(4*a-1)*(log 3+1/a)) = a*(r-1/2)*log 3+a*log 3/2+r := by
    change (a:ℝ)*(r*(log 3+1/a))=_
    field_simp [az.ne']
    ring
  rw [eq] at cost
  rw [show (sampleExponent a:ℝ)=7*(a:ℝ)-12 by
    simp [sampleExponent,Nat.cast_sub (by omega : 12≤7*a)]]
  linarith only [cost,cmp,unit,loglow]

#print axioms level_parameters
#print axioms positive_band_margin
end CunninghamChain.SemiprimeSuccessor
