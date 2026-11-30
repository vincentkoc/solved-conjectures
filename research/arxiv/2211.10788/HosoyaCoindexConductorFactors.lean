import HosoyaSplitTestFieldDegrees

/-! Conductor corrections in the two complete-splitting degrees. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open HosoyaSplitDensity
noncomputable section

def sourceFactor (n : ℕ) : ℕ := if 20∣n then 2 else 1
def targetFactor (n : ℕ) : ℕ := if 44∣n ∨ 110∣n then 2 else 1

theorem forced_degrees {n : ℕ} (pos : 0<n) (even : Even n) (level : 4∣n ∨ 5∣n) :
    Module.finrank ℚ (TestField n 1)*sourceFactor n=n*n.totient ∧
    Module.finrank ℚ (TestField n n)*(sourceFactor n*targetFactor n)=n^2*n.totient := by
  have two : 2∣n := even.two_dvd
  have h20 : 20∣n ↔ 4∣n ∧ 5∣n := by omega
  have h44 : 44∣n ↔ 4∣n ∧ 11∣n := by omega
  have h110 : 110∣n ↔ 5∣n ∧ 11∣n := by omega
  have s := testField_degree (i:=1) (j:=n) (by decide) pos
  have j := testField_degree (i:=n) (j:=1) pos (by decide)
  simp only [one_mul,mul_one,one_pow,show ¬Even 1 by decide,false_and,if_false] at s
  simp only [mul_one,even,true_and] at j
  have hs : (if 4∣n then 2 else 1)*(if 5∣n then 2 else 1)=2*sourceFactor n := by
    by_cases a : 4∣n <;> by_cases b : 5∣n <;> simp_all [sourceFactor]
  have ht : (if 11∣n then 2 else 1)=targetFactor n := by
    by_cases h : 11∣n <;> rcases level with a|b <;> simp_all [targetFactor]
  constructor
  · rw [hs] at s
    rw [congrArg (fun k => Module.finrank ℚ (TestField k 1)) (one_mul n)] at s
    nlinarith only [s]
  · have c : (if 4∣n then 2 else 1)*(if 11∣n then 2 else 1)*(if 5∣n then 2 else 1)=
        2*(sourceFactor n*targetFactor n) := by
      rw [mul_right_comm _ (if 11∣n then 2 else 1),hs,ht,mul_assoc]
    rw [c] at j
    rw [congrArg (fun k => Module.finrank ℚ (TestField k n)) (mul_one n)] at j
    nlinarith only [j]

theorem inverse_of_degree {D c b : ℕ} (eq : D*c=b) (pos : 0<b) :
    (D:ℝ)⁻¹=c/(b:ℝ) := by
  have hd : D≠0 := by intro h; simp [h] at eq; omega
  have heq : (D:ℝ)*c=b := by exact_mod_cast eq
  apply (eq_div_iff (by exact_mod_cast pos.ne' : (b:ℝ)≠0)).mpr
  rw [←heq,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hd : (D:ℝ)≠0),one_mul]

#print axioms forced_degrees
#print axioms inverse_of_degree
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
