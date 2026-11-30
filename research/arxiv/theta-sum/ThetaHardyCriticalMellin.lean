import ThetaHardyLogTestLaw

/-! Critical signed Hardy moments at exponents 1 + λ/log p, above square-root height. -/
noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyCriticalMellin
open ThetaHardyPrimeExceptionFilter ThetaHardyLogTestRows

def moment (p : ℕ) (v : ℝ) := (∑ h∈rows p,(S' h p:ℝ)*|(S' h p:ℝ)|^(v/log p))/((p:ℝ)*log p)
def curve (v : ℝ) := (∫ t in (1/2:ℝ)..1,exp (v*t))/2

lemma exp_deriv (v t : ℝ) : HasDerivAt (fun u : ℝ => exp (v*u)) (v*exp (v*t)) t := by
  simpa only [id_eq,mul_one,mul_comm] using ((hasDerivAt_id t).const_mul v).exp

theorem formula (v : ℝ) : curve v=if v=0 then 1/4 else (exp v-exp (v/2))/(2*v) := by
  by_cases h : v=0
  · subst v;norm_num [curve]
  rw [if_neg h,curve]
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(1/2:ℝ)) (b:=1) (fun t _ => exp_deriv v t)
    ((by fun_prop : Continuous (fun t : ℝ => v*exp (v*t))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,mul_one,←div_eq_mul_one_div] at F
  field_simp [h]
  linarith only [F]

lemma moment_test {p : ℕ} (hp : 1<(p:ℝ)) (v : ℝ) : moment p v=test p (fun t => exp (v*t)) := by
  rw [moment,test,sum_div]
  apply sum_congr rfl
  intro h m
  obtain ⟨_,lo,_⟩ := mem_filter.mp m
  have pos := (rpow_pos_of_pos (zero_lt_one.trans hp) (1/2:ℝ)).trans lo
  rw [rpow_def_of_pos pos,weight,coord,show log |(S' h p:ℝ)| *(v/log p)=v*(log |(S' h p:ℝ)|/log p) by ring]
  ring

def exceptional (L ε : ℝ) (p : ℕ) := ∃ v : ℝ,|v|≤L ∧ ε≤|moment p v-curve v|

theorem original {L ε : ℝ} (hL : 0≤L) (he : 0<ε) : thin (exceptional L ε) := by
  let K := (L+1)*exp L
  apply mono (ThetaHardyLogTestLaw.original (K:=K) (by dsimp [K];positivity) he)
  intro p pr
  rintro ⟨v,m,e⟩
  have E {t : ℝ} (mem : t∈Set.Icc (1/2:ℝ) 1) : exp (v*t)≤exp L := by
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (abs_le.mp m).2 (by linarith only [mem.1])).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left mem.2 hL)
  refine ⟨fun t => exp (v*t),fun t => v*exp (v*t),by fun_prop,exp_deriv v,?_,?_,?_⟩
  · rw [abs_of_pos (exp_pos _)]
    apply (E ⟨le_rfl,by norm_num⟩).trans
    dsimp [K]
    nlinarith only [mul_nonneg hL (exp_pos L).le]
  · intro t mem
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul m (E mem) (exp_pos _).le hL).trans
    dsimp [K]
    linarith only [exp_pos L]
  · simpa only [moment_test (p:=p) (by exact_mod_cast pr.one_lt) v,curve] using e

end Arxiv.«2501.03234».ThetaHardyCriticalMellin
#print axioms Arxiv.«2501.03234».ThetaHardyCriticalMellin.formula
#print axioms Arxiv.«2501.03234».ThetaHardyCriticalMellin.original
