import ThetaSmoothPeriodDensity

/-! A fourth power of the dyadic scale pays for restriction of additive residues to units. -/
namespace Arxiv.«2501.03234».ThetaHorizontalUnitCost
open Finset Real ThetaSmoothPeriodDensity
noncomputable section

theorem euler (L : ℕ) (hL : 0<L) : (L:ℝ)/L.totient =
    ∏ p∈L.primeFactors,(1+1/((p:ℝ)-1)) := by
  have hp {p : ℕ} (h : p∈L.primeFactors) : 1<(p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_lt
  have hfac (p : ℕ) (h : p∈L.primeFactors) : 1+1/((p:ℝ)-1)=(p:ℝ)/(p-1:ℕ) := by
    rw [Nat.cast_sub (Nat.one_le_of_lt (Nat.mem_primeFactors.mp h).1.one_lt),Nat.cast_one]
    field_simp [sub_ne_zero.mpr (hp h).ne']
    ring
  rw [prod_congr rfl hfac,prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod]
  have hφ : (L.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hL).ne'
  have hden : (↑(∏ p∈L.primeFactors,(p-1)):ℝ)≠0 := by
    exact_mod_cast (Finset.prod_pos fun p h => Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp h).1.one_lt).ne'
  rw [div_eq_div_iff hφ hden]
  have H := Nat.totient_mul_prod_primeFactors L
  exact_mod_cast H.symm.trans (Nat.mul_comm _ _)

theorem ratio {k L : ℕ} (hL : 0<L) (h : L.primeFactors ⊆ primes (k+1)) :
    (L:ℝ)/L.totient≤exp 5*((k:ℝ)+1)^4 := by
  have hpos {p : ℕ} (hp : p∈primes (k+1)) : 0≤1/((p:ℝ)-1) := by
    have H : 1<(p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact one_div_nonneg.mpr (by linarith)
  have A : ∑ p∈L.primeFactors,1/((p:ℝ)-1)≤reciprocal (k+1) :=
    sum_le_sum_of_subset_of_nonneg h (fun _ hp _ => hpos hp)
  have B := reciprocal_le k
  have H : (harmonic k:ℝ)≤1+log ((k:ℝ)+1) := by
    by_cases hk : k=0
    · simp [hk,harmonic_zero]
    · apply (harmonic_le_one_add_log _).trans
      have hp : (0:ℝ)<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hlog : log (k:ℝ)≤log ((k:ℝ)+1) := log_le_log hp (by linarith)
      linarith only [hlog]
  rw [euler L hL]
  have P : (∏ p∈L.primeFactors,(1+1/((p:ℝ)-1)))≤exp (∑ p∈L.primeFactors,1/((p:ℝ)-1)) := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun p hp => add_nonneg zero_le_one (hpos (h hp)))
      (fun p _ => by linarith only [Real.add_one_le_exp (1/((p:ℝ)-1))])
  apply P.trans
  have E : exp (5+4*log ((k:ℝ)+1))=exp 5*((k:ℝ)+1)^4 := by
    rw [exp_add,show 4*log ((k:ℝ)+1)=log (((k:ℝ)+1)^4) by rw [log_pow];norm_num,exp_log (by positivity)]
  rw [←E]
  apply exp_le_exp.mpr
  linarith only [A,B,H]

#print axioms euler
#print axioms ratio
end
end Arxiv.«2501.03234».ThetaHorizontalUnitCost
