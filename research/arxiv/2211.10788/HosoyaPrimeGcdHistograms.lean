import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.NumberTheory.PrimeCounting

/-! Empirical gcd histograms in ℓ¹. Their norm distance is twice total
variation when both histograms have total mass one. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Topology
open scoped Classical lp
noncomputable section

abbrev Histogram := lp (fun _ : ℕ => ℝ) 1
def atom (n : ℕ) : Histogram := lp.single 1 n (1:ℝ)
def histogram (S : Finset ℕ) (f : ℕ→ℕ) : Histogram :=
  (S.card:ℝ)⁻¹ • ∑ n∈S,atom (f n)

def empirical (x : ℕ) (f : ℕ→ℕ) := histogram x.primesLE f
def reduced (M : ℕ) := (range M).filter (·.Coprime M)
def residueLaw (M : ℕ) (f : ℕ→ℕ) := histogram (reduced M) f

theorem reduced_card (M : ℕ) : (reduced M).card=M.totient := by
  rw [Nat.totient_eq_card_coprime]
  unfold reduced
  congr 1
  ext a
  simp [Nat.coprime_comm]

theorem atom_val (n j : ℕ) : atom n j=if j=n then 1 else 0 := by
  by_cases h : j=n
  · subst j;simp [atom]
  · simp [atom,h]

theorem histogram_val (S : Finset ℕ) (f : ℕ→ℕ) (j : ℕ) :
    histogram S f j=((S.filter fun n => f n=j).card:ℝ)/S.card := by
  simp only [histogram,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sum,Finset.sum_apply,atom_val,smul_eq_mul]
  simp [eq_comm,sum_boole,div_eq_inv_mul]

theorem histogram_norm (S : Finset ℕ) (f : ℕ→ℕ) (h : S.Nonempty) : ‖histogram S f‖=1 := by
  have ts : (lp.tsumCLM (α:=ℕ) (𝕜:=ℝ) (E:=ℝ)) (histogram S f)=1 := by
    have one (n : ℕ) : lp.tsumCLM (α:=ℕ) (𝕜:=ℝ) (E:=ℝ) (atom n)=1 := by
      change (∑' j,atom n j)=1
      simp only [atom_val,tsum_ite_eq]
    simp [histogram,map_sum,one,(card_pos.mpr h).ne']
  apply le_antisymm
  · rw [histogram,norm_smul,Real.norm_of_nonneg (by positivity)]
    have up := norm_sum_le S (fun n => atom (f n))
    have a (n : ℕ) : ‖atom n‖=1 := by simp [atom]
    simp only [a,sum_const,nsmul_eq_mul,mul_one] at up
    exact (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq (by field_simp [(card_pos.mpr h).ne'])
  · have lower := lp.norm_tsum_le (histogram S f)
    change ‖(lp.tsumCLM (α:=ℕ) (𝕜:=ℝ) (E:=ℝ)) (histogram S f)‖≤_ at lower
    simpa [ts] using lower

theorem histogram_coupling (S : Finset ℕ) (f g : ℕ→ℕ) :
    ‖histogram S f-histogram S g‖ ≤ 2*((S.filter fun n => f n≠g n).card:ℝ)/S.card := by
  rw [histogram,histogram,←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  have bound := norm_sum_le S (fun n => atom (f n)-atom (g n))
  have per (n : ℕ) : ‖atom (f n)-atom (g n)‖ ≤ if f n≠g n then 2 else 0 := by
    split
    · simpa [atom,show (1:ℝ)+1=2 by norm_num] using norm_sub_le (atom (f n)) (atom (g n))
    · rename_i no
      rw [not_not.mp no,sub_self,norm_zero]
  have full := bound.trans (sum_le_sum (fun n _ => per n))
  apply (mul_le_mul_of_nonneg_left full (by positivity)).trans_eq
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  ring

#print axioms histogram_val
#print axioms histogram_norm
#print axioms histogram_coupling
end
end Arxiv.«2211.10788».ShiftedGcdLaw
