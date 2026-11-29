import ThetaNegativeRowPrimeSupport
import ThetaPrimeRationalSeparation
import ThetaRationalBoxScale
import ThetaPrimeSupportRemoval

/-! The primes forced by a small theta sum include many with no short rational congruence. -/
namespace Arxiv.«2501.03234».ThetaSeparatedNegativeRows
open Finset Real Filter ThetaNegativeDivisorRows ThetaBiasedDenominators ThetaNegativeRowPrimeSupport
open ThetaRemainingNegativeRows ThetaPrimeRationalSeparation ThetaRationalBoxScale ThetaPrimeSupportScale
noncomputable section

def survivors (p : ℕ) := support p \ exceptional p (width p)

def residual (p : ℕ) := ∑ j∈outside p (exceptional p (width p)),row p j

theorem signed : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤p*log (p:ℝ)/100 → residual p≤ -(p:ℝ)*log p/512 := by
  filter_upwards [ThetaNegativeRowPrimeSupport.signed,ThetaRationalBoxScale.bounds] with p h hW
  intro hp ho hS
  apply h hp ho hS _ (fun _ hq => prime hq)
  have hC := (count hW.1).trans hW.2
  exact hC.trans (by have := exp_pos (scale p);dsimp [capacity];linarith)

theorem growth (hR : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    -(p:ℝ)*log p/512<residual p) (n : ℕ) : type_of% (conjecture_4_4 n) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [signed,hR,hl.eventually_gt_atTop (100*(n:ℝ))] with p hh hu hlog
  intro hp ho
  have hS : (p:ℝ)*log p/100<(S p:ℝ) := by
    by_contra! h
    exact (hu hp ho).not_ge (hh hp ho h)
  change 100*(n:ℝ)<log (p:ℝ) at hlog
  have h := mul_lt_mul_of_pos_right hlog (Nat.cast_pos.mpr hp.pos : 0<(p:ℝ))
  exact_mod_cast (show (n:ℝ)*(p:ℝ)<(S p:ℝ) by linarith)

theorem original : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤p*log (p:ℝ)/100 →
    capacity p/2<((survivors p).card:ℝ) ∧
    ∀ q∈survivors p,q.Prime ∧ (∃ j∈range (p/2),biased p j ∧ q∣2*j+1) ∧
      ∀ a∈Icc 1 (width p),∀ b∈Icc 1 (width p),¬q∣a*p+b ∧ ¬q∣a*p-b := by
  filter_upwards [ThetaNegativeRowPrimeSupport.original,ThetaRationalBoxScale.bounds] with p h hW
  intro hp ho hS
  have hS' := h hp ho hS
  have hc := (count hW.1).trans hW.2
  have hU : (support p).card≤(survivors p).card+(exceptional p (width p)).card := by
    apply (card_le_card (t:=survivors p∪exceptional p (width p)) _).trans (card_union_le ..)
    intro q hq;by_cases he : q∈exceptional p (width p)
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hq,he⟩)
  have hh : ((support p).card:ℝ)≤(survivors p).card+(exceptional p (width p)).card := by exact_mod_cast hU
  refine ⟨by linarith only [hc,hS',hh],?_⟩
  intro q hq
  obtain ⟨hs,he⟩ := mem_sdiff.mp hq
  obtain ⟨j,hj,hqj⟩ := mem_biUnion.mp hs
  have hprime := Nat.prime_of_mem_primeFactors hqj
  refine ⟨hprime,⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,Nat.dvd_of_mem_primeFactors hqj⟩,?_⟩
  intro a ha b hb
  exact separated hprime hW.1 he ha hb

#print axioms signed
#print axioms original
#print axioms growth
end
end Arxiv.«2501.03234».ThetaSeparatedNegativeRows
