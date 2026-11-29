import ThetaBiasedDenominators
import ThetaPrimeSupportScale

/-! Every small prime theta sum needs many prime divisors of substantially negative rows. -/
namespace Arxiv.«2501.03234».ThetaNegativeRowPrimeSupport
open Finset Filter Real ThetaNegativeDivisorRows ThetaRemainingNegativeRows
open ThetaBiasedDenominators ThetaPrimeSupportScale
noncomputable section

def support (p : ℕ) := ((range (p/2)).filter (biased p)).biUnion (fun j => (2*j+1).primeFactors)

theorem signed : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤p*log (p:ℝ)/100 → ∀ P : Finset ℕ,(∀ q∈P,q.Prime) → (P.card:ℝ)≤capacity p →
    ∑ j∈outside p P,row p j≤ -(p:ℝ)*log p/512 := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ThetaPrimeSupportScale.bounds,hlog.eventually_ge_atTop 1,eventually_ge_atTop (36:ℕ)]
    with p h hL h36
  intro hp ho hS P hP hcard
  let : Fact p.Prime := ⟨hp⟩
  apply remaining (y:=cutoff p) (Nat.odd_iff.mp ho) h36 hS hP h.1 h.2.1 _ h.2.2.2
  apply le_trans _ h.2.2.1
  exact mul_le_mul_of_nonneg_right hcard (by change 1≤log (p:ℝ) at hL;linarith)

theorem aggregate : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤p*log (p:ℝ)/100 → ∀ P : Finset ℕ,(∀ q∈P,q.Prime) → (P.card:ℝ)≤capacity p →
    ∑ j∈(outside p P).filter (biased p),row p j≤ -(p:ℝ)*log p/1024 := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [signed,hl.eventually_ge_atTop 1] with p h hL
  intro hp ho hS P hP hcard
  exact strong hp.two_le hL (h hp ho hS P hP hcard)

theorem original : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤p*log (p:ℝ)/100 → capacity p<((support p).card:ℝ) := by
  filter_upwards [aggregate] with p h
  intro hp ho hS
  by_contra! hcard
  have hp' (q : ℕ) (hq : q∈support p) : q.Prime := by
    obtain ⟨j,_,hq⟩ := mem_biUnion.mp hq
    exact Nat.prime_of_mem_primeFactors hq
  have hR := h hp ho hS (support p) hp' hcard
  have hz : (outside p (support p)).filter (biased p)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hout,hb⟩ := mem_filter.mp hj
    obtain ⟨hj,hn⟩ := mem_filter.mp hout
    exact hn (fun q hq => mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hb⟩,hq⟩)
  rw [hz,sum_empty] at hR
  have hp₀ : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hl : 0<log (p:ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  nlinarith only [hR,mul_pos hp₀ hl]

theorem growth (H : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → ((support p).card:ℝ)≤capacity p)
    (n : ℕ) : type_of% (conjecture_4_4 n) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [original,H,hl.eventually_gt_atTop (100*(n:ℝ))] with p hh hu hlog
  intro hp ho
  have hS : (p:ℝ)*log p/100<(S p:ℝ) := by
    by_contra! h
    exact (hh hp ho h).not_ge (hu hp ho)
  change 100*(n:ℝ)<log (p:ℝ) at hlog
  have h := mul_lt_mul_of_pos_right hlog (Nat.cast_pos.mpr hp.pos : 0<(p:ℝ))
  exact_mod_cast (show (n:ℝ)*(p:ℝ)<(S p:ℝ) by linarith)

#print axioms signed
#print axioms aggregate
#print axioms original
#print axioms growth
end
end Arxiv.«2501.03234».ThetaNegativeRowPrimeSupport
