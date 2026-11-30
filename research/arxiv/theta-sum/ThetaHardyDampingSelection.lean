import ThetaHardyDampingPrimeSupply
import ThetaHardyIndependentShifts

/-! Choosing logarithmically many distinct prime coordinates inside one frequency band. -/
noncomputable section
open Finset Filter Real
namespace Arxiv.«2501.03234».ThetaHardyDampingSelection
open ThetaHardyDampingPrimeSupply ThetaHardyIndependentShifts

theorem select (x m : ℕ) (hc : m≤(band x).card) :
    ∃ l : List Prime, l.length=m ∧ (l.map Subtype.val).Nodup ∧ ∀ p∈l,x<p.1 ∧ p.1≤8*x := by
  classical
  obtain ⟨t,sub,tsize⟩ := Finset.exists_subset_card_eq hc
  let u := t.subtype Nat.Prime
  have prime (n : ℕ) (hn : n∈t) : n.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp (sub hn)).1
  have same : t.filter Nat.Prime=t := filter_eq_self.mpr prime
  refine ⟨u.toList,?_,u.nodup_toList.map Subtype.val_injective,?_⟩
  · rw [length_toList]
    simpa only [u,card_subtype,same] using (show (t.filter Nat.Prime).card=m by rw [same,tsize])
  · intro p hp
    have h := mem_filter.mp (sub (mem_subtype.mp (mem_toList.mp hp)))
    exact ⟨h.2,(Nat.mem_primesLE.mp h.1).1⟩

lemma room {K s : ℝ} (hK : 0<K) (hs : 0< s) :
    ∀ᶠ x : ℕ in atTop,∀ t : ℝ,1≤t → t≤(x:ℝ)^s → ⌈K*log t⌉₊≤(band x).card := by
  have positive : 0<log 2 := log_pos (by norm_num)
  have c : 0<log 2/(2*K*s) := by positivity
  filter_upwards [many,log_bound c,eventually_ge_atTop (1:ℕ)]
    with x size hlog one
  intro t ht top
  have pos : 0<(x:ℝ) := by exact_mod_cast one
  have tz : 0<t := by linarith
  have big := Real.log_le_log tz top
  rw [Real.log_rpow pos] at big
  have cap : K*log t≤log 2/2*sqrt (x:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hlog (mul_pos hK hs).le
    have eq : K*s*(log 2/(2*K*s)*sqrt (x:ℝ))=log 2/2*sqrt (x:ℝ) := by field_simp
    rw [eq] at H
    nlinarith only [H,mul_le_mul_of_nonneg_left big hK.le]
  exact Nat.ceil_le.mpr (cap.trans (by nlinarith only [size,mul_nonneg positive.le (sqrt_nonneg (x:ℝ))]))

#print axioms select
#print axioms room
end Arxiv.«2501.03234».ThetaHardyDampingSelection
