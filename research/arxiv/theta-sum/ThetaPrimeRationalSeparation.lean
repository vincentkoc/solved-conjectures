import ThetaPrimeSupportEnvelope
import Mathlib.Analysis.Complex.ExponentialBounds

/-! How many primes can make one of a box of short rational congruences hold? -/
namespace Arxiv.«2501.03234».ThetaPrimeRationalSeparation
open Finset Real
noncomputable section

def pairs (H : ℕ) := Icc 1 H ×ˢ Icc 1 H
def exceptional (p H : ℕ) := (pairs H).biUnion (fun w =>
  (w.1*p+w.2).primeFactors ∪ (w.1*p-w.2).primeFactors)

theorem prime {p H q : ℕ} (hq : q∈exceptional p H) : q.Prime := by
  obtain ⟨w,_,h⟩ := mem_biUnion.mp hq
  rcases mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors h

private theorem omega_le {m : ℕ} (hm : 0 < m) :
    (m.primeFactors.card:ℝ)≤2*log (m:ℝ) := by
  let P := m.primeFactors
  have h₂ : 2^P.card ≤ ∏ q∈P,q := by
    simpa using prod_le_prod' (g:=fun q : ℕ => q) (f:=fun _ => 2)
      (fun q (hq : q∈P) => (Nat.prime_of_mem_primeFactors hq).two_le)
  have h := h₂.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
  have hh := log_le_log (show (0:ℝ)<2^P.card by positivity) (show (2:ℝ)^P.card≤m by exact_mod_cast h)
  rw [log_pow] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg P.card (α:=ℝ))]

theorem count {p H : ℕ} (hp : H<p) :
    ((exceptional p H).card:ℝ)≤4*(H:ℝ)^2*log ((p:ℝ)^3) := by
  let f (w : ℕ×ℕ) := (w.1*p+w.2).primeFactors ∪ (w.1*p-w.2).primeFactors
  have h₁ (w : ℕ×ℕ) (hw : w∈pairs H) : ((f w).card:ℝ)≤4*log ((p:ℝ)^3) := by
    obtain ⟨ha,hb⟩ := mem_product.mp hw
    obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
    obtain ⟨hb,hb'⟩ := mem_Icc.mp hb
    have hm : w.2<w.1*p := lt_of_lt_of_le (hb'.trans_lt hp) (by simpa using Nat.mul_le_mul_right p ha)
    have hu : w.1*p+w.2≤p^3 := by
      have h₃ : 2≤p := by omega
      calc _ ≤ p*p+p := by gcongr <;> omega
           _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (p*p) h₃,Nat.mul_le_mul_left p h₃]
    have hadd : 0<w.1*p+w.2 := by omega
    have hsub : 0<w.1*p-w.2 := by omega
    have hL {n : ℕ} (hn : 0<n) (h : n≤p^3) : log (n:ℝ)≤log ((p:ℝ)^3) :=
      log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast h)
    have hc : ((f w).card:ℝ)≤((w.1*p+w.2).primeFactors.card:ℝ)+(w.1*p-w.2).primeFactors.card := by exact_mod_cast card_union_le _ _
    have hp₁ := hL hadd hu
    have hp₂ := hL hsub (le_trans (by omega) hu)
    linarith only [hc,hp₁,hp₂,omega_le hadd,omega_le hsub]
  have hc : (exceptional p H).card≤∑ w∈pairs H,(f w).card := card_biUnion_le
  calc _ ≤ ∑ w∈pairs H,((f w).card:ℝ) := by exact_mod_cast hc
       _ ≤ ∑ _w∈pairs H,4*log ((p:ℝ)^3) := sum_le_sum h₁
       _ = _ := by simp [pairs];ring

theorem separated {p H q : ℕ} (hq : q.Prime) (hp : H<p) (h : q∉exceptional p H)
    {a b : ℕ} (ha : a∈Icc 1 H) (hb : b∈Icc 1 H) :
    ¬q∣a*p+b ∧ ¬q∣a*p-b := by
  have hw : (a,b)∈pairs H := mem_product.mpr ⟨ha,hb⟩
  have ha' := (mem_Icc.mp ha).1
  have hb' := mem_Icc.mp hb
  have hm : b<a*p := lt_of_lt_of_le (hb'.2.trans_lt hp) (by simpa using Nat.mul_le_mul_right p ha')
  constructor
  · intro hd;apply h;apply mem_biUnion.mpr
    exact ⟨(a,b),hw,mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hq,hd,by dsimp;omega⟩)⟩
  · intro hd;apply h;apply mem_biUnion.mpr
    exact ⟨(a,b),hw,mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq,hd,by dsimp;omega⟩)⟩

#print axioms count
#print axioms separated
end
end Arxiv.«2501.03234».ThetaPrimeRationalSeparation
