import Erdos478SievedIntervals
import Erdos478SchurLocalMass
import CunninghamBrunLowerSieve

/-! A finite lower sieve with depth controlled by the sum of local densities. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset Erdos478.SchurSieve

def sieveOrder (l : ℕ) := 2*(2*l+1)+1
def sieveError (Y l : ℕ) := (sieveOrder l+1)*((Y+2)^2)^(sieveOrder l)
def parameterWindow (Y l : ℕ) := 2*(sieveError Y l+2)*2^l

/-- A positive parameter survives all residue exclusions when the individual densities
are at most one half and their sum is at most one quarter of the depth parameter. -/
theorem positive_local_survivor {Y l : ℕ} (Q : Finset ℕ) (B : (q : ℕ) → Finset (ZMod q))
    (hp : ∀ q∈Q,q.Prime) (size : Q.card≤Y+1) (width : ∀ q∈Q,(B q).card≤Y+1)
    (localBound : ∀ q∈Q,0≤density B q ∧ density B q≤1/2)
    (total : ∑ q∈Q,density B q ≤ (l:ℝ)/4) :
    ∃ x, 0<x ∧ x<parameterWindow Y l ∧ ∀q∈Q,(x:ZMod q)∉B q := by
  classical
  let P := ∏ q∈Q,(1-density B q)
  let m := sieveOrder l
  let K := (2:ℝ)^l
  let E := sieveError Y l
  let N := parameterWindow Y l
  have posP : 0<P := prod_pos fun q hq => by linarith [(localBound q hq).2]
  have hu (q) (hq:q∈Q) : 0≤density B q ∧ density B q≤1 :=
    ⟨(localBound _ hq).1,(localBound _ hq).2.trans (by norm_num)⟩
  have hpmin := CunninghamChain.BrunBlocks.euler_lower Q _ _ localBound total
  have log2 : (1/2:ℝ)≤Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have powBound : Real.exp (2*((l:ℝ)/4)) ≤ K := by
    calc
      _ ≤ Real.exp ((l:ℝ)*Real.log 2) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) l)])
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hk : 1 ≤ K*P := by
    apply le_trans _ (mul_le_mul powBound hpmin (Real.exp_nonneg _) (by dsimp [K];positivity))
    rw [←Real.exp_add]
    simp
  have scale : (2:ℝ) ≤ 2^m*P^3 := by
    have pows : 2*K^3 ≤ (2:ℝ)^m := by
      dsimp [m,K,sieveOrder]
      rw [←pow_mul,←pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (2:ℝ) ≤ 2*(K*P)^3 := by linarith [one_le_pow₀ hk (n:=3)]
      _ ≤ _ := by rw [mul_pow,←mul_assoc];gcongr
  have tail : 2*moment Q (density B) m ≤ P := by
    have h := CunninghamChain.sieve_symmetric_tail_bound Q (density B) m hu
    change ((2:ℝ)^m*moment Q (density B) m)*P^2 ≤ 1 at h
    apply le_of_mul_le_mul_right (a:=(2:ℝ)^m*P^2) _ (by positivity)
    nlinarith only [h,scale]
  have cost : (∑ j∈range (m+1), ∑ T∈Q.powersetCard j, ∏ q∈T,((B q).card:ℝ)) ≤ E := by
    have cap : (Q.card+1)*(Y+1+1) ≤ (Y+2)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast (truncation_error Q (fun q => (B q).card) (Y+1) m width).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap m))
  have low := finite_lower B N Q hp hu (2*l+1)
  change (N:ℝ)*(P-moment Q (density B) m) -
    (∑ j∈range (m+1), ∑ T∈Q.powersetCard j, ∏ q∈T,((B q).card:ℝ)) ≤ _ at low
  have eqN : (N:ℝ) = 2*((E:ℝ)+2)*K := by simp [N,parameterWindow,E,K]
  have hc : 2 ≤ (survivors B N Q).card := by
    rw [eqN] at low
    have main := mul_le_mul_of_nonneg_left hk (show 0≤(E:ℝ)+2 by positivity)
    have main' := mul_le_mul_of_nonneg_left tail (show 0≤((E:ℝ)+2)*K by dsimp [K];positivity)
    exact_mod_cast (by nlinarith only [low,main,main',cost] : (2:ℝ) ≤ (survivors B N Q).card)
  obtain ⟨x,mem,nz⟩ : ∃ x∈survivors B N Q,x≠0 := by
    by_contra! no
    have sub : survivors B N Q ⊆ {0} := fun x hx => mem_singleton.mpr (no x hx)
    have bound := card_le_card sub
    simp at bound
    omega
  obtain ⟨rg,safe⟩ := mem_filter.mp mem
  exact ⟨x,Nat.pos_of_ne_zero nz,mem_range.mp rg,safe⟩

#print axioms positive_local_survivor
end Arxiv.«2211.10788».NeighborRoughGaps
