import ThetaHardyThresholdSandwich

/-! At a fixed square-root height, only a thin set of primitive pairs can have large grid error. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyThinPairs
open ThetaHardyThresholdSandwich ThetaHardyExtremeCutoff ThetaExtremeHardyLabels
open ThetaHardyFareyEstimate ThetaPrimitiveHardyInjection
open ThetaRationalRows (row)

def thin (U K : ℕ) := (labels U).filter fun z => z.1≤K ∨ z.2≤K

theorem size (U K : ℕ) : (thin U K).card≤2*U*K := by
  let a := Icc 1 K ×ˢ Icc 1 U
  let b := Icc 1 U ×ˢ Icc 1 K
  have h : thin U K ⊆ a∪b := by
    rintro ⟨u,v⟩ hz
    obtain ⟨m,t⟩ := mem_filter.mp hz
    obtain ⟨hu,hv,_,_,_,_⟩ := spec.mp m
    rcases t with t|t
    · exact mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr ⟨hu.1,t⟩,mem_Icc.mpr hv⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr hu,mem_Icc.mpr ⟨hv.1,t⟩⟩)
  have e := (card_le_card h).trans (card_union_le ..)
  calc
    _ ≤ K*U+U*K := by simpa [a,b,card_product,Nat.card_Icc] using e
    _ = _ := by ring

def allowance (U K : ℕ) : ℝ := 4*(U:ℝ)/K+2

theorem approximate {p U K u b : ℕ} [Fact p.Prime] (hp : p%2=1) (up : U<p)
    (k : 0<K) (z : (u,b)∈labels U) (t : (u,b)∉thin U K) :
    |(row (slope p u b):ℝ)-(p:ℝ)/(u*b:ℕ)|≤allowance U K := by
  obtain ⟨hu,hb,ou,ob,c,prod⟩ := spec.mp z
  have hk : K<u ∧ K<b := by
    simpa [thin,z,not_or] using t
  have ud : u*K≤U := (Nat.mul_le_mul_left u hk.2.le).trans prod
  have bd : b*K≤U := (Nat.mul_le_mul_left b hk.1.le).trans (by simpa [mul_comm] using prod)
  have kp : 0<(K:ℝ) := Nat.cast_pos.mpr k
  have ur : (u:ℝ)≤U/K := (le_div_iff₀ kp).mpr (by exact_mod_cast ud)
  have br : (b:ℝ)≤U/K := (le_div_iff₀ kp).mpr (by exact_mod_cast bd)
  have q := individual hp hu.1 hb.1 c (unit p u) (unit p b)
    (unit_coe hu.1 (hu.2.trans_lt up)) (unit_coe hb.1 (hb.2.trans_lt up))
  rw [if_pos ⟨ou,ob⟩] at q
  apply q.trans
  unfold allowance
  rw [mul_div_assoc]
  linarith only [ur,br]

#print axioms size
#print axioms approximate
end Arxiv.«2501.03234».ThetaHardyThinPairs
