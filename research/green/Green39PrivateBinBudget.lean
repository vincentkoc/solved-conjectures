import Green39QuotaBlockCertificates
import Green39PrivateBinTail

/-! # A finite bound for an adaptive subcover within a cyclic interval -/

open Finset Real Green39CompositionPolyaStep Green39CyclicGapLaw Green39ContainedSampleRooting
open Green39QuotaBlockCertificates Green39MatchedGapAvoidance Green39PackedDeletionRate
open Green39IndependentSliceProbability Green39DirectedGapMarks
open scoped Classical Pointwise

namespace Green39PrivateBinBudget

theorem fits {m w j : ℕ} (h : j ∈ range (m/w)) : j*w+w ≤ m := by
  have le := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (mem_range.mp h))
  rw [Nat.succ_mul] at le
  exact le.trans (Nat.div_mul_le_self ..)

theorem bound {p k m w : ℕ} [NeZero p] (large : 2 ≤ k) (fit : k ≤ p) (short : m < p)
    (wp : 0 < w) (room : 2*(m+w-1) ≤ p-k) (C : ℕ) {x : ℝ} (nn : 0 ≤ x) :
    chance (within (progression (1:ZMod p) m) (C*w)) k ≤
      (1+x)^C*((1+x*exp (-(cost k (p-k) (m+w-1) w)))/(1+x))^(m/w) := by
  classical
  let V := range (m/w)
  let W := layer (Fin k) (p-k)
  let P := witnessed (k:=k) m w
  let E := fun f => (V.filter fun j => P j f).card ≤ C
  have necessary (A : {A : Finset (ZMod p) // A.card=k ∧ 0∈A})
      (h : within (progression 1 m) (C*w) A.1) : E (coordinates fit A).1 := by
    obtain ⟨T,sub,small,cover⟩ := h
    let D := V.filter fun j => P j (coordinates fit A).1
    have fD : ∀ j∈D, j*w+w ≤ m := fun j hj => fits (mem_filter.mp hj).1
    have lim := Green39AdaptivePrivateBins.cardinality fit short A T sub cover D fD (by
      intro j hj
      obtain ⟨i,left,right⟩ := (mem_filter.mp hj).2
      exact ⟨first i,left,(next i).symm ▸ right⟩)
    exact (Nat.mul_le_mul_right_iff wp).mp (lim.trans small)
  have base := invariant_bound (by omega : 0<k) fit _ (invariant _ _) E necessary
  have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have pop : 0<W.card := pos (I:=Fin k) (p-k)
  refine base.trans ?_
  have h := Green39PrivateBinTail.tail W V P C nn pop (τ:=exp (-(cost k (p-k) (m+w-1) w))) (by
    intro D sub
    have est := avoiding large wp room D (fun j hj => fits (sub hj))
    rw [mean,div_le_iff₀ (by exact_mod_cast pop)] at est
    rw [←exp_nat_mul]
    dsimp only [W,P]
    simpa only [mul_comm] using est)
  simp only [V,card_range] at h
  apply le_trans (le_of_eq ?_) h
  congr 2
  apply congrArg (fun s : Finset (Fin k →₀ ℕ) => s.card)
  ext f
  simp [E,V,W,P]

#print axioms fits
#print axioms bound

end Green39PrivateBinBudget
