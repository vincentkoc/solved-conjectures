import Green53StepWordCentres

/-! # An upper bound from independent central binomial layers -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset Green53Threshold
open scoped Classical
variable {r n : ℕ}

noncomputable def middleBits (n L : ℕ) : Finset (Fin n → F) :=
  univ.filter fun x => |∑ k, spin (x k)|≤L

theorem middle_count (n L : ℕ) : (middleBits n L).card ≤ (L+1)*n.choose (n/2) := by
  classical
  let e (x : Fin n → F) (j) := Green53ParityThreshold.decode.symm (x j)
  let S := univ.filter fun x : Fin n → Bool => |(0:ℝ)+∑ j,(1:ℝ)*signBit (x j)|≤L*(1:ℝ)
  have cap := block_small_ball (univ : Finset (Fin n)) (fun _ => (1:ℝ)) 1 0 L
    (by norm_num) (by simp)
  have ok (v : F) : signBit (Green53ParityThreshold.decode.symm v)=spin v := by
    rcases (show ∀ a:F, a=0 ∨ a=1 by decide) v with h|h <;> subst v <;> norm_num [Green53ParityThreshold.decode,signBit,spin]
  have inject : Function.Injective e := fun x y h => funext (fun j =>
    Green53ParityThreshold.decode.symm.injective (congrFun h j))
  have count : (middleBits n L).card≤S.card := by
    apply card_le_card_of_injOn e _ inject.injOn
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [e,ok] using (mem_filter.mp hx).2
  apply count.trans
  simp only [card_univ,Fintype.card_fin,Nat.sub_self,pow_zero,one_mul] at cap
  have same : @Pi.instFintype (Fin n) (fun _ => Bool) (fun a b => Classical.propDecidable (a=b)) (Fin.fintype n) (fun _ => Bool.fintype) = @Pi.instFintype (Fin n) (fun _ => Bool) (instDecidableEqFin n) (Fin.fintype n) (fun _ => Bool.fintype) := Subsingleton.elim _ _
  rw [same] at cap
  simpa [S] using cap

theorem block_caps (L : ℕ) {x : Fin (r+1) × Fin n → F}
    (h : x∈Green53AlignedBallPatterns.slab (fun i => stepCentre i) L) (j : Fin (r+1)) :
    (fun k => x (j,k))∈middleBits n L := by
  classical
  have cap (i : Fin (r+1)) : |rowScore (stepCentre i) x|≤L := (mem_filter.mp h).2 i
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change |blockScore x j|≤L
  refine Fin.lastCases ?_ (fun i => ?_) j
  · obtain ⟨z₁,z₂⟩ := abs_le.mp (cap 0)
    obtain ⟨q₁,q₂⟩ := abs_le.mp (cap (Fin.last r))
    have last := last_difference x
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨z₁,z₂⟩ := abs_le.mp (cap i.castSucc)
    obtain ⟨q₁,q₂⟩ := abs_le.mp (cap i.succ)
    have line := step_difference i x
    rw [abs_le]; constructor <;> linarith
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.middleBits
#print axioms Green53AlignedGaussianWindows.middle_count
#print axioms Green53AlignedGaussianWindows.block_caps
