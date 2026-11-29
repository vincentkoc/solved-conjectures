import Erdos722CarrierOverlapScale
import Erdos722GlobalOverlapDiscrepancy
import Erdos722GlobalVarianceExpansion

/-! Pairwise global moments and exceptional carrier-preserving relabellings on the quadratic family. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv Erdos722.BlockRefinements Erdos722.RefinementPacking
noncomputable section

theorem quadratic_family_global_overlap (d a : ℕ) (hd : 32≤d) (ha : 1≤a) (ak : a≤tiltRank d) :
    let q := 4^d
    let v := q^2+1
    ∃ (A : Finset (Finset (Fin v))) (F : Finset (Finset (Finset (Fin v)))),
      A.IsBlockDesign 3 (q+1) ∧ 2^(16*a*d*q^2)≤F.card ∧
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H⊆A.biUnion (fun P => P.powersetCard 5)) ∧
      ∀ H∈F,∀ K∈F,
        (∑ g : Perm (Fin v),((common K H g:ℝ)-mean5 v)^2)=
          Fintype.card (Perm (Fin v))*mean5 v*(1+correction v) ∧
        upperShare K H ((v:ℝ)/4*mean5 v)≤2560/(v:ℝ)^3 ∧
        (H≠K → ∀ g : Perm (Fin v),relabel g A=A → (v:ℝ)/4*mean5 v<(common K H g:ℝ)) := by
  let q := 4^d
  let v := q^2+1
  have hq : 4≤q := Nat.pow_le_pow_right (by decide : 0<4) (by omega : 1≤d)
  have hv : 17≤v := Nat.succ_le_succ (Nat.pow_le_pow_left hq 2)
  obtain ⟨A,F,master,design,many,_,sep⟩ := ranked_centered_steiner d a hd ha ak
  refine ⟨A,F,master,many,fun H h => ⟨(design H h).1,(design H h).2.2⟩,?_⟩
  intro H h K k
  refine ⟨exact_variance_sum (by omega : 10≤v) (design K k).1 (design H h).1,
    quadratic_tail hv (design K k).1 (design H h).1,?_⟩
  intro ne g stable
  rw [common_relabel]
  exact (carrier_floor hq rfl (design H h).1 (centered_error_half hd ha ak)).trans_lt ((sep H h K k ne g).2.2 stable).1

#print axioms quadratic_family_global_overlap
end
end Erdos722.GlobalOverlap
