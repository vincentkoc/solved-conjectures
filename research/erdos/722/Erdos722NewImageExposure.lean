import Erdos722ForcedRankAverages
import Erdos722UniformImageContacts

/-! The old block image is independent of the forced permutation and sees few new common blocks. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv
noncomputable section

theorem new_image_exposure {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) {A B : Finset (Fin v)}
    (a : A∈D) (b : B∈T) (ht : 0<t) (large : 4*(2*t)≤v) :
    v*(∑ g : Perm (Fin v),(touching (A.map g.toEmbedding) ((winners D T (forceBlock A B g)).erase B)).card) ≤
      (2*t)^2*tailConstant t 0*Fintype.card (Perm (Fin v)) := by
  let k := 2*t
  let S := (univ : Finset (Fin v)).powersetCard k
  let M := v.choose k
  let F := imageFibre A B
  let R (h : Perm (Fin v)) := (winners D T h).erase B
  let cost (C : Finset (Fin v)) (h : Perm (Fin v)) := (touching C (R h)).card
  have law : (∑ g : Perm (Fin v),cost (A.map g.toEmbedding) (forceBlock A B g))=∑ C∈S,∑ h∈F,cost C h := by
    exact_mod_cast old_image_joint_sum (d.1 A a) (e.1 B b) (fun C h => (cost C h:ℝ))
  have point (h : Perm (Fin v)) : v*(∑ C∈S,cost C h)≤(R h).card*k*k*M := by
    apply uniform_image_contacts (by dsimp [k];omega)
    intro H mem
    exact e.1 H (mem_inter.mp (mem_erase.mp mem).2).2
  have count : M*F.card=Fintype.card (Perm (Fin v)) := by
    simpa only [Fintype.card_fin] using fibre_sample_card (d.1 A a) (e.1 B b)
  have lim : (∑ h∈F,(R h).card)≤tailConstant t 0*F.card := by
    simpa [rankTail,tailConstant,F,R] using critical_tail_bound d e a b ht large 0
  change v*(∑ g : Perm (Fin v),cost (A.map g.toEmbedding) (forceBlock A B g))≤k^2*tailConstant t 0*_
  rw [law,sum_comm,mul_sum,←count]
  calc
    _ ≤ ∑ h∈F,(R h).card*k*k*M := sum_le_sum fun h _ => point h
    _ = (∑ h∈F,(R h).card)*k*k*M := by simp only [sum_mul]
    _ ≤ (tailConstant t 0*F.card)*k*k*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lim))
    _ = _ := by ring

#print axioms new_image_exposure
end
end Erdos722.PoissonOverlap
