import Erdos722ConditionalImageIndependence
import Erdos722ConditionalRankTails

/-! Rank-tail expectations in the size-biased sample, with the normalizing fibre size cancelled. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv
noncomputable section

def tailConstant (t lo : ℕ) := ∑ i∈Ico lo t,(2*t).choose i*2^(2*t-i)*(2*t-i).factorial

theorem forced_rank_average {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) {A B : Finset (Fin v)}
    (a : A∈D) (b : B∈T) (ht : 0<t) (large : 4*(2*t)≤v) (lo : ℕ) :
    v^lo*(∑ g : Perm (Fin v),(rankTail (winners D T (forceBlock A B g)) B lo).card) ≤
      tailConstant t lo*Fintype.card (Perm (Fin v)) := by
  let Z (g : Perm (Fin v)) := (rankTail (winners D T g) B lo).card
  let S := v.choose (2*t)
  let F := imageFibre A B
  have total : (∑ g : Perm (Fin v),Z (forceBlock A B g))=S*∑ h∈F,Z h := by
    have h := force_total (d.1 A a) (e.1 B b) (fun g => (Z g:ℝ))
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have count : S*F.card=Fintype.card (Perm (Fin v)) := by
    simpa only [Fintype.card_fin] using fibre_sample_card (d.1 A a) (e.1 B b)
  have lim : v^lo*(∑ h∈F,Z h)≤tailConstant t lo*F.card := critical_tail_bound d e a b ht large lo
  change v^lo*(∑ g : Perm (Fin v),Z (forceBlock A B g))≤_
  rw [total,←count]
  calc
    _ = S*(v^lo*∑ h∈F,Z h) := by ring
    _ ≤ S*(tailConstant t lo*F.card) := Nat.mul_le_mul_left _ lim
    _ = _ := by ring

#print axioms tailConstant
#print axioms forced_rank_average
end
end Erdos722.PoissonOverlap
