import Erdos722NewImageExposure

/-! Mean cost of all new common blocks other than the forced block itself. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv
noncomputable section

private theorem erase_touching {X : Type*} [DecidableEq X] (W : Finset (Finset X)) (S B : Finset X) :
    (touching S W).erase B=touching S (W.erase B) := by
  ext H
  simp only [touching,mem_erase,mem_filter,and_assoc]

theorem rank_one_touching {X : Type*} [DecidableEq X] (W : Finset (Finset X)) (B : Finset X) :
    rankTail W B 1=touching B (W.erase B) := by
  ext H
  simp only [rankTail,touching,mem_filter]
  apply and_congr_right'
  constructor
  · intro pos
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(H∩B).card by omega)
    exact not_disjoint_iff.mpr ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
  · intro no
    obtain ⟨x,hH,hB⟩ := not_disjoint_iff.mp no
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hH,hB⟩⟩

theorem new_exposure_bound {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) {A B : Finset (Fin v)}
    (a : A∈D) (b : B∈T) (ht : 0<t) (large : 4*(2*t)≤v) :
    v*(∑ g : Perm (Fin v),((touching (A.map g.toEmbedding∪B) (winners D T (forceBlock A B g))).erase B).card) ≤
      ((2*t)^2*tailConstant t 0+tailConstant t 1)*Fintype.card (Perm (Fin v)) := by
  let W (g : Perm (Fin v)) := winners D T (forceBlock A B g)
  let L (g : Perm (Fin v)) := (touching (A.map g.toEmbedding) ((W g).erase B)).card
  let R (g : Perm (Fin v)) := (touching B ((W g).erase B)).card
  have bd (g : Perm (Fin v)) : ((touching (A.map g.toEmbedding∪B) (W g)).erase B).card≤L g+R g := by
    rw [erase_touching]
    exact touching_union _ _ _
  have left : v*(∑ g : Perm (Fin v),L g)≤(2*t)^2*tailConstant t 0*Fintype.card (Perm (Fin v)) :=
    new_image_exposure d e a b ht large
  have right : v*(∑ g : Perm (Fin v),R g)≤tailConstant t 1*Fintype.card (Perm (Fin v)) := by
    simpa only [R,W,rank_one_touching,pow_one] using forced_rank_average d e a b ht large 1
  calc
    _ ≤ v*(∑ g : Perm (Fin v),(L g+R g)) := Nat.mul_le_mul_left _ (sum_le_sum fun g _ => bd g)
    _ = v*(∑ g : Perm (Fin v),L g)+v*(∑ g : Perm (Fin v),R g) := by rw [sum_add_distrib,mul_add]
    _ ≤ _ := by rw [add_mul];exact Nat.add_le_add left right

#print axioms rank_one_touching
#print axioms new_exposure_bound
end
end Erdos722.PoissonOverlap
