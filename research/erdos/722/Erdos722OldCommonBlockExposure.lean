import Erdos722RelabelledBlockContacts

/-! The old common blocks changed by a forced image have mean cost at most twice the point-incidence ratio. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

theorem old_exposure_bound {v t k : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t k) (e : T.IsBlockDesign t k) (ht : 1≤t) (tk : t≤k)
    (g : Perm (Fin v)) :
    v*(∑ A∈D,∑ B∈T,(touching (A.map g.toEmbedding∪B) (winners D T g)).card) ≤
      2*(common D T g)*k^2*D.card*T.card := by
  let W := winners D T g
  let C (A : Finset (Fin v)) := (touching (A.map g.toEmbedding) W).card
  let Y (B : Finset (Fin v)) := (touching B W).card
  have sizes (H) (hH : H∈W) : H.card=k := e.1 H (mem_inter.mp hH).2
  have left : v*(∑ A∈D,C A)≤W.card*k*k*D.card := old_contact_sum d ht tk g W sizes
  have right : v*(∑ B∈T,Y B)≤W.card*k*k*T.card := by
    have ident (A : Finset (Fin v)) : A.map (1 : Perm (Fin v)).toEmbedding=A := by
      change A.map (Function.Embedding.refl _)=A
      simp
    simpa only [Y,ident] using old_contact_sum e ht tk (1 : Perm (Fin v)) W sizes
  have cover : (∑ A∈D,∑ B∈T,(touching (A.map g.toEmbedding∪B) W).card) ≤
      ∑ A∈D,∑ B∈T,(C A+Y B) := by
    exact sum_le_sum fun A _ => sum_le_sum fun B _ => touching_union _ _ _
  have sep : (∑ A∈D,∑ B∈T,(C A+Y B)) = T.card*(∑ A∈D,C A)+D.card*(∑ B∈T,Y B) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum]
  change v*_ ≤ 2*W.card*k^2*D.card*T.card
  calc
    _ ≤ v*(T.card*(∑ A∈D,C A)+D.card*(∑ B∈T,Y B)) := Nat.mul_le_mul_left v (cover.trans_eq sep)
    _ = T.card*(v*∑ A∈D,C A)+D.card*(v*∑ B∈T,Y B) := by ring
    _ ≤ T.card*(W.card*k*k*D.card)+D.card*(W.card*k*k*T.card) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ left) (Nat.mul_le_mul_left _ right)
    _ = _ := by ring

#print axioms old_exposure_bound
end
end Erdos722.PoissonOverlap
