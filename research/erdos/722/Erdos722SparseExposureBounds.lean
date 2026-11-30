import Erdos722SparseConditionalTails
import Erdos722NewCommonBlockExposure
import Erdos722OldCommonBlockExposure

/-! Contact estimates for the original and forced permutations with unequal source and target densities. -/
namespace Erdos722.SparseTarget
open Finset Equiv PoissonOverlap GlobalOverlap
noncomputable section

theorem old_contact_cap {v k P : ℕ} {D : Finset (Finset (Fin v))}
    (degrees : ∀ x,pointLoad D x≤P) (g : Perm (Fin v)) (W : Finset (Finset (Fin v)))
    (size : ∀ H∈W,H.card=k) :
    (∑ A∈D,(touching (A.map g.toEmbedding) W).card) ≤ W.card*(k*P) := by
  rw [sum_mapped_contacts]
  calc
    _ ≤ ∑ _H∈W,k*P := by
      exact sum_le_sum fun H hH => by
        simpa only [card_map,size H hH] using touching_cap degrees (H.map g.symm.toEmbedding)
    _ = _ := by simp

theorem sparse_old_exposure {v k P Q : ℕ} {D T : Finset (Finset (Fin v))}
    (t : ∀ B∈T,B.card=k) (dload : ∀ x,pointLoad D x≤P) (tload : ∀ x,pointLoad T x≤Q)
    (g : Perm (Fin v)) :
    (∑ A∈D,∑ B∈T,(touching (A.map g.toEmbedding∪B) (winners D T g)).card) ≤
      common D T g*k*(T.card*P+D.card*Q) := by
  let W := winners D T g
  let C (A : Finset (Fin v)) := (touching (A.map g.toEmbedding) W).card
  let Y (B : Finset (Fin v)) := (touching B W).card
  have size (H) (hH : H∈W) : H.card=k := t H (mem_inter.mp hH).2
  have left : (∑ A∈D,C A)≤W.card*(k*P) := old_contact_cap dload g W size
  have right : (∑ B∈T,Y B)≤W.card*(k*Q) := by
    have ident (B : Finset (Fin v)) : B.map (1 : Perm (Fin v)).toEmbedding=B := by
      change B.map (Function.Embedding.refl _)=B
      simp
    simpa only [Y,ident] using old_contact_cap tload (1 : Perm (Fin v)) W size
  calc
    _ ≤ ∑ A∈D,∑ B∈T,(C A+Y B) := sum_le_sum fun A _ => sum_le_sum fun B _ => touching_union _ _ _
    _ = T.card*(∑ A∈D,C A)+D.card*(∑ B∈T,Y B) := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum]
    _ ≤ T.card*(W.card*(k*P))+D.card*(W.card*(k*Q)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ left) (Nat.mul_le_mul_left _ right)
    _ = _ := by change _=W.card*k*_;ring

theorem sparse_new_image {v k U : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (target : ∀ B∈T,B.card=k) {A B : Finset (Fin v)}
    (a : A∈D) (b : B∈T) (fit : 1≤k)
    (allBound : (∑ h∈imageFibre A B,((winners D T h).erase B).card)≤U*(imageFibre A B).card) :
    v*(∑ g : Perm (Fin v),(touching (A.map g.toEmbedding) ((winners D T (forceBlock A B g)).erase B)).card)
      ≤ k^2*U*Fintype.card (Perm (Fin v)) := by
  let S := (univ : Finset (Fin v)).powersetCard k
  let M := v.choose k
  let F := imageFibre A B
  let R (h : Perm (Fin v)) := (winners D T h).erase B
  let cost (C : Finset (Fin v)) (h : Perm (Fin v)) := (touching C (R h)).card
  have law : (∑ g : Perm (Fin v),cost (A.map g.toEmbedding) (forceBlock A B g))=∑ C∈S,∑ h∈F,cost C h := by
    exact_mod_cast old_image_joint_sum (uniform A a) (target B b) (fun C h => (cost C h:ℝ))
  have point (h : Perm (Fin v)) : v*(∑ C∈S,cost C h)≤(R h).card*k*k*M := by
    apply uniform_image_contacts fit
    intro H mem
    exact target H (mem_inter.mp (mem_erase.mp mem).2).2
  have count : M*F.card=Fintype.card (Perm (Fin v)) := by
    simpa only [Fintype.card_fin] using fibre_sample_card (uniform A a) (target B b)
  have lim : (∑ h∈F,(R h).card)≤U*F.card := by
    exact allBound
  change v*(∑ g : Perm (Fin v),cost (A.map g.toEmbedding) (forceBlock A B g))≤k^2*U*_
  rw [law,sum_comm,mul_sum,←count]
  calc
    _ ≤ ∑ h∈F,(R h).card*k*k*M := sum_le_sum fun h _ => point h
    _ = (∑ h∈F,(R h).card)*k*k*M := by simp only [sum_mul]
    _ ≤ (U*F.card)*k*k*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lim))
    _ = _ := by ring


theorem sparse_new_exposure {v k U R : ℕ} {D T : Finset (Finset (Fin v))}
    (uniform : ∀ A∈D,A.card=k) (target : ∀ B∈T,B.card=k) {A B : Finset (Fin v)}
    (a : A∈D) (b : B∈T) (fit : 1≤k)
    (allBound : (∑ h∈imageFibre A B,((winners D T h).erase B).card)≤U*(imageFibre A B).card)
    (touchBound : v*(∑ h∈imageFibre A B,(touching B ((winners D T h).erase B)).card)≤R*(imageFibre A B).card) :
    v*(∑ g : Perm (Fin v),((touching (A.map g.toEmbedding∪B) (winners D T (forceBlock A B g))).erase B).card)
      ≤ (k^2*U+R)*Fintype.card (Perm (Fin v)) := by
  let Z (h : Perm (Fin v)) := (touching B ((winners D T h).erase B)).card
  let F := imageFibre A B
  let M := v.choose k
  let G := Fintype.card (Perm (Fin v))
  have total : (∑ g : Perm (Fin v),Z (forceBlock A B g)) = M*∑ h∈F,Z h := by
    have hh := force_total (uniform A a) (target B b) (fun h => (Z h:ℝ))
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh
  have count : M*F.card=G := by
    simpa only [Fintype.card_fin] using fibre_sample_card (uniform A a) (target B b)
  have right : v*(∑ g : Perm (Fin v),Z (forceBlock A B g)) ≤ R*G := by
    rw [total,←count]
    calc
      _ = M*(v*∑ h∈F,Z h) := by ring
      _ ≤ M*(R*F.card) := Nat.mul_le_mul_left _ touchBound
      _ = _ := by ring
  let W (g : Perm (Fin v)) := winners D T (forceBlock A B g)
  let L (g : Perm (Fin v)) := (touching (A.map g.toEmbedding) ((W g).erase B)).card
  have each (g : Perm (Fin v)) :
      ((touching (A.map g.toEmbedding∪B) (W g)).erase B).card ≤ L g+Z (forceBlock A B g) := by
    have eq : (touching (A.map g.toEmbedding∪B) (W g)).erase B =
        touching (A.map g.toEmbedding∪B) ((W g).erase B) := by ext H;simp only [touching,mem_erase,mem_filter,and_assoc]
    rw [eq]
    exact touching_union _ _ _
  have left : v*(∑ g : Perm (Fin v),L g)≤k^2*U*G := sparse_new_image uniform target a b fit allBound
  calc
    _ ≤ v*∑ g : Perm (Fin v),(L g+Z (forceBlock A B g)) := Nat.mul_le_mul_left _ (sum_le_sum fun g _ => each g)
    _ = v*(∑ g : Perm (Fin v),L g)+v*(∑ g : Perm (Fin v),Z (forceBlock A B g)) := by rw [sum_add_distrib,mul_add]
    _ ≤ _ := by rw [add_mul];exact Nat.add_le_add left right

#print axioms sparse_new_exposure

#print axioms old_contact_cap
#print axioms sparse_old_exposure
#print axioms sparse_new_image
end
end Erdos722.SparseTarget
