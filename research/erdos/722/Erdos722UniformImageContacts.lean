import Erdos722RelabelledBlockContacts

/-! A uniform k-point image meets any k-point block with probability at most k²/v. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv
noncomputable section

theorem uniform_image_contacts {v k : ℕ} (hk : 1≤k) (W : Finset (Finset (Fin v)))
    (size : ∀ H∈W,H.card=k) :
    v*(∑ C∈(univ : Finset (Fin v)).powersetCard k,(touching C W).card) ≤
      W.card*k*k*(v.choose k) := by
  let S := (univ : Finset (Fin v)).powersetCard k
  let d := (v-1).choose (k-1)
  have reg (x : Fin v) : pointLoad S x=d := by
    simpa [pointLoad,S,d] using card_filter_powersetCard_subset ({x} : Finset (Fin v)) univ k
      (subset_univ _) (by simpa using hk)
  have total := point_load_total S (k:=k) (fun H hH => (mem_powersetCard.mp hH).2)
  simp only [reg,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin] at total
  have on (H) (hw : H∈W) : v*(touching H S).card≤k*k*S.card := by
    have bd := contact_bound S H
    simp only [reg,sum_const,nsmul_eq_mul,Nat.cast_id,size H hw] at bd
    calc _ ≤ v*(k*d) := Nat.mul_le_mul_left _ bd
         _ = k*(v*d) := by ac_rfl
         _ = _ := by rw [total];ac_rfl
  have idmap (H : Finset (Fin v)) : H.map (1 : Perm (Fin v)).toEmbedding=H := by
    change H.map (Function.Embedding.refl _)=H
    simp
  have trans := sum_mapped_contacts S W (1 : Perm (Fin v))
  change (∑ C∈S,(touching (C.map (1 : Perm (Fin v)).toEmbedding) W).card)=
    ∑ H∈W,(touching (H.map (1 : Perm (Fin v)).toEmbedding) S).card at trans
  simp only [idmap] at trans
  change v*(∑ C∈S,(touching C W).card)≤_
  rw [trans,mul_sum]
  calc _ ≤ ∑ _H∈W,k*k*S.card := sum_le_sum on
       _ = _ := by simp [S,mul_assoc]

#print axioms uniform_image_contacts
end
end Erdos722.PoissonOverlap
