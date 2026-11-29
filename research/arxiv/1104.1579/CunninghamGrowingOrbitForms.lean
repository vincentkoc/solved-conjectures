import CunninghamGrowingPresieve
import CunninghamSeedOrbitMask

/-! The slopes and determinants for the first H sites of both orbits cost
only linearly many prime factors. -/
namespace CunninghamChain.GrowingDepth
open Finset SeedClusters

def orbitForms (A : Finset ℕ) (D H : ℕ) : Finset (ℕ × ℕ) :=
  ((range (D+1) \ A).image fun i => (1,i)) ∪
    A.biUnion fun u => (range H).biUnion fun j =>
      {(2^(j+1),seedTerm true u (j+1)), (2^(j+1),seedTerm false u (j+1))}

theorem forms_card (A : Finset ℕ) (D H : ℕ) :
    (orbitForms A D H).card ≤ D+1 + A.card*(H*2) := by
  apply (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans ((card_le_card sdiff_subset).trans (card_range _).le)
  · apply card_biUnion_le_card_mul
    intro u _
    simpa only [card_range] using (card_biUnion_le_card_mul (range H) (fun j =>
      ({(2^(j+1),seedTerm true u (j+1)), (2^(j+1),seedTerm false u (j+1))} : Finset (ℕ×ℕ)))
      2 (fun j _ => card_le_two))

private theorem term_bound (b : Bool) (u j : ℕ) :
    seedTerm b u j+1 ≤ 2^j*(u+1) := by
  induction j with
  | zero => cases b <;> simp [seedTerm, firstKindTerm, secondKindTerm]
  | succ j ih =>
    cases b <;> simp only [seedTerm,Bool.false_eq_true,if_false,if_true,
      firstKindTerm,secondKindTerm,pow_succ',Nat.mul_assoc] at * <;> omega

theorem forms_valid {A : Finset ℕ} {D H : ℕ} (bounds : ∀ u∈A, 0<u ∧ u≤D)
    {f : ℕ×ℕ} (hf : f∈orbitForms A D H) :
    0<f.1 ∧ f.1≤2^(H+D+2) ∧ f.2≤2^(H+D+2) ∧
      ∀ v∈A, f.1*v≤2^(H+D+2) ∧ f.1*v≠f.2 := by
  have big : D+1 ≤ 2^(D+2) := (Nat.le_succ _).trans (show D+2<2^(D+2) from Nat.lt_two_pow_self).le
  have div : 2^(D+2) ≤ 2^(H+D+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases mem_union.mp hf with inactive|active
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp inactive
    obtain ⟨lim,miss⟩ := mem_sdiff.mp hi
    have il : i<D+1 := mem_range.mp lim
    refine ⟨by norm_num,by exact Nat.one_le_two_pow, (il.le.trans big).trans div,?_⟩
    intro v hv
    simp only [one_mul]
    exact ⟨((bounds v hv).2.trans (by omega : D≤2^(H+D+2))),fun eq => miss (eq ▸ hv)⟩
  · obtain ⟨u,hu,h⟩ := mem_biUnion.mp active
    obtain ⟨j,hj,pair⟩ := mem_biUnion.mp h
    have jl : j+1≤H := mem_range.mp hj
    have jp : 2^(j+1) ≤ 2^H := Nat.pow_le_pow_right (by decide) jl
    have size {z : ℕ} (zz : z≤D+1) : 2^(j+1)*z≤2^(H+D+2) := by
      rw [show H+D+2=H+(D+2) by omega, pow_add 2 H (D+2)]
      exact Nat.mul_le_mul jp (zz.trans big)
    have valid (b : Bool) :
        0<2^(j+1) ∧ 2^(j+1)≤2^(H+D+2) ∧ seedTerm b u (j+1)≤2^(H+D+2) ∧
        ∀ v∈A, 2^(j+1)*v≤2^(H+D+2) ∧ 2^(j+1)*v≠seedTerm b u (j+1) := by
      refine ⟨by positivity,Nat.pow_le_pow_right (by decide) (by omega),?_,?_⟩
      · exact (Nat.le_succ _).trans ((term_bound b u (j+1)).trans (size (Nat.succ_le_succ (bounds u hu).2)))
      · exact fun v hv => ⟨size ((bounds v hv).2.trans (Nat.le_succ _)),
          nonproportional_step b (bounds u hu).1 j v⟩
    simp only [mem_insert,mem_singleton] at pair
    rcases pair with rfl|rfl
    · exact valid true
    · exact valid false

#print axioms forms_card
#print axioms forms_valid
end CunninghamChain.GrowingDepth
