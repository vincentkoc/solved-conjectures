import PittelOneSharedWorker

/-! One lost worker name leaves at most one nonsingleton fibre. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

theorem private_of_near_full {n k : ℕ} (h : n^2≤k+1) (r : Rows n (Fin k)) (hc : Covers r) :
    Function.Injective (fun z : Fin n × Fin n => r z.1 z.2) ∨ ∃ a, PrivateExcept r a := by
  classical
  let g := fun z : Fin n × Fin n => r z.1 z.2
  by_cases hi : Function.Injective g
  · exact Or.inl hi
  · right
    simp only [Function.Injective,not_forall] at hi
    obtain ⟨u,v,huv⟩ := hi
    obtain ⟨hg,hne⟩ := huv
    have hv : g u=g v ∧ u≠v := ⟨hg,hne⟩
    let T := {z : Fin n × Fin n // z ≠ u}
    let g' := fun z : T => g z.val
    have surj : Function.Surjective g' := by
      intro a
      obtain ⟨i,j,he⟩ := hc a
      by_cases eq : (i,j)=u
      · exact ⟨⟨v,hv.2.symm⟩,hv.1.symm.trans (eq ▸ he)⟩
      · exact ⟨⟨(i,j),eq⟩,he⟩
    have cardT : Fintype.card T=n^2-1 := by
      change Fintype.card {z : Fin n × Fin n // ¬ z=u}=_
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      simp [pow_two]
    have lo := Fintype.card_le_of_surjective g' surj
    rw [cardT,Fintype.card_fin] at lo
    have inj := ((Fintype.bijective_iff_surjective_and_card g').2
      ⟨surj,by rw [cardT,Fintype.card_fin];omega⟩).1
    refine ⟨g u,?_⟩
    intro i j p q he hne
    by_cases e : (i,j)=u
    · exact congrArg g e
    by_cases e' : (p,q)=u
    · exact he.trans (congrArg g e')
    exact (hne (congrArg (fun z : T => z.val.1)
       (inj (a₁:=⟨(i,j),e⟩) (a₂:=⟨(p,q),e'⟩) he))).elim

theorem near_full_unique {n k : ℕ} (hn : 2≤n) (hk : n^2≤k+1)
    (r : Rows n (Fin k)) (hc : Covers r) (w : Fin k → Equiv.Perm (Fin n)) : slotCount r w=1 := by
  rcases private_of_near_full hk r hc with hi | ⟨a,ha⟩
  · exact unique_disjoint r hi w
  · exact unique_shared hn r a ha w

theorem coefficient_vanish {n k : ℕ} (hn : 2≤n) (hk : n^2≤k+1)
    (f : ℕ → ℝ) (h : f 1=0) : coefficient n k f=0 := by
  classical
  unfold coefficient
  apply sum_eq_zero
  intro r _
  simp [weight,near_full_unique hn hk r.val r.property,h,avg_const]

#print axioms Arxiv.«1701.08900».RankPatterns.private_of_near_full
#print axioms Arxiv.«1701.08900».RankPatterns.coefficient_vanish

end Arxiv.«1701.08900».RankPatterns
