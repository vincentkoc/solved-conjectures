import FormalConjectures.Wikipedia.CarmichaelTotient

/-! # Totient multiplicities in a translated interval -/

open Finset
namespace CarmichaelTotient.LocalMultiplicities

def interval (A H : ℕ) : Finset ℕ := Ioc A (A+H)

def partners (A H n : ℕ) : Finset ℕ := (interval A H).filter (fun m ↦ m.totient=n.totient)

def rareInputs (A H K : ℕ) : Finset ℕ :=
  (interval A H).filter (fun n ↦ (partners A H n).card < K)

theorem original_type : (type_of% CarmichaelTotient.charmichaelTotient) ↔
    ∀ ⦃n : ℕ⦄, 0 < n → ∃ m : ℕ, m ≠ n ∧ m.totient=n.totient := Iff.rfl

theorem has_partner {A H n : ℕ} (many : 1 < (partners A H n).card) : CarmichaelTotientFor n := by
  by_contra! none
  have sub : partners A H n ⊆ {n} := by
    intro m hm
    have same := (mem_filter.mp hm).2
    by_contra! out
    exact none ⟨m,by simpa using out,same⟩
  have bound := card_le_card sub
  simp only [card_singleton] at bound
  omega

theorem exceptional_bound (A H K D : ℕ) :
    (rareInputs A H K).card ≤
      ((interval A H).filter (fun n ↦ ¬D ∣ n.totient)).card + ((A+H)/D)*K := by
  classical
  let T := interval A H
  let E := rareInputs A H K
  let F (x : ℕ) := E.filter (fun n ↦ n.totient=D*x)
  have cover : E ⊆ (T.filter (fun n ↦ ¬D ∣ n.totient)) ∪ (Ioc 0 ((A+H)/D)).biUnion F := by
    intro n hn
    obtain ⟨mem,rare⟩ := mem_filter.mp hn
    by_cases hd : D ∣ n.totient
    · have lo := (mem_Ioc.mp mem).1
      have np : 0 < n := by omega
      have tp := Nat.totient_pos.mpr np
      have id := Nat.mul_div_cancel' hd
      have nonzero : 0 < n.totient/D := by
        apply Nat.pos_of_ne_zero
        intro z
        rw [z,Nat.mul_zero] at id
        exact (Nat.ne_of_gt tp) id.symm
      have high := (Nat.totient_le n).trans (mem_Ioc.mp mem).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨n.totient/D,mem_Ioc.mpr
        ⟨nonzero,Nat.div_le_div_right high⟩,mem_filter.mpr ⟨hn,id.symm⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,hd⟩)
  have each (x : ℕ) : (F x).card ≤ K := by
    by_cases ne : (F x).Nonempty
    · obtain ⟨n,hn⟩ := ne
      obtain ⟨e,v⟩ := mem_filter.mp hn
      have sub : F x ⊆ partners A H n := by
        intro m hm
        obtain ⟨inE,vm⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨(mem_filter.mp inE).1,vm.trans v.symm⟩
      exact (card_le_card sub).trans (mem_filter.mp e).2.le
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have bound := (card_le_card cover).trans (card_union_le ..)
  have fibers := (card_biUnion_le (s:=Ioc 0 ((A+H)/D)) (t:=F)).trans
    (sum_le_sum (fun x _ ↦ each x))
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at fibers
  exact bound.trans (Nat.add_le_add_left fibers _)

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.original_type
#print axioms CarmichaelTotient.LocalMultiplicities.has_partner
#print axioms CarmichaelTotient.LocalMultiplicities.exceptional_bound
