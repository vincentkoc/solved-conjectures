import Green51PrioritySelectionCount
import Green50Downsets

/-! # Reading independent priority rows and data bits on the binary cube -/

open scoped Pointwise

open Finset Green50Downsets Green51PriorityAddress
open scoped Classical
namespace Green51PriorityCube

abbrev Positions (m s t : ℕ) := (Index m ⊕ (Index m × Fin s)) ⊕ Fin t
abbrev Data (m t : ℕ) := (Index m → ZMod 2) × Cube t

def layout {n m s t : ℕ} (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m) :
    Cube n ≃ Keys m × Data m t where
  toFun x := (fun i => code (fun j => x (e (.inl (.inr (i,j))))),
    fun i => x (e (.inl (.inl i))),fun j => x (e (.inr j)))
  invFun y := fun j => Sum.elim (Sum.elim y.2.1 (fun ij => code.symm (y.1 ij.1) ij.2)) y.2.2 (e.symm j)
  left_inv x := by
    funext j
    obtain ⟨u,rfl⟩ := e.surjective j
    rcases u with (i|⟨i,v⟩)|w <;> simp
  right_inv y := by
    rcases y with ⟨row,data,pad⟩
    apply Prod.ext
    · funext i
      simp
    · apply Prod.ext <;> funext i <;> simp

noncomputable def winner {n m s t : ℕ} (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m)
    (x : Cube n) := read ((layout e code x).1)

theorem winner_count {n m s t : ℕ} (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m)
    (i : Index m) : (m+1)*(univ.filter (fun x => winner e code x = i)).card ≤ 2*2^n := by
  let W := univ.filter (fun k : Keys m => read k = i)
  have counts : (univ.filter (fun x => winner e code x = i)).card = W.card * Fintype.card (Data m t) := by
    simpa only [card_product,card_univ] using
      (card_equiv (s:=univ.filter (fun x => winner e code x = i)) (t:=W ×ˢ univ)
        (layout e code) (by
          intro x
          constructor
          · intro hx
            exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,mem_univ _⟩
          · intro hx
            exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp hx).1).2⟩))
  have total : (m+1)^(m+1) * Fintype.card (Data m t) = 2^n := by
    simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,Keys,Index,Cube]
      using (Fintype.card_congr (layout e code)).symm
  rw [counts,←Nat.mul_assoc,←total]
  calc (m+1)*W.card*Fintype.card (Data m t) ≤ 2*(m+1)^(m+1)*Fintype.card (Data m t) :=
         Nat.mul_le_mul_right _ (row_count i)
       _ = _ := by ring

theorem winners_count {n m s t : ℕ} (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m)
    (U : Finset (Index m)) : (m+1)*(univ.filter (fun x => winner e code x ∈ U)).card ≤ U.card*(2*2^n) := by
  rw [← sum_card_fiberwise_eq_card_filter univ U (winner e code),Finset.mul_sum]
  exact (sum_le_sum (fun i _ => winner_count e code i)).trans_eq (by simp)

end Green51PriorityCube

#print axioms Green51PriorityCube.layout
#print axioms Green51PriorityCube.winner
#print axioms Green51PriorityCube.winner_count
#print axioms Green51PriorityCube.winners_count
