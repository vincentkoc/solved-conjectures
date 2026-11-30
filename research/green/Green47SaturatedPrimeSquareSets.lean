import Green47SparseSquareCompletion

/-! A sparse completion of prescribed exceptional labels saturates every
available nonzero square residue at every sufficiently large prime. -/

namespace Green47SaturatedPrimeSquareSets

open Finset Filter Green47SparseSquareCompletion Green47SquareCoreExtension

structure Complete (E : Finset ℕ) (L C : ℕ) (g : ℕ → ℕ) (A : Set ℕ) : Prop where
  includes : (E:Set ℕ) ⊆ A
  shape : ∀ a∈A, allowed E L a
  cap : ∀ p : ℕ, ∀ pp : p.Prime, C < p → (@allCells A p ⟨pp.ne_zero⟩).card ≤ (p+1)/2
  saturated : ∀ p : ℕ, ∀ pp : p.Prime, C < p → ∀ a : ℕ, a.Coprime p →
    (a:ZMod p)^2 ∈ @allCells A p ⟨pp.ne_zero⟩ ∨ (p+1)/2 ≤ (@allCells A p ⟨pp.ne_zero⟩).card
  slow : ∀ n : ℕ, (A ∩ Set.Iic (g n)).ncard ≤ (insert 1 E).card+n

theorem exists_complete (E : Finset ℕ) (L : ℕ) (hL : 0 < L) (g : ℕ → ℕ) (grow : Monotone g) :
    ∃ C : ℕ, ∃ A : Set ℕ, L ≤ C ∧ Complete E L C g A := by
  classical
  let seed := insert 1 E
  let C := max L (2*seed.card)
  let State := {X : Finset ℕ // 1∈X ∧ admissible C X ∧ ∀ x∈X, allowed E L x}
  have seedCap : admissible C seed := by
    intro p _ hp
    have size : (cells seed p).card ≤ seed.card := card_image_le
    have c := le_max_right L (2*seed.card)
    change max L (2*seed.card) < p at hp
    omega
  let start : State := ⟨seed,mem_insert_self _ _,seedCap,fun x hx =>
    (mem_insert.mp hx).elim (fun eq => Or.inr (Or.inl eq)) Or.inl⟩
  have extendOne (n : ℕ) (X : State) : ∃ Y : State, X.val ⊆ Y.val ∧
      ((n.unpair).1.Prime → C < (n.unpair).1 → (n.unpair).2.Coprime (n.unpair).1 →
        settled Y.val (n.unpair).1 (n.unpair).2) ∧ Y.val.card ≤ X.val.card+1 ∧
      ∀ y∈Y.val, y∉X.val → g n < y := by
    obtain ⟨Y,inc,v,shape,ready,sz,late⟩ := extend E hL (le_max_left ..) X.val X.property.1
      X.property.2.1 X.property.2.2 (n.unpair).1 (n.unpair).2 (g n)
    exact ⟨⟨Y,inc X.property.1,v,shape⟩,inc,ready,sz,late⟩
  choose next ok using extendOne
  let run : ℕ → State := Nat.rec start next
  let X (n : ℕ) := (run n).val
  have inc (n : ℕ) : X n ⊆ X (n+1) := (ok n (run n)).1
  have mono : Monotone X := monotone_nat_of_le_succ inc
  have slow (n : ℕ) : (X n).card ≤ seed.card+n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have sz : (X (n+1)).card ≤ (X n).card+1 := (ok n (run n)).2.2.1
      omega
  refine ⟨C,limitSet X,le_max_left ..,?_,?_,?_,?_,?_⟩
  · exact fun x hx => ⟨0,mem_insert_of_mem hx⟩
  · rintro x ⟨n,hn⟩; exact (run n).property.2.2 x hn
  · intro p pp large
    let : NeZero p := ⟨pp.ne_zero⟩
    obtain ⟨n,eq⟩ := stabilizes X mono p
    rw [eq]; exact (run n).property.2.1 p pp large
  · intro p pp large a ha
    let : NeZero p := ⟨pp.ne_zero⟩
    let n := Nat.pair p a
    have ready := (ok n (run n)).2.1
    simp only [n,Nat.unpair_pair] at ready
    have t : settled (X (n+1)) p a := ready pp large ha
    exact t.imp (fun v => stage_subset X p (n+1) v)
      (fun v => v.trans (card_le_card (stage_subset X p (n+1))))
  · intro n
    have sub := delay X mono g grow (fun n => (ok n (run n)).2.2.2) n
    exact (Set.ncard_le_ncard sub (X n).finite_toSet).trans (by simpa using slow n)

end Green47SaturatedPrimeSquareSets

#print axioms Green47SaturatedPrimeSquareSets.Complete
#print axioms Green47SaturatedPrimeSquareSets.exists_complete
