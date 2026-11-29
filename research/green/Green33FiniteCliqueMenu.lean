import Mathlib

/-! A finite edge-color Ramsey bound with separately specified clique budgets. -/
open Finset
namespace Green33IntervalMenus
variable {V : Type*} [DecidableEq V] {r : ℕ}

def cliqueMenu (G : Fin r → SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x∈S, ∀ y∈S, x≠y → ∃ i, (G i).Adj x y

def cliqueCaps (G : Fin r → SimpleGraph V) (S : Finset V) (cap : Fin r → ℕ) : Prop :=
  ∀ i, ∀ U⊆S, (G i).IsClique (U:Set V) → U.card≤cap i

omit [DecidableEq V] in
private theorem lower_one (G : Fin r → SimpleGraph V) {S : Finset V} {cap : Fin r → ℕ}
    (bounded : cliqueCaps G S cap) {p : V} (hp : p∈S) (i : Fin r) : 1≤cap i := by
  simpa using bounded i {p} (singleton_subset_iff.mpr hp) (by simp)

private theorem lower_budget (cap : Fin r → ℕ) (i : Fin r) (positive : 1≤cap i) :
    (∑ j, (if j=i then cap i-1 else cap j))+1 = ∑ j, cap j := by
  have add (j : Fin r) : cap j=(if j=i then cap i-1 else cap j)+(if j=i then 1 else 0) := by
    by_cases eq : j=i
    · subst j
      simp only [if_true]
      omega
    · simp [eq]
  calc
    _ = (∑ j, (if j=i then cap i-1 else cap j))+(∑ j : Fin r, if j=i then 1 else 0) := by simp
    _ = ∑ j, ((if j=i then cap i-1 else cap j)+(if j=i then 1 else 0)) := (sum_add_distrib ..).symm
    _ = ∑ j, cap j := sum_congr rfl (fun j _ => (add j).symm)

/-- A clique in the union of the colors has at most (r+1)^t vertices
when the individual clique bounds have sum at most t. -/
theorem finite_menu_ramsey (G : Fin r → SimpleGraph V) (t : ℕ) (S : Finset V) (cap : Fin r → ℕ)
    (size : (∑ i,cap i)≤t) (edges : cliqueMenu G S) (bound : cliqueCaps G S cap) :
    S.card≤(r+1)^t := by
  classical
  induction t generalizing S cap with
  | zero =>
    simp only [pow_zero]
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨i,_⟩ := edges x hx y hy ne
    have one := lower_one G bound hx i
    have total := single_le_sum (s:=univ) (f:=cap) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  | succ t ih =>
    rcases S.eq_empty_or_nonempty with rfl|non
    · simp
    obtain ⟨p,hp⟩ := non
    let U (i : Fin r) := (S.erase p).filter (fun x => (G i).Adj p x)
    have sub (i : Fin r) : U i⊆S := (filter_subset ..).trans (erase_subset ..)
    have smaller (i : Fin r) : (U i).card≤(r+1)^t := by
      let cap' (j : Fin r) := if j=i then cap i-1 else cap j
      have budget := lower_budget cap i (lower_one G bound hp i)
      apply ih (U i) cap' (by change (∑ j,if j=i then cap i-1 else cap j)≤t; omega)
      · intro x hx y hy ne
        exact edges x (sub i hx) y (sub i hy) ne
      · intro j W ws cls
        by_cases eq : j=i
        · subst j
          have ps : p∉W := by
            intro mem
            exact notMem_erase _ _ (mem_filter.mp (ws mem)).1
          have pc : (G i).IsClique (↑(insert p W) : Set V) := by
            rw [coe_insert]
            exact cls.insert (fun x hx _ => (mem_filter.mp (ws hx)).2)
          have b := bound i (insert p W) (insert_subset hp (ws.trans (sub i))) pc
          rw [card_insert_of_notMem ps] at b
          simp only [cap',if_true]
          omega
        · simpa [cap',eq] using bound j W (ws.trans (sub i)) cls
    have cover : S.erase p ⊆ univ.biUnion U := by
      intro x hx
      obtain ⟨ne,inside⟩ := mem_erase.mp hx
      obtain ⟨i,e⟩ := edges p hp x inside ne.symm
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,e⟩⟩
    have m := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum (fun i _ => smaller i)))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hp] at m
    have power : 0<(r+1)^t := by positivity
    rw [pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ r]
    omega

#print axioms finite_menu_ramsey
end Green33IntervalMenus
