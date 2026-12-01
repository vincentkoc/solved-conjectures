import Erdos424AdmissibleLifts

/-! A finite family of tail maps gives one scale and one finite counting loss. -/

namespace Erdos424TailInjectionCounts

open Erdos424 Erdos424AdmissibleLifts

noncomputable def below (s : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter (· ∈ s)

theorem mem_prefix {s : Set ℕ} {x X : ℕ} : x ∈ below s X ↔ x<X ∧ x∈s := by
  classical
  simp [below]

theorem monotone (s : Set ℕ) {X Y : ℕ} (h : X ≤ Y) :
    (below s X).card ≤ (below s Y).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨lt,mem⟩ := mem_prefix.mp hx
  exact mem_prefix.mpr ⟨lt.trans_le h,mem⟩

theorem transfer (s t : Set ℕ) (m : ℕ) (hm : 0 < m)
    (paths : ∀ r : Fin m, ∃ a d N : ℕ, 0 < a ∧ ∀ x ≥ N, x ∈ s → x%m = r.val →
      d < a*x ∧ a*x-d ∈ t) :
    ∃ K B : ℕ, 0 < K ∧ ∀ X, (below s X).card ≤ B + m*(below t (K*X)).card := by
  classical
  choose a d N ha path using paths
  let K := 1+∑ r, a r
  let B := ∑ r, N r
  have ak (r : Fin m) : a r ≤ K := by
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    dsimp [K]; omega
  have nb (r : Fin m) : N r ≤ B :=
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  let cls (x : ℕ) : Fin m := ⟨x%m,Nat.mod_lt _ hm⟩
  let tag (x : ℕ) : Fin m × ℕ := (cls x, a (cls x)*x-d (cls x))
  refine ⟨K,B,by dsimp [K]; omega,?_⟩
  intro X
  let A := below s X
  let L := A.filter (fun x => x < B)
  let U := A.filter (fun x => ¬x < B)
  have split : L.card+U.card=A.card := Finset.card_filter_add_card_filter_not ..
  have small : L.card ≤ B := by
    calc
      _ ≤ (Finset.range B).card := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      _ = _ := Finset.card_range B
  have input {x} (hx : x ∈ U) : B ≤ x ∧ x < X ∧ x ∈ s := by
    obtain ⟨h,tail⟩ := Finset.mem_filter.mp hx
    exact ⟨Nat.le_of_not_gt tail,mem_prefix.mp h⟩
  have mapval {x} (hx : x ∈ U) :
      d (cls x) < a (cls x)*x ∧ a (cls x)*x-d (cls x) ∈ t := by
    obtain ⟨hb,_,mem⟩ := input hx
    exact path (cls x) x ((nb _).trans hb) mem rfl
  have large : U.card ≤ m*(below t (K*X)).card := by
    let target := (Finset.univ : Finset (Fin m)) ×ˢ below t (K*X)
    have bound : U.card ≤ target.card := by
      apply Finset.card_le_card_of_injOn tag
      · intro x hx
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_univ _,mem_prefix.mpr ⟨?_,(mapval hx).2⟩⟩
        have b1 := Nat.mul_le_mul_right x (ak (cls x))
        have b2 := Nat.mul_lt_mul_of_pos_left (input hx).2.1 (show 0 < K by dsimp [K]; omega)
        dsimp [tag]; omega
      · intro x hx y hy eq
        have e : cls x = cls y := congrArg Prod.fst eq
        have v : a (cls x)*x-d (cls x) = a (cls y)*y-d (cls y) := congrArg Prod.snd eq
        have xx := (mapval hx).1
        have yy := (mapval hy).1
        rw [← e] at v yy
        exact Nat.eq_of_mul_eq_mul_left (ha (cls x)) (by omega)
    simpa [target] using bound
  change A.card ≤ _
  omega

theorem class_count {M y : ℕ} (hM : 0 < M) (hy : admissible M y) :
    ∃ K B : ℕ, 0 < K ∧ ∀ X, (below generatedSet X).card ≤
      B+(6*M)*(below (fibre M y) (K*X)).card :=
  transfer _ _ (6*M) (by omega) (path_for_residue M y hM hy)

end Erdos424TailInjectionCounts

#print axioms Erdos424TailInjectionCounts.below
#print axioms Erdos424TailInjectionCounts.mem_prefix
#print axioms Erdos424TailInjectionCounts.monotone
#print axioms Erdos424TailInjectionCounts.transfer
#print axioms Erdos424TailInjectionCounts.class_count
