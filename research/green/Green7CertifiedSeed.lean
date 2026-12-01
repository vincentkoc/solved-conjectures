import Green7UlamValueRule
import Green7SeedExcursions

/-! Certification of the finite Ulam prefix and its collision constraint far from the origin. -/

namespace Green7CertifiedSeed

open Green7UlamValueRule Green7SeedExcursions Erdos342

def values : Finset ℕ := [1,2,3,4,6,8,11,13,16,18,26,28,36,38,47,48,53,57,62,69,72,77,82,87,97,99,102,106,114].toFinset

theorem values_rule (n : Fin 115) (hn : 2<n.val) :
    n.val ∈ values ↔ ∃! x : ℕ, Summand (values:Set ℕ) n.val x := by
  have bounded : (∃! x : ℕ, Summand (values:Set ℕ) n.val x) ↔
      ∃! x : Fin 115, 0<x.val ∧ x.val<n.val-x.val ∧ x.val∈values ∧ n.val-x.val∈values := by
    constructor
    · rintro ⟨x,hx,hu⟩
      have hlt := hx.2.1
      refine ⟨⟨x,by omega⟩,hx,?_⟩
      intro y hy
      exact Fin.ext (hu _ hy)
    · rintro ⟨x,hx,hu⟩
      refine ⟨x.val,hx,?_⟩
      intro y hy
      have hlt := hy.2.1
      exact congrArg Fin.val (hu ⟨y,by omega⟩ hy)
  rw [bounded]
  have table : ∀ m : Fin 115, 2 < m.val → (m.val ∈ values ↔
      ∃! x : Fin 115, 0<x.val ∧ x.val < m.val-x.val ∧ x.val∈values ∧ m.val-x.val∈values) := by
    unfold ExistsUnique
    set_option maxRecDepth 4000 in decide +kernel
  exact table n hn

theorem actual_values {a : ℕ → ℕ} (ha : IsUlamSequence a) (n : ℕ) (hn : n<115) :
    n ∈ values ↔ n ∈ Set.range a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n≤2
    · interval_cases n
      · have hne : 0 ∉ Set.range a := by rintro ⟨i,hi⟩; have := positive ha i; omega
        simp only [hne,iff_false]
        decide
      · exact iff_of_true (by decide) ⟨0,ha.1⟩
      · exact iff_of_true (by decide) ⟨1,ha.2.1⟩
    rw [values_rule ⟨n,hn⟩ (show 2 < n by omega), membership_rule ha (by omega)]
    apply existsUnique_congr
    intro x
    unfold Summand
    by_cases hpos : 0<x <;> by_cases hlt : x<n-x <;> simp only [hpos,hlt,true_and,false_and]
    have ex := ih x (by omega) (by omega)
    have ey := ih (n-x) (by omega) (by omega)
    exact and_congr ex ey

theorem seed_legal {a : ℕ → ℕ} (ha : IsUlamSequence a) (offset : ℕ) (hoff : 114 < offset)
    (w : ℕ → Bool) (hw : ∀ i, w i = true ↔ offset+i ∈ Set.range a) :
    Legal (fun k ↦ decide (k∈values)) w := by
  intro n ht i j hi hj hwi hwj hsi hsj
  have si : n-i∈values := of_decide_eq_true hsi
  have sj : n-j∈values := of_decide_eq_true hsj
  have small : ∀ v ∈ values, v < 115 := by decide +kernel
  have hvi := small _ si
  have hvj := small _ sj
  have hiu := (actual_values ha _ hvi).mp si
  have hju := (actual_values ha _ hvj).mp sj
  have hnU := (hw n).mp ht
  obtain ⟨k,hk,uniq⟩ := (membership_rule ha (m:=offset+n) (by omega)).mp hnU
  have rep (s : ℕ) (hs : s<n) (hv : n-s<115) (hu : n-s∈Set.range a) (hw' : w s=true) :
      Summand (Set.range a) (offset+n) (n-s) := by
    have e : offset+n-(n-s)=offset+s := by omega
    exact ⟨by omega,by omega,hu,by rw [e]; exact (hw s).mp hw'⟩
  have ei := uniq _ (rep i hi hvi hiu hwi)
  have ej := uniq _ (rep j hj hvj hju hwj)
  omega

end Green7CertifiedSeed
