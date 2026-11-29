import Green51ReflectedLayerBudget

/-! # Even-distance constraints between two complete Hamming layers -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset
open scoped Classical

def Feasible (n d i j : ℕ) : Prop :=
  ∃ a b c : ℕ, i = a + c ∧ j = b + c ∧ d = a + b ∧ a + b + c ≤ n

def Avoids (n d : ℕ) (S : Finset ℕ) : Prop := ∀ i ∈ S, ∀ j ∈ S, ¬ Feasible n d i j

theorem shellBounds {n d i j : ℕ} (h : Feasible n d i j) :
    d ≤ i + j ∧ d + i + j ≤ 2 * n ∧ i ≤ j + d ∧ j ≤ i + d := by
  obtain ⟨a,b,c,l,r,w,lim⟩ := h
  omega

def ballSum (n s : ℕ) := totalWeight (n.choose ·) (range s)

def lowTail (s : ℕ) (S : Finset ℕ) := (range s).filter (· ∈ S)

def highTail (n s : ℕ) (S : Finset ℕ) := (range s).filter (fun i => n - i ∈ S)

theorem self_excluded {n s i : ℕ} {S : Finset ℕ} (avoid : Avoids n (2 * s) S)
    (hi : i ∈ S) (lo : s ≤ i) : n < i + s := by
  by_contra! room
  exact avoid i hi i hi ⟨s,s,i - s,by omega,by omega,by omega,by omega⟩

theorem facing {m s i : ℕ} (ms : s ≤ m) (low : i < s) (reach : m - s ≤ i) :
    Feasible (2 * m) (2 * s) i (2 * m - i) := by
  refine ⟨i - (m - s),2 * m - i - (m - s),m - s,?_,?_,?_,?_⟩ <;> omega

theorem touching {n s i j : ℕ} (eq : i + j + 2 * s = n) : Feasible n (2 * s) i (n - j) :=
  ⟨0,2 * s,i,by omega,by omega,by omega,by omega⟩

theorem upper_inputs {m s : ℕ} {S : Finset ℕ} (ms : s ≤ m) (avoid : Avoids (2 * m) (2 * s) S) :
    let L := lowTail s S
    let H := highTail (2 * m) s S
    (∀ i ∈ L ∩ H, i + s > 2 * (m - s) → 2 * i < 2 * (m - s)) ∧
    (∀ i ∈ L ∩ H, i + s > 2 * (m - s) → 2 * (m - s) - i ∉ L ∪ H) := by
  constructor
  · intro i hi _
    obtain ⟨left,right⟩ := mem_inter.mp hi
    obtain ⟨il,ins⟩ := mem_filter.mp left
    have cap := mem_range.mp il
    have refl := (mem_filter.mp right).2
    by_contra! no
    exact avoid i ins (2 * m - i) refl (facing ms cap (by omega))
  · intro i hi top mem
    obtain ⟨left,right⟩ := mem_inter.mp hi
    obtain ⟨il,ins⟩ := mem_filter.mp left
    have cap := mem_range.mp il
    have refl := (mem_filter.mp right).2
    have small : i < m - s := by
      by_contra! ng
      exact avoid i ins (2 * m - i) refl (facing ms cap ng)
    let j := 2 * (m - s) - i
    have eq : i + j + 2 * s = 2 * m := by dsimp [j]; omega
    rcases mem_union.mp mem with a|b
    · exact avoid j (mem_filter.mp a).2 _ refl (touching (by omega : j + i + 2 * s = 2 * m))
    · exact avoid i ins _ (mem_filter.mp b).2 (touching eq)

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.Feasible
#print axioms Green51SymmetricLayers.Avoids
#print axioms Green51SymmetricLayers.shellBounds
#print axioms Green51SymmetricLayers.ballSum
#print axioms Green51SymmetricLayers.lowTail
#print axioms Green51SymmetricLayers.highTail
#print axioms Green51SymmetricLayers.self_excluded
#print axioms Green51SymmetricLayers.facing
#print axioms Green51SymmetricLayers.touching
#print axioms Green51SymmetricLayers.upper_inputs
