import Green53BalancedColumnTypes

/-! # Words with prescribed counts in each column type -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

noncomputable def layerWords (c : Fin m → J → F) (k : (Fin m → F) → ℕ) :=
  Fintype.piFinset fun t => (block c t).powersetCard (k t)

noncomputable def word (c : Fin m → J → F) (f : (Fin m → F) → Finset J) (j : J) : F :=
  if j∈f (column c j) then 1 else 0

theorem layer_sub {c : Fin m → J → F} {k} {f} (h : f ∈ layerWords c k) (t) :
    f t ⊆ block c t ∧ (f t).card=k t :=
  mem_powersetCard.mp (Fintype.mem_piFinset.mp h t)

theorem word_injective (c : Fin m → J → F) (k : (Fin m → F) → ℕ) :
    Set.InjOn (word c) (layerWords c k) := by
  classical
  intro f hf g hg eq
  funext t
  ext j
  by_cases b : column c j=t
  · have e := congrFun eq j
    change (if j ∈ f (column c j) then (1:F) else 0) = _ at e
    by_cases u : j∈f t <;> by_cases v : j∈g t <;> simp_all [word]
  · have out : j∉block c t := by simp [block,b]
    exact iff_of_false (fun h => out ((layer_sub hf t).1 h)) (fun h => out ((layer_sub hg t).1 h))

theorem spin_on_block (c : Fin m → J → F) (f : (Fin m → F) → Finset J)
    (t : Fin m → F) {j : J} (hj : j ∈ block c t) :
    spin (word c f j) = 1 - (if j∈f t then 2 else 0) := by
  classical
  have h := (mem_filter.mp hj).2
  change column c j = t at h
  by_cases e : j∈f t <;> norm_num [word,h,e,spin]

theorem block_score {c : Fin m → J → F} {k} {f} (h : f ∈ layerWords c k)
    (t : Fin m → F) (i : Fin m) :
    ∑ j ∈ block c t, spin (c i j)*spin (word c f j) =
      spin (t i)*((block c t).card-2*(k t:ℝ)) := by
  classical
  have pair (j : J) (hj : j∈block c t) :
      spin (c i j)*spin (word c f j) = spin (t i)*(1-(if j∈f t then 2 else 0)) := by
    have eq : column c j=t := (mem_filter.mp hj).2
    exact congrArg₂ (·*·) (congrArg spin (congrFun eq i)) (spin_on_block c f t hj)
  have fil : (block c t).filter (fun j => j∈f t) = f t := by
    ext j
    exact mem_filter.trans ⟨And.right,fun h' => ⟨(layer_sub h t).1 h',h'⟩⟩
  rw [sum_congr rfl pair, ←mul_sum, sum_sub_distrib, ←sum_filter, fil]
  simp [(layer_sub h t).2, mul_comm]
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.layerWords
#print axioms Green53AlignedBallPatterns.word
#print axioms Green53AlignedBallPatterns.layer_sub
#print axioms Green53AlignedBallPatterns.word_injective
#print axioms Green53AlignedBallPatterns.spin_on_block
#print axioms Green53AlignedBallPatterns.block_score
