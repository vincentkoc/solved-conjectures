import Green53TailPackingBounds
import Green53TailConditionedShears

/-! # Concentration of random head arrays at fixed tail labels -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53SyndromeRelationSampling
open scoped Classical

def relation_test {n s l : ℕ} (m : ℕ) (Y : Fin n→Cube l) (X : Fin n→Cube s) : Prop :=
  ∀ U : Finset (Fin n),U.card≤ m → ∑ i∈U,Y i=0 → hammingNorm (∑ i∈U,X i)≤ m

noncomputable def ball_fraction (s m : ℕ) := mass (fun x : Cube s => hammingNorm x≤ m)

theorem conditional_array_bound {n s l t a : ℕ} (pos : 0<t) (rate : l≤a*t) (Y : Fin n→Cube l) :
    mass (relation_test (s:=s) (2*t) Y)≤(ball_fraction s (2*t))^(n-(2^a+1)*t) := by
  classical
  obtain ⟨J,sep,cover⟩ := maximal_tail_set Y (2*t)
  have len := core_budget pos rate (tail_packing Y sep)
  have choose_set (j : Fin n) : ∃ U⊆J,j∉J → U.card+1≤2*t ∧ Y j+∑ i∈U,Y i=0 := by
    by_cases hj : j∈J
    · exact ⟨∅,empty_subset _,fun h => (h hj).elim⟩
    · obtain ⟨U,sub,small,zero⟩ := cover j hj
      exact ⟨U,sub,fun _ => ⟨small,zero⟩⟩
  choose U sub valid using choose_set
  have implies (X : Fin n→Cube s) (ok : relation_test (2*t) Y X) (j : Fin n) (hj : j∉J) :
      hammingNorm (X j+∑ i∈U j,X i)≤2*t := by
    have no : j∉U j := fun h => hj (sub j h)
    obtain ⟨small,zero⟩ := valid j hj
    have h := ok (insert j (U j)) (by simpa only [card_insert_of_notMem no] using small)
      (by simpa only [sum_insert no] using zero)
    simpa only [sum_insert no] using h
  apply (mass_mono implies).trans
  rw [constrained_heads J U sub]
  exact pow_le_pow_of_le_one (mass_nonneg _) (mass_le_one _) (by omega)

theorem split_array_bound {n s l t a : ℕ} (pos : 0<t) (rate : l≤a*t) :
    mass (fun z : Fin n→Cube s×Cube l => relation_test (2*t) (fun j => (z j).2) (fun j => (z j).1)) ≤
      (ball_fraction s (2*t))^(n-(2^a+1)*t) := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Cube s) (fun _ => Cube l)).trans (Equiv.prodComm ..)
  exact (mass_equiv e (fun z => relation_test (2*t) z.1 z.2)).le.trans
    (conditional_bound _ (fun Y => conditional_array_bound pos rate Y))

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.relation_test
#print axioms Green53SyndromeRelationSampling.ball_fraction
#print axioms Green53SyndromeRelationSampling.conditional_array_bound
#print axioms Green53SyndromeRelationSampling.split_array_bound
