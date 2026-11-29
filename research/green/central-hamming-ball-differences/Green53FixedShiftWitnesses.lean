import Green53JointShiftSurvivors
import Green53PinnedRowFamilies

/-! # Combining the ordinary rows with a separately balanced row -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

local notation "F" => ZMod 2

def witnesses {K n : ℕ} (bases : Fin K → Frame n) (c : Fin K → Cube n) (y : Cube n) (R : ℕ) :=
  univ.filter fun x : Cube n => ∀ i, R < hammingDist (bases i x) (c i) ∧ R < hammingDist (bases i (x+y)) (c i)

theorem physical_pair_count {K n D r R t : ℕ} (orig b : Fin K → Frame n) (c : Fin K → Cube n)
    (y : Cube n) (C P : Finset (Fin K × Fin n)) (u : Fin K × Fin n → F) (G : Finset (Fin K))
    (agree : ∀ i∈G, b i=orig i) (free : relative_independence (readings b) C D)
    (size : (P \ C).card+t ≤ D) (len : ∀ i∈G,(free_row P i).card ≤ n-r)
    (pinned : ∀ i∈G, ∀ j, (i,j)∈P → u (i,j) ≠ c i j ∧ orig i y j=0)
    (handled : ∀ x∈cylinder (readings b) P u, ∀ i∉G, R<hammingDist (orig i x) (c i) ∧ R<hammingDist (orig i (x+y)) (c i))
    (budget : 4*K*(n-r).choose t < (n-R).choose t*2^t) :
    (cylinder (readings b) P u).card ≤ 2*(witnesses orig c y R).card := by
  classical
  let S := G ×ˢ (univ : Finset Bool)
  let pat (v : Fin K × Bool) (p : Fin K × Fin n) := c p.1 p.2 + (if v.2 then orig p.1 y p.2 else 0)
  have opp (v : Fin K × Bool) (hv : v∈S) (j) (hj : (v.1,j)∈P) : u (v.1,j) ≠ pat v (v.1,j) := by
    obtain ⟨ne,zero⟩ := pinned _ (mem_product.mp hv).1 j hj
    simpa [pat,zero] using ne
  have small : 2*S.card*(n-r).choose t < (n-R).choose t*2^t := by
    have sz : S.card=G.card*2 := by simp [S]
    have ng : G.card ≤ K := by simpa using G.card_le_univ
    exact (Nat.mul_le_mul_right _ (by rw [sz]; omega : 2*S.card ≤ 4*K)).trans_lt budget
  have cnt := joint_survivors b C P u S Prod.fst pat D (n-r) R t free size
    (fun v hv => len _ (mem_product.mp hv).1) opp small
  apply cnt.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx
  obtain ⟨inF,rows⟩ := hx
  simp only [witnesses,mem_filter,mem_univ,true_and]
  intro i
  by_cases hi : i∈G
  · have v₀ := rows (i,false) (mem_product.mpr ⟨hi,mem_univ _⟩)
    have v₁ := rows (i,true) (mem_product.mpr ⟨hi,mem_univ _⟩)
    have z := agree i hi
    constructor
    · simpa [pat,z] using v₀
    · rw [map_add,shift_distance]
      simpa [pat,z,Pi.add_def] using v₁
  · exact handled x inF i hi

end Green53PairedComplements

#print axioms Green53PairedComplements.witnesses
#print axioms Green53PairedComplements.physical_pair_count
