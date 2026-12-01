import CunninghamJonesUnitFibreRecovery
/-! A fixed splitting field and a fixed set of distinct interpolation nodes in each degree. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial Finset
open scoped Polynomial Classical
noncomputable section

abbrev fibreQ (j : ℕ) := (fibre j).map (Int.castRingHom ℚ)
abbrev Tower (j : ℕ) := (fibreQ j).SplittingField
abbrev Node (j : ℕ) := (fibreQ j).rootSet (Tower j)
def point {j : ℕ} (v : Node j) : Tower j := 2/(v:Tower j)

theorem node_eq {j : ℕ} (v : Node j) : aeval (v:Tower j) (fibreQ j)=0 :=
  (mem_rootSet.mp v.property).2
theorem node_eq_int {j : ℕ} (v : Node j) : aeval (v:Tower j) (fibre j)=0 := by
  have h:=node_eq v
  change aeval (v:Tower j) ((fibre j).map (algebraMap ℤ ℚ))=0 at h
  rwa [aeval_map_algebraMap] at h
theorem node_count {j : ℕ} (hj : 0<j) : Fintype.card (Node j)=j := by
  exact (card_rootSet_eq_natDegree (fibre_irreducible j hj).separable (SplittingField.splits _)).trans
    (((fibre_shape j).2.natDegree_map _).trans (fibre_shape j).1)
theorem point_injective (j : ℕ) : Function.Injective (@point j) := by
  intro u v eq
  apply Subtype.ext
  change 2/(u:Tower j)=2/(v:Tower j) at eq
  exact inv_injective (mul_left_cancel₀ (by norm_num : (2:Tower j)≠0)
    (by simpa only [div_eq_mul_inv] using eq))

def sample {j : ℕ} (hj : 0<j) (d : ℕ) (hd : d<j) : Finset (Node j) :=
  Classical.choose (exists_subset_card_eq (s:=univ (α:=Node j)) (n:=d+1)
    (by simpa [node_count hj] using hd : d+1≤(univ (α:=Node j)).card))
theorem sample_size {j : ℕ} (hj : 0<j) (d : ℕ) (hd : d<j) : (sample hj d hd).card=d+1 :=
  (Classical.choose_spec (exists_subset_card_eq (s:=univ (α:=Node j)) (n:=d+1)
    (by simpa [node_count hj] using hd : d+1≤(univ (α:=Node j)).card))).2

#print axioms node_count
end
end CunninghamChain.JonesUnitEquations
