import Erdos722ConjugacyClassGrowth

/-! # The normalizer and unmarked class count for full Steiner point groups -/
namespace Erdos722.SteinerConjugacy
open Equiv Filter Finset QuadCompletion QuadSwitch FourPoint LatinFillings MaximalMotions
  EditSpectrum IndexTwoMotions PathTransport ThreeColourRows SlopeCensus MotionNormalizer ConjugacyCensus
open scoped Topology
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def number (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :=
  Nat.card (Quotient (groupConjugacy hd g u))

/-- At every admissible dimension of the path family, count actual unmarked
point-permutation conjugacy classes among its attainable full groups. -/
theorem class_number (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    number hd g u=∑ r : Residues,if residueWeight r≤d then ((d-residueWeight r)/6+5).choose 5 else 0 :=
  (Nat.card_congr (conjugacyClasses hd g u)).trans (class_count d)

/-- The parent design satisfies the canonical rank-three block predicate.
Its full automorphism group admits precisely this many normalizing point permutations. -/
theorem maximal_design_normalizer (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    (design d hd (cosets g u)).IsBlockDesign 3 4 ∧
    Nat.card (Subgroup.normalizer (automorphisms (design d hd (cosets g u)) : Set (Perm (Fin (4*2^d)))))=
      4^(2^d)*6*(2^d*∏ i : Fin d,(2^d-2^i.val)) :=
  ⟨(design_rank d hd _).1,labelled_normalizer_card hd g u⟩

theorem realized_classes (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (p : Slice d) :
    ∃ H : Attainable hd g u,groupCode hd g u H=p ∧
      ∃ b : AllFillings d,(design d hd b).IsBlockDesign 3 4 ∧ automorphisms (design d hd b)=H.1 := by
  obtain ⟨z,eq⟩ := code_surjective d p
  let H := labelledGroups hd g u z
  exact ⟨H,by simpa only [groupCode,H,Equiv.symm_apply_apply] using eq,H.2.2.2⟩

theorem unmarked_class_limit (g : ∀ d,Gauge d) (u : ∀ d,BlockOffsets (cubeRule d)) :
    Tendsto (fun d : ℕ => (if hd : 3≤d then (number hd (g d) (u d):ℝ) else 0)/(d:ℝ)^5)
      atTop (𝓝 (1/1440 : ℝ)) := by
  apply class_limit.congr'
  filter_upwards [eventually_ge_atTop 3] with d hd
  rw [dif_pos hd,number,Nat.card_congr (conjugacyClasses hd (g d) (u d))]

theorem uniform_error_bound (hd : 21≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    (d-21)^5≤1440*number (by omega) g u ∧ 1440*number (by omega) g u≤(d+30)^5 := by
  rw [number,Nat.card_congr (conjugacyClasses (by omega : 3≤d) g u)]
  exact class_bounds hd

#print axioms class_number
#print axioms maximal_design_normalizer
#print axioms realized_classes
#print axioms unmarked_class_limit
#print axioms uniform_error_bound
end
end Erdos722.SteinerConjugacy
