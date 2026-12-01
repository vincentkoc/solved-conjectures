import Green51HorizontalDependenceWitnesses

/-! # A vertical difference bounds all repeated surviving abscissas -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51BalancedOmissions Green51RandomCubicWindow
open scoped Classical BigOperators

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem collision_difference {n : ℕ} (D : Finset (K×K)) (w : F) (u : Fin n → K×K)
    (bad : verticalCollision (omitted D w u)) :
    ∃ a∈(univ.erase 0 : Finset K),(0,a)∈omitted univ 0 u := by
  classical
  obtain ⟨⟨s,y⟩,hp,⟨s',t⟩,hq,eq,ne⟩ := bad
  change s=s' at eq
  subst s'
  have nz : y-t≠0 := sub_ne_zero.mpr (fun h => ne (Prod.ext rfl h))
  refine ⟨y-t,mem_erase.mpr ⟨nz,mem_univ _⟩,(omitted_mem _ _ _ _).mpr ⟨mem_univ _,?_⟩⟩
  intro i
  have P := ((omitted_mem _ _ _ _).mp hp).2 i
  have Q := ((omitted_mem _ _ _ _).mp hq).2 i
  change Algebra.trace F K ((u i).1*0+(u i).2*(y-t))=0
  rw [mul_zero,zero_add,mul_sub,map_sub]
  simp only [map_add] at P Q
  exact sub_eq_zero.mpr (add_left_cancel (P.trans Q.symm))

theorem difference_probability {n : ℕ} {a : K} (nz : a≠0) :
    event_mean (fun u : Fin n → K×K => (0,a)∈omitted univ 0 u)=rate n := by
  let x := fun _ : Fin 1 => ((0:K),a)
  have ind : LinearIndependent F x := linearIndependent_unique_iff.mpr (fun h => nz (congrArg Prod.snd h))
  have rank : tupleRank x=1 := by simpa only [tupleRank,Fintype.card_fin] using finrank_span_eq_card ind
  have inc := tuple_inclusion (univ : Finset (K×K)) 0 n 1 x (fun _ => mem_univ _)
  have img : tupleSet x={((0:K),a)} := by simp [tupleSet,x]
  rw [passing_mass_full _ _ _ rank,pow_one,img,inclusion] at inc
  simpa only [singleton_subset_iff,rate] using inc

theorem vertical_probability (D : Finset (K×K)) (w : F) (n : ℕ) :
    event_mean (fun u : Fin n → K×K => verticalCollision (omitted D w u))≤(Fintype.card K:ℝ)*rate n := by
  let E := (univ.erase 0 : Finset K)
  let P := fun a (u : Fin n → K×K) => ((0:K),a)∈omitted univ 0 u
  have bd := marked_union E P
  calc
    _ ≤ event_mean (fun u => ∃ a∈E,P a u) := by
      apply finite_mean_mono
      intro u
      split_ifs with h h' h'
      · rfl
      · exact (h' (collision_difference D w u h)).elim
      · norm_num
      · rfl
    _ ≤ _ := bd
    _ = (E.card:ℝ)*rate n := by
      calc
        _ = ∑ _∈E,rate n := sum_congr rfl (fun a ha => difference_probability (mem_erase.mp ha).1)
        _ = _ := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by unfold rate;positivity)
      exact_mod_cast Finset.card_le_univ E

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.collision_difference
#print axioms Green51AdaptiveShearRepair.difference_probability
#print axioms Green51AdaptiveShearRepair.vertical_probability
