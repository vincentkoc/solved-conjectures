import Green51FixedSizeOmissionLower
import Green51SliceExponentialTails

/-! # Counting missing directions over a fixed-size binary slice -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51PopularLayers Green51PopularGraphDimensions
open Green51PartitionFailure Green51BalancedOmissions Green51UniformSliceSpectrum Green51UniformSliceConcentration
open scoped Classical Pointwise BigOperators

namespace Green51MaskApproximation

noncomputable def vacant {n : ℕ} (A : Finset (Cube n)) :=
  ((univ : Finset (Cube n)).erase 0).filter (fun x => x ∉ A+A)

theorem occupied {n : ℕ} (A : Finset (Cube n)) : popular A 1=A+A := by
  classical
  apply Subset.antisymm (popular_subset A (by decide))
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  apply mem_filter.mpr
  refine ⟨mem_univ _,card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,?_⟩⟩⟩
  simpa only [add_assoc,ZModModule.add_self,add_zero] using ha

theorem vacancy_split {n : ℕ} (A : Finset (Cube n)) :
    (vacant A).card+punctured_layer A 1=Fintype.card (Cube n)-1 := by
  classical
  let U := (univ : Finset (Cube n)).erase 0
  have hit : U.filter (fun x => x ∈ A+A)=(popular A 1).erase 0 := by
    ext x;simp [U,occupied,and_comm]
  have h := card_filter_add_card_filter_not (s := U) (p := fun x => x ∈ A+A)
  rw [hit] at h
  simpa only [vacant,punctured_layer,U,card_erase_of_mem (mem_univ (0 : Cube n)),card_univ,add_comm] using h

theorem vacancy_incidence (n s : ℕ) :
    ∑ A ∈ Green51UniformSliceSpectrum.slice n s,(vacant A).card =
      ∑ x ∈ (univ : Finset (Cube n)).erase 0,(avoiding univ {x} s).card := by
  classical
  have cut (x : Cube n) : avoiding univ {x} s=(Green51UniformSliceSpectrum.slice n s).filter (fun A => x ∉ A+A) := by
    ext A;simp [avoiding,Green51UniformSliceSpectrum.slice,Finset.disjoint_singleton_right]
  simp only [vacant,cut,card_filter]
  rw [sum_comm]

theorem singleton_rate {n s : ℕ} {K : ℝ} {x : Cube n} (nonzero : x≠0)
    (room : 4*s ≤ Fintype.card (Cube n)) (bound : (s : ℝ)^2 ≤ K*(Fintype.card (Cube n) : ℝ)) :
    exp (-K) ≤ omission_rate univ {x} s := by
  let N := Fintype.card (Cube n)
  have np : 0 < N := Fintype.card_pos
  have nk : 0 ≤ K := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans bound) (by exact_mod_cast np)
  have size : 2*s < N := by change 4*s ≤ N at room;omega
  have den : 0 < 2*((N : ℝ)-2*s) := by
    have cast : (2 : ℝ)*s<N := by exact_mod_cast size
    linarith
  have ns : (4 : ℝ)*s ≤ N := by exact_mod_cast room
  have comp : (s : ℝ)*(s-1)/(2*((N : ℝ)-2*s)) ≤ K := by
    apply (div_le_iff₀ den).mpr
    change (s : ℝ)^2 ≤ K*(N : ℝ) at bound
    nlinarith only [bound,mul_nonneg nk (sub_nonneg.mpr ns),Nat.cast_nonneg (α := ℝ) s]
  have h := fixed_size_lower (univ : Finset (Cube n)) {x} (by simpa only [mem_singleton] using nonzero.symm)
    (k := s) (by simpa only [card_singleton,one_add_one_eq_two,card_univ] using size)
  apply (exp_le_exp.mpr (neg_le_neg comp)).trans
  simpa only [card_singleton,Nat.cast_one,one_mul,one_add_one_eq_two,card_univ] using h

end Green51MaskApproximation

#print axioms Green51MaskApproximation.occupied
#print axioms Green51MaskApproximation.vacancy_split
#print axioms Green51MaskApproximation.vacancy_incidence
#print axioms Green51MaskApproximation.singleton_rate
