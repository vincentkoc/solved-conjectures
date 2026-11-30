import Green39ModalSliceMass
import Green39IndependentHitting
import Green39IndependentSliceProbability

/-! # Transfer from independent sampling to the uniform integral-mean slice -/

open Real Finset Green39ModalSliceMass Green39WeightedSubsetAverage Green39IndependentHitting
open Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical

namespace Green39BernoulliSliceComparison

theorem compare {G : Type*} [Fintype G] (P : Finset G → Prop) {k : ℕ} {p q : ℝ}
    (pp : 0<p) (qp : 0<q) (norm : p+q=1) (mean : (Fintype.card G:ℝ)*p=k) (fit : k≤Fintype.card G) :
    chance P k ≤ ((Fintype.card G:ℝ)+1)*avg p q univ (fun A : Finset G => mark (P A)) := by
  let N := Fintype.card G
  let C := good P k
  let w := p^k*q^(N-k)
  have bin : (0:ℝ)<N.choose k := by exact_mod_cast Nat.choose_pos fit
  have pos : 0≤chance P k := by unfold chance;positivity
  have term : (C.card:ℝ)*w ≤ avg p q univ (fun A : Finset G => mark (P A)) := by
    have sub : C ⊆ (univ : Finset G).powerset := fun _ _ => mem_powerset.mpr (subset_univ _)
    unfold avg
    calc
      _ = ∑ _A∈C, w := by simp
      _ = ∑ A∈C, p^A.card*q^((univ : Finset G).card-A.card)*mark (P A) := by
        apply sum_congr rfl
        intro A ha
        obtain ⟨ac,yes⟩ := mem_good.mp ha
        simp [w,N,ac,mark,yes]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun A _ _ => mul_nonneg (by positivity) (nonneg_mark _))
  have id : chance P k * mass N p q k=(C.card:ℝ)*w := by
    change ((C.card:ℝ)/(N.choose k:ℝ))*((N.choose k:ℝ)*w)=(C.card:ℝ)*w
    field_simp
  calc
    chance P k = chance P k*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (peak pp qp norm mean fit) pos
    _ = ((N:ℝ)+1)*((C.card:ℝ)*w) := by rw [←id];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left term (by positivity)

#print axioms compare

end Green39BernoulliSliceComparison
