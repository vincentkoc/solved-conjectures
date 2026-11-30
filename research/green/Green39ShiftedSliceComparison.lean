import Green39CardinalityMoments
import Green39MonotoneSlices

/-! # Comparing independent sampling above and below the target cardinality -/

open Finset Green39WeightedSubsetAverage Green39IndependentHitting Green39ModalSliceMass
open Green39CardinalityMoments Green39MonotoneSlices Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical

namespace Green39ShiftedSliceComparison

variable {G : Type*} [Fintype G]

theorem chance_bounds (P : Finset G → Prop) {j : ℕ} (fit : j≤Fintype.card G) :
    0≤chance P j ∧ chance P j≤1 := by
  have nz : 0<((Fintype.card G).choose j:ℝ) := by exact_mod_cast Nat.choose_pos fit
  unfold chance
  refine ⟨by positivity,(div_le_one nz).mpr ?_⟩
  have card := card_filter_le (s:=(univ : Finset G).powersetCard j) P
  rw [card_powersetCard,card_univ] at card
  exact_mod_cast card

theorem integrate {N : ℕ} {p q D : ℝ} (pp : 0≤p) (qp : 0≤q) (norm : p+q=1)
    {f g : ℕ → ℝ} (cmp : ∀ j≤N, f j ≤ g j+((j:ℝ)-N*p)^2/D^2) :
    (∑ j∈range (N+1), mass N p q j*f j) ≤ (∑ j∈range (N+1), mass N p q j*g j)+N*p*q/D^2 := by
  have mom := variance p q norm (univ : Finset (Fin N))
  simp only [card_univ,Fintype.card_fin] at mom
  calc
    _ ≤ ∑ j∈range (N+1), mass N p q j*(g j+((j:ℝ)-N*p)^2/D^2) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (cmp j (Nat.lt_succ_iff.mp (mem_range.mp hj))) (by unfold mass;positivity)
    _ = _ := by simp_rw [mul_add,mul_div_assoc'];rw [sum_add_distrib,←sum_div,mom]

theorem upper {P : Finset G → Prop} (up : Monotone P) {k : ℕ} (fit : k≤Fintype.card G)
    {p q D : ℝ} (pp : 0≤p) (qp : 0≤q) (norm : p+q=1) (dp : 0<D) (shift : k+D≤(Fintype.card G:ℝ)*p) :
    chance P k ≤ avg p q univ (fun A : Finset G => mark (P A))+(Fintype.card G:ℝ)*p*q/D^2 := by
  let N := Fintype.card G
  have cmp (j : ℕ) (jN : j≤N) : chance P k ≤ chance P j+((j:ℝ)-N*p)^2/D^2 := by
    by_cases high : k≤j
    · exact (increasing up high jN).trans (le_add_of_nonneg_right (by positivity))
    · have jl : (j:ℝ)≤k := by exact_mod_cast (show j≤k by omega)
      have h : D ≤ (N:ℝ)*p-j := by dsimp [N];linarith only [jl,shift]
      have one : 1≤((j:ℝ)-N*p)^2/D^2 := (one_le_div (sq_pos_of_pos dp)).mpr (by nlinarith only [sq_le_sq' (by linarith only [h,dp] : -((N:ℝ)*p-j)≤D) h])
      linarith only [(chance_bounds P fit).2,(chance_bounds P jN).1,one]
  have result := integrate pp qp norm cmp
  rw [←sum_mul,Green39CardinalityMoments.total p q norm N,one_mul,←mixture] at result
  exact result

theorem lower {P : Finset G → Prop} (up : Monotone P) {k : ℕ} (fit : k≤Fintype.card G)
    {p q D : ℝ} (pp : 0≤p) (qp : 0≤q) (norm : p+q=1) (dp : 0<D) (shift : (Fintype.card G:ℝ)*p+D≤k) :
    avg p q univ (fun A : Finset G => mark (P A)) ≤ chance P k+(Fintype.card G:ℝ)*p*q/D^2 := by
  let N := Fintype.card G
  have cmp (j : ℕ) (jN : j≤N) : chance P j ≤ chance P k+((j:ℝ)-N*p)^2/D^2 := by
    by_cases low : j≤k
    · exact (increasing up low fit).trans (le_add_of_nonneg_right (by positivity))
    · have jl : (k:ℝ)≤j := by exact_mod_cast (show k≤j by omega)
      have h : D ≤ (j:ℝ)-N*p := by dsimp [N];linarith only [jl,shift]
      have one : 1≤((j:ℝ)-N*p)^2/D^2 := (one_le_div (sq_pos_of_pos dp)).mpr (sq_le_sq' (by linarith only [h,dp]) h)
      linarith only [(chance_bounds P jN).2,(chance_bounds P fit).1,one]
  have result := integrate pp qp norm cmp
  rw [←sum_mul,Green39CardinalityMoments.total p q norm N,one_mul,←mixture] at result
  exact result

#print axioms upper
#print axioms lower

end Green39ShiftedSliceComparison
