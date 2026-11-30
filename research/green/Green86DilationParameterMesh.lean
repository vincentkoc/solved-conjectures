import Green86DilationGridCoordinates

/-! Every parameter in a mesh interval has the same aligned-cell codes. -/

namespace Green86DilationParameterMesh

open Finset Green86LacunaryGridMoment Green86DilationGridCoordinates Green86DilationSlidingCells

noncomputable def index (A : Finset ℕ) (θ : ℝ) : ℕ := ⌊(A.card*common A:ℕ)*θ⌋₊

theorem in_grid {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) (hne : A.Nonempty) {θ : ℝ}
    (lo : 0 ≤ θ) (hθ : θ < 1) : index A θ ∈ grid A := by
  have m : 0 < A.card*common A := Nat.mul_pos (card_pos.mpr hne) (common_pos hp)
  apply mem_range.mpr
  apply (Nat.floor_lt (by positivity)).mpr
  have rm : (0:ℝ)<(A.card*common A:ℕ) := by exact_mod_cast m
  simpa using mul_lt_mul_of_pos_left hθ rm

theorem code {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) {θ : ℝ} (hθ : 0≤θ) (i : ℕ) (hi : i∈A) :
    cell A.card (θ*i) = (index A θ/width A i:ℕ) := by
  have hv := width_pos hp i
  have id : (i:ℝ)*(width A i:ℝ)=common A := by exact_mod_cast den hi
  have same : (A.card:ℝ)*(θ*i)=((A.card*common A:ℕ):ℝ)*θ/width A i := by
    rw [eq_div_iff (by positivity : (width A i:ℝ)≠0)]
    push_cast
    linear_combination (A.card:ℝ)*θ*id
  rw [cell,same,Int.floor_div_natCast]
  rw [Int.natCast_div,←Int.natCast_floor_eq_floor (by positivity)]
  rfl

theorem inside {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) (hne : A.Nonempty) {θ : ℝ}
    (hθ : 0≤θ) :
    θ ∈ Set.Ico ((index A θ:ℝ)/(A.card*common A:ℕ))
      (((index A θ:ℝ)+1)/(A.card*common A:ℕ)) := by
  have m : (0:ℝ)<(A.card*common A:ℕ) := by
    exact_mod_cast Nat.mul_pos (card_pos.mpr hne) (common_pos hp)
  have lo := Nat.floor_le (mul_nonneg m.le hθ)
  have hi := Nat.lt_floor_add_one (((A.card*common A:ℕ):ℝ)*θ)
  exact ⟨(div_le_iff₀ m).mpr (by simpa [index,mul_comm] using lo),
    (lt_div_iff₀ m).mpr (by simpa [index,mul_comm] using hi)⟩

end Green86DilationParameterMesh

#print axioms Green86DilationParameterMesh.index
#print axioms Green86DilationParameterMesh.in_grid
#print axioms Green86DilationParameterMesh.code
#print axioms Green86DilationParameterMesh.inside
