import ThetaNondivisibleCone

/-! Removing the cotangents costs at most two units per retained cell in the original sum. -/
namespace Arxiv.«2501.03234».ThetaArithmeticRectangle
open Finset Real ThetaCotangentTriangle ThetaReciprocalCutoff ThetaNondivisibleCone
noncomputable section

def rectangle (p J K : ℕ) :=
  2/(p:ℝ)*∑ j∈range J,weight p (2*j+1)*∑ k∈range K,weight p (2*k+1)*(nondivSign p (2*j+1) (2*k+1):ℝ)

def rational (p J K : ℕ) : ℚ :=
  ∑ j∈range J, ∑ k∈range K, (nondivSign p (2*j+1) (2*k+1):ℚ)/((2*(j:ℚ)+1)*(2*(k:ℚ)+1))

private theorem cell {p u v : ℕ} (hu : 0<u) (hv : 0<v) (hul : u<p) (hvl : v<p) :
    |weight p u*weight p v-linearWeight p u*linearWeight p v|≤p := by
  have H {u v : ℕ} (hv : 0<v) (hvu : v≤u) (hul : u<p) :
      |weight p u*weight p v-linearWeight p u*linearWeight p v|≤p := by
    apply (product_error hv hvu hul).trans
    calc (u:ℝ)/v≤u := div_le_self (by positivity) (by exact_mod_cast hv)
         _≤p := by exact_mod_cast hul.le
  rcases le_total v u with h|h
  · exact H hv h hul
  · rw [mul_comm (weight p u),mul_comm (linearWeight p u)]
    exact H hu h hvl

theorem linear_error {p J K : ℕ} (hp : 0<p) (hJ : J≤p/2) (hK : K≤p/2) :
    |rectangle p J K-(8*p/π^2)*(rational p J K:ℝ)|≤2*(J:ℝ)*K := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  let u := fun j : ℕ => 2*j+1
  let g := fun j k => (nondivSign p (u j) (u k):ℝ)
  let e := fun j k => (weight p (u j)*weight p (u k)-linearWeight p (u j)*linearWeight p (u k))*g j k
  have ident : rectangle p J K-(8*p/π^2)*(rational p J K:ℝ)=2/(p:ℝ)*∑ j∈range J,∑ k∈range K,e j k := by
    unfold rectangle rational
    push_cast
    simp_rw [mul_sum]
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    dsimp [e,g,u,linearWeight]
    push_cast
    field_simp
    ring
  have hcell (j : ℕ) (hj : j∈range J) (k : ℕ) (hk : k∈range K) : |e j k|≤p := by
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    have h := cell (p:=p) (u:=u j) (v:=u k) (by dsimp [u];omega) (by dsimp [u];omega)
      (by dsimp [u];omega) (by dsimp [u];omega)
    have hs : |g j k|≤1 := by
      unfold g nondivSign reciprocalSign
      split_ifs <;> norm_num
    dsimp only [e]
    rw [abs_mul]
    exact (mul_le_mul h hs (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hsum (j : ℕ) (hj : j∈range J) : |∑ k∈range K,e j k|≤(K:ℝ)*p := by
    simpa using (abs_sum_le_sum_abs ..).trans (sum_le_sum (hcell j hj))
  rw [ident,abs_mul,abs_of_pos (by positivity : 0<2/(p:ℝ))]
  have ht : |∑ j∈range J,∑ k∈range K,e j k|≤(J:ℝ)*(K*p) := by
    simpa using (abs_sum_le_sum_abs ..).trans (sum_le_sum hsum)
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0≤2/(p:ℝ))).trans_eq
  field_simp

#print axioms linear_error
end
end Arxiv.«2501.03234».ThetaArithmeticRectangle
