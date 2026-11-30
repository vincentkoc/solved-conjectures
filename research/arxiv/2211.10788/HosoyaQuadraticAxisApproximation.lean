import Mathlib

/-! An inhomogeneous box bound for a specified coset of a planar integer lattice. -/
namespace HosoyaQuadraticWitness

theorem axis_approximation {p W S x y u v : ℤ} (pp : 0<p) (wp : 0<W)
    (det : x*v-y*u=p) (xs : |x|≤S) (ys : |y|≤S) (us : |u|≤S) (vs : |v|≤S)
    (L : ℤ) : ∃ a b : ℤ,
      |L-(p+W*(a*x+b*u))|≤2*W*S ∧ |W*(a*y+b*v)|≤2*W*S := by
  let M := p*W
  let A := (L-p)*v
  let B := -(L-p)*y
  let a := A/M
  let b := B/M
  let r := A%M
  let s := B%M
  have mp : 0<M := mul_pos pp wp
  have ra : r+a*M=A := Int.emod_add_ediv_mul ..
  have sb : s+b*M=B := Int.emod_add_ediv_mul ..
  have rp : 0≤r := Int.emod_nonneg _ mp.ne'
  have sp : 0 ≤ s := Int.emod_nonneg _ mp.ne'
  have rm : r≤M := (Int.emod_lt_of_pos _ mp).le
  have sm : s≤M := (Int.emod_lt_of_pos _ mp).le
  have first : p*(L-(p+W*(a*x+b*u)))=r*x+s*u := by
    dsimp only [A,B,M] at ra sb
    linear_combination -(L-p)*det-x*ra-u*sb
  have second : -p*(W*(a*y+b*v))=r*y+s*v := by
    dsimp only [A,B,M] at ra sb
    linear_combination -y*ra-v*sb
  have both (i j : ℤ) (hi : |i|≤S) (hj : |j|≤S) : |r*i+s*j|≤p*(2*W*S) := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg rp,abs_of_nonneg sp]
    have left := mul_le_mul rm hi (abs_nonneg i) mp.le
    have right := mul_le_mul sm hj (abs_nonneg j) mp.le
    dsimp only [M] at left right
    linarith only [left,right]
  refine ⟨a,b,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ pp).mp
    simpa only [←first,abs_mul,abs_of_pos pp] using both x u xs us
  · apply (mul_le_mul_iff_right₀ pp).mp
    simpa only [←second,abs_mul,abs_neg,abs_of_pos pp] using both y v ys vs

#print axioms axis_approximation
end HosoyaQuadraticWitness
