import Green38HeptagonKernelTangent
import Green38MarginalThetaPerturbation
import Green38ShiftedHandleNorm

/-! A heptagon handle with a prescribed one-letter tilt and quadratic diagonal cost. -/

namespace Green38RegularizedVertexTilt

open Green38HeptagonEdgeHarmonics Green38HeptagonFourierBasis Green38HeptagonSpectralSlack
open Green38HeptagonKernelTangent Green38ShiftedHandleNorm Matrix Finset
open scoped Matrix ComplexOrder

noncomputable def Q : Matrix Vertex Vertex ℂ := Matrix.of fun x y =>
  ((gamma * signal x * signal y : ℝ):ℂ)

noncomputable def weight (t : ℝ) (x : Vertex) : ℝ := Real.sqrt gamma * (1+t*signal x)

theorem gram_expansion (t : ℝ) : gram (weight t) = Green38HeptagonSpectralSlack.J + t • L + t^2 • Q := by
  ext x y
  simp only [Green38ShiftedHandleNorm.gram_apply,weight,Matrix.add_apply,Matrix.smul_apply,Green38HeptagonSpectralSlack.J,L,Q,Matrix.of_apply,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one]
  have hs : ((Real.sqrt gamma : ℝ):ℂ)^2 = gamma := by exact_mod_cast Real.sq_sqrt gamma_pos.le
  linear_combination (1+(t:ℂ)*(signal x:ℂ))*(1+(t:ℂ)*(signal y:ℂ))*hs

theorem transform_add (A B : Matrix Vertex Vertex ℂ) :
    transform (A+B) = transform A + transform B := by simp [transform,Matrix.mul_add,Matrix.add_mul]

theorem transform_sub (A B : Matrix Vertex Vertex ℂ) :
    transform (A-B) = transform A - transform B := by simp [transform,Matrix.mul_sub,Matrix.sub_mul]

theorem transform_scale (t : ℝ) (A : Matrix Vertex Vertex ℂ) :
    transform (t • A) = t • transform A := by simp [transform]

theorem transform_one : transform 1 = (7:ℝ) • (1:Matrix Vertex Vertex ℂ) := by
  simpa [transform] using column_identity

theorem matrix_certificate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      (K + t • E + (C*t^2) • (1 : Matrix Vertex Vertex ℂ) - gram (weight t)).PosSemidef := by
  have hQ : Q.IsHermitian := by apply IsHermitian.ext; intro i j; simp [Q]; ring
  obtain ⟨R,hR,hcert⟩ := Green38MarginalThetaPerturbation.regularize d
    (fun k => (zero_characterization k).1) (transform (E-L)) (transform Q)
    (transform_hermitian (edge_hermitian.sub linear_hermitian)) (transform_hermitian hQ) compressed
  refine ⟨R/7, by positivity, fun t => psd_of_transform ?_⟩
  rw [gram_expansion,transform_sub,transform_add,transform_add,transform_add,transform_add,
    transform_scale,transform_scale,transform_scale,transform_scale,transform_one]
  have hbase := diagonal_slack
  rw [transform_sub] at hbase
  have ht := hcert t
  rw [← hbase,transform_sub,smul_sub,smul_sub,smul_smul] at ht
  rw [smul_smul,show R/7*t^2*7 = t^2*R by ring]
  convert ht using 1
  abel

theorem edge_off {x y : Vertex} (h : x-y ∉ ({-1,0,1}:Finset Vertex)) (v : Vertex → ℂ) :
    edge v x y = 0 := by
  have hh : y ≠ x+1 := by
    intro e
    apply h
    simp [e]
  have hh' : y ≠ x-1 := by
    intro e
    apply h
    simp [e]
  simp [edge,hh,hh']

theorem edge_diag (v : Vertex → ℂ) (x : Vertex) : edge v x x = 0 := by
  have ho : (1:Vertex) ≠ 0 := by decide
  have h1 : x≠x+1 := by intro e; exact ho (by linear_combination -e)
  have h2 : x≠x-1 := by intro e; exact ho (by linear_combination e)
  simp [edge,h1,h2]

theorem translated_certificate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Vertex) (t : ℝ),
      ∃ M : Matrix Vertex Vertex ℂ,
        (∀ x, M x x = ((1+C*t^2 : ℝ):ℂ)) ∧
        (∀ x y, x-y ∉ ({-1,0,1}:Finset Vertex) → M x y = 0) ∧
        (M - gram (fun x => weight t (x-a))).PosSemidef := by
  obtain ⟨C,hC,h⟩ := matrix_certificate
  refine ⟨C,hC,fun a t => ?_⟩
  let G := K + t • E + (C*t^2) • (1 : Matrix Vertex Vertex ℂ)
  let shift := fun x : Vertex => x-a
  refine ⟨G.submatrix shift shift,fun x => ?_,fun x y hxy => ?_,?_⟩
  · simp [G,shift,K,E,edge_diag]
  · have hh : shift x-shift y ∉ ({-1,0,1}:Finset Vertex) := by simpa [shift] using hxy
    have hne : shift x ≠ shift y := by
      intro he
      exact hh (by simp [he])
    simp [G,K,E,shift,hne,edge_off hh]
  · exact (h t).submatrix shift

end Green38RegularizedVertexTilt
