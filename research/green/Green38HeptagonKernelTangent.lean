import Green38HeptagonSpectralSlack

/-! A sparse heptagon tangent which changes the weight at one specified letter. -/

namespace Green38HeptagonKernelTangent

open Green38HeptagonEdgeHarmonics Green38HeptagonFourierBasis Green38HeptagonSpectralSlack
open Matrix Finset ComplexConjugate
open scoped Matrix ComplexOrder

noncomputable def signal (x : Vertex) : ℝ := (if x=0 then 7 else 0)-1

noncomputable def response (h : Vertex) : ℂ := wave 0 1 + wave h (-1)
noncomputable def coeff (h : Vertex) : ℂ := (7*gamma:ℝ) / response h
noncomputable def u (x : Vertex) : ℂ := coeff 3 * wave 3 x + coeff (-3)*wave (-3) x
noncomputable def E := edge u
noncomputable def L : Matrix Vertex Vertex ℂ := Matrix.of fun x y =>
  ((gamma*(signal x+signal y):ℝ):ℂ)

theorem coeff_conj (h : Vertex) : conj (coeff h) = coeff (-h) := by
  simp only [coeff,map_div₀,Complex.conj_ofReal,response,map_add,zero_wave,map_one,conj_wave]

theorem real_edges (x : Vertex) : conj (u x) = u x := by
  simp [u,coeff_conj,conj_wave,add_comm]

theorem edge_hermitian : E.IsHermitian := by
  apply IsHermitian.ext
  intro x y
  change conj (edge u y x) = edge u x y
  have h1 : x=y+1 ↔ y=x-1 := by constructor <;> intro h <;> linear_combination -h
  have h2 : x=y-1 ↔ y=x+1 := by constructor <;> intro h <;> linear_combination -h
  simp only [edge,Matrix.of_apply,map_add,h1,h2]
  have he : (if y=x+1 then u (y-1) else 0) = (if y=x+1 then u x else 0) := by
    split_ifs with h
    · rw [h,add_sub_cancel_right]
    · rfl
  have he' : (if y=x-1 then u y else 0) = (if y=x-1 then u (x-1) else 0) := by
    split_ifs with h
    · rw [h]
    · rfl
  rw [he,he',add_comm]
  split_ifs <;> simp only [real_edges,map_zero]

theorem linear_hermitian : L.IsHermitian := by
  apply IsHermitian.ext
  intro x y
  simp [L,add_comm]

theorem transform_hermitian {B : Matrix Vertex Vertex ℂ} (hb : B.IsHermitian) :
    (transform B).IsHermitian := isHermitian_conjTranspose_mul_mul F hb

theorem edge_on_wave (b x : Vertex) : (E *ᵥ wave b) x =
    coeff 3*(wave b 1 + wave (3+b) (-1))*wave (3+b) x +
    coeff (-3)*(wave b 1 + wave (-3+b) (-1))*wave (-3+b) x := by
  rw [E,edge_mul]
  have hh (h : Vertex) := edge_transition h b x
  dsimp [edgeAction,u] at hh ⊢
  linear_combination coeff 3 * hh 3 + coeff (-3) * hh (-3)

theorem transformed_edge (a b : Vertex) : transform E a b =
    coeff 3*(wave b 1 + wave (3+b) (-1))*(if a=3+b then 7 else 0) +
    coeff (-3)*(wave b 1 + wave (-3+b) (-1))*(if a= -3+b then 7 else 0) := by
  rw [entry,← orthogonal a (3+b),← orthogonal a (-3+b),Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [edge_on_wave]
  ring

theorem signal_fourier (b : Vertex) :
    (∑ y : Vertex, (signal y : ℂ)*wave b y) = 7 - (if b=0 then 7 else 0) := by
  simp only [signal,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,Finset.sum_sub_distrib,
    one_mul,sum_wave]
  congr 1
  classical
  simp_rw [apply_ite Complex.ofReal,ite_mul]
  simp [wave]

theorem linear_on_wave (b x : Vertex) : (L *ᵥ wave b) x =
    (gamma:ℂ)*((signal x:ℂ)*(if b=0 then 7 else 0) + (7-(if b=0 then 7 else 0))) := by
  change (∑ y : Vertex, ((gamma*(signal x+signal y):ℝ):ℂ)*wave b y) = _
  rw [← signal_fourier b, ← sum_wave b,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  push_cast
  ring

theorem transformed_linear (a b : Vertex) : transform L a b =
    (gamma:ℂ)*((if b=0 then 7 else 0)*(7-(if a=0 then 7 else 0)) +
      (7-(if b=0 then 7 else 0))*(if a=0 then 7 else 0)) := by
  have hs : (∑ x : Vertex, conj (wave a x)*(signal x:ℂ)) = 7-(if a=0 then 7 else 0) := by
    simpa only [conj_wave,mul_comm (wave (-a) _) _,neg_eq_zero] using signal_fourier (-a)
  have hw : (∑ x : Vertex, conj (wave a x)) = (if a=0 then 7 else 0) := by
    simp_rw [conj_wave,sum_wave,neg_eq_zero]
  rw [entry,← hs,← hw,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [linear_on_wave]
  ring

theorem compressed (a b : Vertex) (ha : d a=0) (hb : d b=0) :
    transform (E-L) a b = 0 := by
  have he (h : Vertex) : coeff h*(wave 0 1+wave h (-1)) = (7*gamma:ℝ) := by
    exact div_mul_cancel₀ _ (nonzero_row_response _)
  have hzero (a : Vertex) (ha : d a=0) : transform (E-L) a 0 = 0 := by
    rw [transform,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]
    change transform E a 0 - transform L a 0 = 0
    rw [transformed_edge,transformed_linear]
    rcases (zero_characterization a).2.mp ha with h|h|h <;> subst a <;>
      simp (disch := decide) only [add_zero,he,if_pos,if_neg] <;> push_cast <;> ring
  rcases (zero_characterization b).2.mp hb with hb | hb | hb
  · simpa [hb] using hzero a ha
  all_goals
    rcases (zero_characterization a).2.mp ha with ha | ha | ha
    · subst a
      have hv := (transform_hermitian (edge_hermitian.sub linear_hermitian)).apply 0 b
      rw [hzero b (by simp [hb,d,eigen_neg,eigen_three])] at hv
      simpa using hv.symm
    all_goals
      subst a; subst b
      simp only [transform,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]
      change transform E _ _ - transform L _ _ = 0
      rw [transformed_edge,transformed_linear]
      simp (disch := decide) only [if_neg]
      ring

end Green38HeptagonKernelTangent
