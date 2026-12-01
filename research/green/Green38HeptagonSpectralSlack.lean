import Green38HeptagonFourierBasis
import FormalConjectures.GreensOpenProblems.«38»

/-! The Lovász heptagon kernel after subtracting the constant handle. -/

namespace Green38HeptagonSpectralSlack

open Green38HeptagonEdgeHarmonics Green38HeptagonFourierBasis Matrix Finset Real ComplexConjugate
open scoped Matrix ComplexOrder

noncomputable def c := Real.cos (Real.pi/7)
noncomputable def gamma : ℝ := (1+1/c)/7
noncomputable def eigen (k : Vertex) : ℝ := 1 + (wave k 1).re/c
noncomputable def d (k : Vertex) : ℝ := if k=0 then 0 else 7*eigen k

theorem c_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
theorem gamma_pos : 0 < gamma := by unfold gamma; have := c_pos; positivity
theorem inverse_capacity : gamma⁻¹ = Green38.C₂ := by
  have he : gamma = (c+1)/(7*c) := by
    unfold gamma
    field_simp [c_pos.ne']
  rw [he,inv_div]
  change 7*c/(c+1) = 7*c/(1+c)
  rw [add_comm c]

theorem wave_re (k : Vertex) : (wave k 1).re = Real.cos (2*Real.pi*k.val/7) := by
  rw [wave,mul_one,ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_re]
  norm_num
  ring_nf

theorem eigen_three : eigen 3 = 0 := by
  rw [eigen,wave_re]
  rw [show (3:Vertex).val = 3 by decide, Nat.cast_ofNat]
  rw [show 2*Real.pi*3/7 = Real.pi-Real.pi/7 by ring,Real.cos_pi_sub]
  change 1 + -c/c = 0
  field_simp [c_pos.ne']
  norm_num

theorem eigen_neg (k : Vertex) : eigen (-k) = eigen k := by
  rw [eigen,eigen,← conj_wave]
  rfl

private theorem angle_pos {k : Vertex} (h : k.val ≤ 2) : 0 < eigen k := by
  have hv : (k.val:ℝ) ≤ 2 := by exact_mod_cast h
  have ha : 2*Real.pi*k.val/7 < Real.pi-Real.pi/7 := by
    nlinarith [mul_le_mul_of_nonneg_left hv Real.pi_pos.le, Real.pi_pos]
  have hz := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 2*Real.pi*k.val/7 by positivity)
    (show Real.pi-Real.pi/7 ≤ Real.pi by linarith [Real.pi_pos]) ha
  rw [Real.cos_pi_sub] at hz
  rw [eigen,wave_re]
  have hq := (lt_div_iff₀ c_pos).mpr (show -1*c < Real.cos (2*Real.pi*k.val/7) by simpa [c] using hz)
  linarith

theorem zero_characterization (k : Vertex) :
    (0 ≤ d k) ∧ (d k = 0 ↔ k=0 ∨ k=3 ∨ k= -3) := by
  have h1 := angle_pos (k := 1) (by decide)
  have h2 := angle_pos (k := 2) (by decide)
  have cases7 : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k= -3 ∨ k= -2 ∨ k= -1 := by revert k; decide
  by_cases hz : k=0 ∨ k=3 ∨ k= -3
  · have he : d k = 0 := by
      rcases hz with h|h|h <;> subst k <;> simp [d,eigen_neg,eigen_three]
    simp [he,hz]
  · have h0 : k ≠ 0 := fun he => hz (Or.inl he)
    have he : 0 < eigen k := by
      rcases cases7 with h|h|h|h|h|h|h
      · exact False.elim (h0 h)
      · rwa [h]
      · rwa [h]
      · exact False.elim (hz (Or.inr (Or.inl h)))
      · exact False.elim (hz (Or.inr (Or.inr h)))
      · simpa [h,eigen_neg] using h2
      · simpa [h,eigen_neg] using h1
    have hd : 0 < d k := by simp only [d,if_neg h0]; positivity
    simp [hd.le,hd.ne',hz]

noncomputable def edge (u : Vertex → ℂ) : Matrix Vertex Vertex ℂ := Matrix.of fun x y =>
  (if y=x+1 then u x else 0) + (if y=x-1 then u (x-1) else 0)

theorem edge_mul (u v : Vertex → ℂ) (x : Vertex) :
    (edge u *ᵥ v) x = edgeAction u v x := by
  classical
  simp [edge,edgeAction,mulVec,dotProduct,add_mul,ite_mul,Finset.sum_add_distrib]

noncomputable def K : Matrix Vertex Vertex ℂ := 1 + edge (fun _ => (1/(2*c):ℝ))

noncomputable def J : Matrix Vertex Vertex ℂ := Matrix.of fun _ _ => (gamma:ℂ)

theorem kernel_wave (k x : Vertex) : (K *ᵥ wave k) x = (eigen k:ℂ)*wave k x := by
  rw [K,add_mulVec,one_mulVec,Pi.add_apply,edge_mul,edgeAction,wave_add,
    sub_eq_add_neg,wave_add k x (-1)]
  have hc : (wave k (-1)) = conj (wave k 1) := by rw [conj_wave]; simp [wave]
  rw [hc,eigen]
  have hre := Complex.add_conj (wave k 1)
  push_cast at hre ⊢
  have hn : (c:ℂ)≠0 := by exact_mod_cast c_pos.ne'
  field_simp
  linear_combination (wave k x)*hre

theorem constant_wave (k x : Vertex) :
    (J *ᵥ wave k) x = (if k=0 then (7*gamma:ℝ) else 0 : ℝ) * (wave k x : ℂ) := by
  classical
  simp only [J,mulVec,dotProduct,Matrix.of_apply,← Finset.mul_sum,sum_wave]
  by_cases h : k=0 <;> simp [h,zero_wave]
  ring

theorem diagonal_slack : transform (K-J) = diagonal (fun k => (d k:ℂ)) := by
  ext a b
  rw [entry]
  simp_rw [sub_mulVec,Pi.sub_apply,kernel_wave,constant_wave,← sub_mul]
  rw [show (∑ x : Vertex, conj (wave a x) *
      (((eigen b:ℂ) - ((if b=0 then (7*gamma:ℝ) else 0):ℝ)) * wave b x)) =
      ((eigen b:ℂ) - ((if b=0 then (7*gamma:ℝ) else 0):ℝ)) *
        ∑ x : Vertex, conj (wave a x) * wave b x by rw [Finset.mul_sum]; congr 1; ext; ring,
      orthogonal]
  by_cases he : a=b
  · subst b
    by_cases h : a=0
    · subst a
      simp [eigen,zero_wave,d,gamma]
      ring
    · simp [h,d]
      ring
  · simp [he]

end Green38HeptagonSpectralSlack
