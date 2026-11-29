import ThetaRegularCotangentMesh

/-! Shifted midpoint quadrature for the positive integers. -/
namespace Arxiv.«2501.03234».ThetaFullCotangentMesh
open Real Set Finset ThetaCenteredQuadrature ThetaRegularCotangentMesh
noncomputable section

theorem origin {y : ℝ} (hy : 0<y) (hπ : y≤π/4) : |F y|≤y^2 := by
  have ht := le_tan hy.le (by linarith only [hπ,pi_pos])
  have hc := cos_pos_of_mem_Ioo (x:=y) ⟨by linarith only [hy,pi_pos],by linarith only [hπ,pi_pos]⟩
  rw [tan_eq_sin_div_cos,le_div_iff₀ hc] at ht
  have hlo : cos y≤sinc y := by
    rw [sinc_of_ne_zero hy.ne',le_div_iff₀ hy];linarith
  have hb := one_sub_sq_div_two_le_cos (x:=y)
  have h1 : y≤1 := by linarith only [hπ,pi_lt_four]
  have h2 : 1/2≤sinc y := by nlinarith only [hlo,hb,mul_self_le_mul_self hy.le h1]
  have hs : 0<sinc y := by linarith
  rw [F,abs_of_nonpos (log_nonpos hs.le (sinc_le_one _))]
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at hh
  apply hh.trans
  rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hs]
  nlinarith only [hlo,hb,mul_le_mul_of_nonneg_right h2 (sq_nonneg y)]

theorem translated : ∃ A : ℝ,0<A ∧ ∀ (m : ℕ) (y : ℝ),0<y →
    ((m:ℝ)+1/2)*y≤3*π/4 →
    |y*∑ k∈range m,g (((k:ℝ)+1)*y)-(F (((m:ℝ)+1/2)*y)-F (y/2))|≤A*y^2 := by
  obtain ⟨C,hC,H⟩ := ThetaRegularCotangentMesh.bounded
  refine ⟨C*π,by positivity,?_⟩
  intro m y hy hlim
  let t (k : ℕ) := ((k:ℝ)+1/2)*y
  let b (k : ℕ) := ((k:ℝ)+1)*y
  have hrow (k : ℕ) (hk : k∈range m) :
      |y*g (b k)-(F (t (k+1))-F (t k))|≤C*(y/2)^3/3 := by
    have hkn : (k:ℝ)+1≤m := by exact_mod_cast (mem_range.mp hk)
    have hl : b k-y/2=t k := by dsimp [t,b];ring
    have hr : b k+y/2=t (k+1) := by dsimp [t,b];push_cast;ring
    have h0 : 0≤b k-y/2 := by rw [hl];dsimp [t];positivity
    have hL : b k+y/2≤3*π/4 := by dsimp [b];nlinarith only [hlim,mul_le_mul_of_nonneg_right hkn hy.le]
    have hb : b k∈Ioo 0 π := ⟨by linarith,by linarith only [hL,hy,pi_pos]⟩
    have h := midpoint (f:=F) (show 0<y/2 by positivity) (fun _ ht => regularity ht) H h0 hL
    rw [hl,hr,derivative hb,show 2*(y/2)=y by ring,abs_sub_comm] at h
    exact h
  have h := (abs_sum_le_sum_abs (fun k => y*g (b k)-(F (t (k+1))-F (t k))) (range m)).trans (sum_le_sum hrow)
  rw [sum_sub_distrib,←mul_sum,sum_range_sub (fun k => F (t k)),show t 0=y/2 by dsimp [t];ring] at h
  apply h.trans
  simp only [sum_const,card_range,nsmul_eq_mul]
  have hcy : 0≤C*y^2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hlim hcy,mul_nonneg pi_pos.le hcy,mul_nonneg hy.le hcy]

#print axioms translated
end
end Arxiv.«2501.03234».ThetaFullCotangentMesh
