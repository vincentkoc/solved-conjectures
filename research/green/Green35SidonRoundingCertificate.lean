import Green35SidonRoundingFinite
import Green35SidonRoundingProfile
import Green35SidonGreenBound

/-! Explicit simultaneous rounding of an autoconvolution window certificate. -/
namespace Green35SidonRounding
open Finset Polynomial Green35Sidon Green35Window Green35Polynomial
open scoped ENNReal

/-- Exponential upper bound for failure of the size or any of the ordered sum caps. -/
noncomputable def failure (N G : ℕ) (δ T : ℝ) : ℝ :=
  Real.exp (-(δ^2)*T)+(2*N:ℝ)*Real.exp (-(δ^2)*G/4)

private theorem smooth_mass {n h N : ℕ} (hn : 0<n) (hh : 0<h) (eq : N=n+h-1)
    {p : Fin n → ℝ} (hp : IsProfile p) :
    ∑ i ∈ range N,(smooth p h).coeff i = 1 := by
  let Q := smooth p h
  have deg : Q.natDegree<N := eq ▸ smooth_degree p hn hh
  have rep := congrArg (fun F : ℝ[X] => F.eval 1) (Q.as_sum_range' N deg)
  simp only [eval_finsetSum,eval_monomial,one_pow,mul_one] at rep
  exact rep.symm.trans (eval_smooth hp hh)

/-- The two quadratic budgets certify valid inclusion probabilities and the expected
sum counts. The estimate uses the target interval length and includes all diagonal pairs. -/
theorem round_profile {n h N G : ℕ} (hn : 0<n) (hh : 0<h) (eq : N=n+h-1)
    {p : Fin n → ℝ} (hp : IsProfile p) {M T δ : ℝ} (hm : 0≤M) (cap : WindowCap p M)
    (ht : 0≤T) (hd : 0<δ) (dh : δ≤1/2)
    (sites : T^2*(2*M)≤(n:ℝ)*h)
    (pairs : T^2*(((h:ℝ)+1)*M)≤((1-δ)^2*G)*((n:ℝ)*h))
    (budget : failure N G δ T < 1) :
    ∃ S ⊆ range N, (1-2*δ)*T<S.card ∧ ∀ z, (fiber S z).card≤G := by
  let Q := smooth p h
  have den : 0<(n:ℝ)*h := by positivity
  apply round_polynomial N G (C T*Q) hd dh
  · intro i
    rw [coeff_C_mul];exact mul_nonneg ht (smooth_nonneg hp i)
  · intro i _
    rw [coeff_C_mul]
    have b := mul_le_mul_of_nonneg_left (smooth_site_bound hp hh cap i) (sq_nonneg T)
    change T^2*((n:ℝ)*h*(Q.coeff i)^2)≤_ at b
    by_contra! larger
    have sq : 1<(T*Q.coeff i)^2 := by nlinarith only [larger,sq_nonneg (T*Q.coeff i-1)]
    nlinarith only [sites,b,mul_lt_mul_of_pos_left sq den]
  · simp only [coeff_C_mul,←mul_sum]
    rw [show ∑ i ∈ range N,Q.coeff i=1 from smooth_mass hn hh eq hp,mul_one]
  · intro i
    rw [mul_pow,←C_pow,coeff_C_mul]
    apply (mul_le_mul_of_nonneg_left (smooth_square_coeff hn hh hm cap i) (sq_nonneg T)).trans
    rw [←mul_div_assoc,div_le_iff₀ den]
    exact pairs
  · exact budget

/-- Any bound strictly above Green's essential infimum supplies a feasible vector
on every positive grid. -/
theorem profile_above_green {n : ℕ} (hn : 0<n) {M : ℝ} (larger : (Green35.c ⊤).toReal < M) :
    ∃ p : Fin n → ℝ, IsProfile p ∧ WindowCap p M := by
  have v := ((bracket hn).1.1).trans_lt larger
  obtain ⟨m,⟨_,p,hp,cap⟩,less⟩ := exists_lt_of_csInf_lt (feasible_nonempty hn) v
  exact ⟨p,hp,fun l h => (cap l h).trans (mul_le_mul_of_nonneg_left less.le (by positivity))⟩

/-- With the indicated sampling mass the pair budget is exact. A width of at least
twice the ordered cap minus one also guarantees that every site probability is at most one. -/
theorem finite_green_rounding {n h N G : ℕ} (hn : 0<n) (hh : 0<h) (eq : N=n+h-1)
    (wide : 2*G≤h+1) {M δ : ℝ} (larger : (Green35.c ⊤).toReal < M)
    (hd : 0<δ) (dh : δ≤1/2) :
    let T := (1-δ)*Real.sqrt ((G:ℝ)*(n*h)/(((h:ℝ)+1)*M))
    failure N G δ T < 1 →
      ∃ S ⊆ range N, (1-2*δ)*T<S.card ∧ ∀ z, (fiber S z).card≤G := by
  dsimp only
  let T := (1-δ)*Real.sqrt ((G:ℝ)*(n*h)/(((h:ℝ)+1)*M))
  change failure N G δ T<1 → _
  intro budget
  have mp := green_positive.trans larger
  have dd : 0≤1-δ := by linarith
  obtain ⟨p,hp,cap⟩ := profile_above_green hn larger
  apply round_profile hn hh eq hp mp.le cap (show 0≤T from mul_nonneg dd (Real.sqrt_nonneg _)) hd dh _ _ budget
  all_goals have exact_sq : T^2*(((h:ℝ)+1)*M) = (1-δ)^2*((G:ℝ)*(n*h)) := by
              dsimp only [T];rw [mul_pow,Real.sq_sqrt (by positivity)]
              field_simp
  · have one : (1-δ)^2 ≤ 1 := by nlinarith [mul_nonneg hd.le dd]
    have wr : 2*(G:ℝ)≤(h:ℝ)+1 := by exact_mod_cast wide
    have upper : (1-δ)^2*((G:ℝ)*(n*h)) ≤ G*(n*h) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right one (show 0≤(G:ℝ)*(n*h) by positivity)
    apply le_of_mul_le_mul_left (a:=(h:ℝ)+1) _ (by positivity)
    nlinarith only [exact_sq,upper,mul_le_mul_of_nonneg_right wr (show 0≤(n:ℝ)*h by positivity)]
  · rw [exact_sq];ring_nf;exact le_rfl

#print axioms failure
#print axioms round_profile
#print axioms profile_above_green
#print axioms finite_green_rounding
end Green35SidonRounding
