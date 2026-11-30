import Green51MesoscopicOmissionRate
import Green51PolynomialVacancyBudgets

/-! # Independent approximation for all growing vacancy events of a binary sumset -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green53BasisHoles Filter Real
open scoped Classical Topology Pointwise

theorem uniform (p : ℕ → ℝ) (range : ∀ᶠ n in atTop, p n∈Set.Icc (0:ℝ) 1)
    (live : ∀ᶠ n in atTop, 1≤hole_mean n (p n))
    (decay : Tendsto (fun n => budget n (p n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ F : Finset (Cube (n+2)) → ℝ,
      (∀ B, 0≤F B ∧ F B≤1) →
      |expect (p n) univ (fun A => F (sites n∩omitted A)) -
        expect (vacancy n (p n)) (sites n) F|<ε := by
  intro ε he
  have lim := (Real.continuous_sqrt.continuousAt.tendsto.comp decay).const_mul (32:ℝ)
  simp only [Real.sqrt_zero,mul_zero] at lim
  filter_upwards [range,live,decay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024)),
    lim.eventually (gt_mem_nhds he)] with n h hl hs ht
  exact fun F hf => (mesoscopic_rate h.1 h.2 hl hs.le F hf).trans_lt ht

theorem polynomial (p : ℕ → ℝ) (range : ∀ᶠ n in atTop, p n∈Set.Icc (0:ℝ) 1)
    (live : ∀ᶠ n in atTop, 1≤hole_mean n (p n)) (k : ℕ) {C : ℝ} (hc : 0≤C)
    (upper : ∀ᶠ n in atTop, hole_mean n (p n)≤C*((n:ℝ)+2)^k) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ F : Finset (Cube (n+2)) → ℝ,
      (∀ B, 0≤F B ∧ F B≤1) →
      |expect (p n) univ (fun A => F (sites n∩omitted A)) -
        expect (vacancy n (p n)) (sites n) F|<ε := by
  apply uniform p range live
  exact polynomial_decay k hc _ (live.mono fun _ h => (by exact zero_le_one.trans h)) upper

theorem original (p : ℕ → ℝ) (range : ∀ᶠ n in atTop, p n∈Set.Icc (0:ℝ) 1)
    (live : ∀ᶠ n in atTop, 1≤hole_mean n (p n))
    (decay : Tendsto (fun n => budget n (p n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ E : Finset (Finset (Cube (n+2))),
      |expect (p n) univ (fun A => if (univ.erase 0)∩(A+A)ᶜ∈E then 1 else 0) -
        expect (vacancy n (p n)) (univ.erase 0) (fun D => if D∈E then 1 else 0)|<ε := by
  intro ε he
  filter_upwards [uniform p range live decay ε he] with n h
  intro E
  exact h (fun D => if D∈E then 1 else 0) (fun D => by split <;> norm_num)

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.uniform
#print axioms Green51GrowingOmissionLaw.polynomial
#print axioms Green51GrowingOmissionLaw.original
