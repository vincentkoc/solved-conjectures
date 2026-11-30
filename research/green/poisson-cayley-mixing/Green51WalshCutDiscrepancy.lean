import Green51RealWalshOrthogonality

/-! # Fourier control of all bipartite sums of a test function -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise

theorem energy {n : ℕ} (f : Cube n→ℝ) :
    ∑ r,(fourier f r)^2=(2:ℝ)^n*∑ x,(f x)^2 := by
  calc _ = ∑ r,∑ x,f x*(fourier f r*phase r x) := by
             apply sum_congr rfl;intro r _
             rw [sq,show (∑ x,f x*(fourier f r*phase r x))=fourier f r*(∑ x,f x*phase r x) by
               rw [mul_sum];apply sum_congr rfl;intros;ring]
             rfl
       _ = ∑ x,f x*((2:ℝ)^n*f x) := by rw [sum_comm];simp_rw [←mul_sum,inversion]
       _ = _ := by rw [mul_sum];apply sum_congr rfl;intros;ring

theorem pair_expansion {n : ℕ} (f u v : Cube n→ℝ) :
    (2:ℝ)^n*(∑ x,∑ y,u x*v y*f (x+y))=∑ r,fourier f r*fourier u r*fourier v r := by
  rw [mul_sum]
  simp_rw [mul_sum]
  calc _ = ∑ x,∑ y,∑ r,fourier f r*(u x*phase r x)*(v y*phase r y) := by
             apply sum_congr rfl;intro x _
             apply sum_congr rfl;intro y _
             calc (2:ℝ)^n*(u x*v y*f (x+y))=u x*v y*((2:ℝ)^n*f (x+y)) := by ring
                  _ = _ := by rw [←inversion,mul_sum];apply sum_congr rfl;intro r _;rw [phase_add];ring
       _ = _ := by
             calc _ = ∑ x,∑ r,∑ y,fourier f r*(u x*phase r x)*(v y*phase r y) :=
                        sum_congr rfl (fun x _ => sum_comm)
                  _ = _ := by
                    rw [sum_comm];apply sum_congr rfl;intro r _
                    simp_rw [←mul_sum]
                    rw [←sum_mul,←mul_sum];rfl

theorem rectangle_bound {n : ℕ} (f u v : Cube n→ℝ) {B : ℝ} (hb : 0≤B)
    (bound : ∀ r, |fourier f r|≤B) (uu : ∀ x, |u x|≤1) (vv : ∀ x, |v x|≤1) :
    |∑ x,∑ y,u x*v y*f (x+y)|≤B*(2:ℝ)^n := by
  have e (g : Cube n→ℝ) (gg : ∀ x, |g x|≤1) : (∑ r,(fourier g r)^2)≤(2:ℝ)^n*(2:ℝ)^n := by
    rw [energy]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc _ ≤ ∑ _x : Cube n,(1:ℝ) := sum_le_sum fun x _ => by
                 have h := abs_le.mp (gg x);nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (by linarith only [h.1] : 0≤1+g x)]
         _ = _ := by simp [Cube]
  have term (r : Cube n) : |fourier f r*fourier u r*fourier v r|≤
      B*((fourier u r)^2+(fourier v r)^2)/2 := by
    simp only [abs_mul]
    have h := mul_le_mul_of_nonneg_right (bound r) (mul_nonneg (abs_nonneg (fourier u r)) (abs_nonneg (fourier v r)))
    have w := sq_nonneg (|fourier u r| - |fourier v r|)
    rw [sub_sq,sq_abs,sq_abs] at w
    nlinarith only [h,mul_le_mul_of_nonneg_left (show 2*|fourier u r| *|fourier v r|≤(fourier u r)^2+(fourier v r)^2 by linarith only [w]) hb]
  have agg : |∑ r,fourier f r*fourier u r*fourier v r|≤∑ r,B*((fourier u r)^2+(fourier v r)^2)/2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => term r)
  rw [←pair_expansion,abs_mul,abs_of_pos (show (0:ℝ)<2^n by positivity),←sum_div,←mul_sum,sum_add_distrib] at agg
  have es := add_le_add (e u uu) (e v vv)
  have ctl := mul_le_mul_of_nonneg_left es hb
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^n) _ (by positivity : (0:ℝ)<2^n)
  linarith only [agg,ctl]

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.energy
#print axioms Green51PoissonCayleyMixing.pair_expansion
#print axioms Green51PoissonCayleyMixing.rectangle_bound
