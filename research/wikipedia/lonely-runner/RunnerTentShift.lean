import RunnerTentEnergy
import RunnerProductSquares

/-! Multiplication by the chord factor differentiates the alternating tent coefficients. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

theorem tent_outside (M : ℕ) {j : ℤ} (hj : j≤0 ∨ 2*(M:ℤ)≤j) : alternatingTent M j=0 := by
  unfold alternatingTent tent
  have hm : 0≤(M:ℤ) := Nat.cast_nonneg _
  rcases hj with hl|hr
  · rw [abs_of_nonpos (by omega),max_eq_left (by omega)]
    simp
  · rw [abs_of_nonneg (by omega),max_eq_left (by omega)]
    simp

theorem chord_shift (M : ℕ) (v : ℤ) (t : Circle) :
    (1+fourier v t)*poly (tentRange M) (alternatingTent M) v t =
      poly (tentRange M) (fun j => alternatingTent M j+alternatingTent M (j-1)) v t := by
  classical
  let J := tentRange M
  let c := alternatingTent M
  have shift : (∑ j∈J,(c j:ℂ)*fourier ((j+1)*v) t) =
      ∑ j∈J,(c (j-1):ℂ)*fourier (j*v) t := by
    apply sum_bij_ne_zero (fun j _ _ => j+1)
    · intro j hj hh
      obtain ⟨hl,hr⟩ := mem_Icc.mp hj
      have hn : j≠2*(M:ℤ) := by
        rintro rfl
        exact hh (by simp [c,tent_outside M (Or.inr (le_refl _))])
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intros
      omega
    · intro j hj hh
      obtain ⟨hl,hr⟩ := mem_Icc.mp hj
      have hp : j≠0 := by
        rintro rfl
        exact hh (by simp [c,tent_outside M (j:=(-1:ℤ)) (Or.inl (by decide))])
      exact ⟨j-1,mem_Icc.mpr ⟨by omega,by omega⟩,by simpa using hh,by omega⟩
    · intro j _ _
      simp
  change (1+fourier v t)*(∑ j∈J,(c j:ℂ)*fourier (j*v) t)=
    ∑ j∈J,((c j+c (j-1):ℝ):ℂ)*fourier (j*v) t
  simp only [Complex.ofReal_add,add_mul,sum_add_distrib,one_mul,mul_sum]
  congr 1
  refine Eq.trans (sum_congr rfl fun j _ => ?_) shift
  rw [add_mul,one_mul,fourier_add]
  ring

theorem chord_energy (M : ℕ) :
    (∑ j∈tentRange M,(alternatingTent M j+alternatingTent M (j-1))^2) ≤ 2*(M:ℝ)+1 := by
  calc
    _ ≤ ∑ _j∈tentRange M,(1:ℝ) := sum_le_sum fun j _ => difference_sq M j
    _ = _ := by
      simp only [tentRange,sum_const,nsmul_eq_mul,mul_one,Int.card_Icc,sub_zero]
      exact_mod_cast Int.toNat_of_nonneg (show (0:ℤ)≤2*(M:ℤ)+1 by positivity)

#print axioms LonelyRunnerConjecture.HalfScale.chord_shift
#print axioms LonelyRunnerConjecture.HalfScale.chord_energy

end LonelyRunnerConjecture.HalfScale
