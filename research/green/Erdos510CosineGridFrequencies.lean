import Erdos510FiniteWordQuadrature

/-! The real cosine sum on a common rational grid, and the exact integer
signed-word counts that recover its power moments without modular wraparound. -/

open Finset ZMod

namespace Erdos510CosineGridFrequencies

variable {ι : Type*} [Fintype ι]

def signed (a : ι → ℕ) (u : ι × Bool) : ℤ :=
  if u.2 then (a u.1 : ℤ) else -(a u.1 : ℤ)

noncomputable def words (a : ι → ℕ) (w : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ v : Fin m → ι × Bool, if (∑ i,signed a (v i))=0 then ∏ i,w (v i).1 else 0

noncomputable def wave (a : ι → ℕ) (w : ι → ℝ) (θ : ℝ) : ℝ :=
  ∑ i,w i * Real.cos (a i * θ)

noncomputable def angle {N : ℕ} (t : ZMod N) : ℝ := 2*Real.pi*t.val/N

theorem phase {N : ℕ} [NeZero N] (t : ZMod N) (a : ℤ) :
    stdAddChar ((a : ZMod N)*t)=Complex.exp (((a:ℂ)*(angle t:ℂ))*Complex.I) := by
  have cast : ((a*(t.val:ℤ):ℤ):ZMod N)=(a:ZMod N)*t := by
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← cast,ZMod.stdAddChar_coe]
  congr 1
  unfold angle
  push_cast
  ring

theorem real_wave {N : ℕ} [NeZero N] (t : ZMod N) (a : ι → ℕ) (w : ι → ℝ) :
    ∑ u : ι × Bool,(w u.1:ℂ)*stdAddChar ((signed a u : ZMod N)*t) =
      ((2*wave a w (angle t) : ℝ):ℂ) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,phase,signed,Bool.false_eq_true,if_false,if_true,Int.cast_natCast,Int.cast_neg]
  unfold wave
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show ((2:ℂ) * ((w i:ℂ)*Complex.cos ((a i:ℂ)*(angle t:ℂ)))) =
      (w i:ℂ)*(2*Complex.cos ((a i:ℂ)*(angle t:ℂ))) by ring,Complex.two_cos]
  simp only [neg_mul]
  ring

omit [Fintype ι] in
theorem no_alias {M m N : ℕ} (a : ι → ℕ) (bound : ∀ i,a i ≤ M) (size : m*M<N)
    (v : Fin m → ι × Bool) :
    (∑ j,(signed a (v j):ZMod N))=0 ↔ (∑ j,signed a (v j))=0 := by
  have term (j : Fin m) : |signed a (v j)| ≤ (M:ℤ) := by
    unfold signed
    split <;> simp [abs_of_nonneg] <;> exact_mod_cast bound _
  have bound' : |∑ j,signed a (v j)| < (N:ℤ) := calc
    _ ≤ ∑ j,|signed a (v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m,(M:ℤ) := sum_le_sum (fun j _ => term j)
    _ = (m:ℤ)*M := by simp
    _ < (N:ℤ) := by exact_mod_cast size
  rw [← Int.cast_sum,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro dvd
    by_contra nonzero
    have ad : (N:ℤ) ∣ |∑ j,signed a (v j)| := by
      rcases le_total 0 (∑ j,signed a (v j)) with e|e
      · simpa only [abs_of_nonneg e] using dvd
      · simpa only [abs_of_nonpos e,dvd_neg] using dvd
    have h := Int.le_of_dvd (abs_pos.mpr nonzero) ad
    omega
  · rintro eq
    rw [eq]
    exact dvd_zero _

theorem grid_moment {M N : ℕ} [NeZero N] (a : ι → ℕ) (w : ι → ℝ) (m : ℕ)
    (bound : ∀ i,a i ≤ M) (size : m*M<N) :
    ∑ t : ZMod N,(2*wave a w (angle t))^m = (N:ℝ)*words a w m := by
  have h := Erdos510FiniteWordQuadrature.quadrature (N:=N)
    (fun u => (signed a u:ZMod N)) (fun u : ι × Bool => (w u.1:ℂ)) m
  simp_rw [real_wave] at h
  unfold Erdos510FiniteWordQuadrature.coefficient at h
  simp_rw [no_alias a bound size] at h
  apply Complex.ofReal_injective
  push_cast
  unfold words
  push_cast
  simpa only [apply_ite,Complex.ofReal_zero,Complex.ofReal_prod,Complex.ofReal_mul,Complex.ofReal_ofNat] using h

end Erdos510CosineGridFrequencies
