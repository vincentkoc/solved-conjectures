import Erdos510CosineGridFrequencies
import Erdos510OneSidedOddMoments

/-! A finite inequality for the negative depth of a cosine polynomial and
its integer signed relation counts. -/

open Finset Erdos510CosineGridFrequencies Erdos510OneSidedOddMoments

namespace Erdos510GridMomentCertificate

variable {ι : Type*} [Fintype ι]

theorem first (a : ι → ℕ) (pos : ∀ i,0<a i) (w : ι → ℝ) : words a w 1=0 := by
  unfold words
  apply sum_eq_zero
  intro v _
  have ne : signed a (v 0)≠0 := by
    unfold signed
    split <;> have h := pos (v 0).1 <;> omega
  simp [ne]

theorem normalized {M N : ℕ} [NeZero N] (a : ι → ℕ) (w : ι → ℝ) (m : ℕ)
    (bound : ∀ i,a i ≤ M) (size : m*M<N) :
    moment (univ : Finset (ZMod N)) (fun _ => (N:ℝ)⁻¹)
      (fun t => 2*wave a w (angle t)) m=words a w m := by
  unfold moment
  rw [← mul_sum,grid_moment a w m bound size]
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem finite_bound {M N : ℕ} [NeZero N] (a : ι → ℕ) (w : ι → ℝ)
    (pos : ∀ i,0<a i) (bound : ∀ i,a i ≤ M) (r : ℕ) (large : (2*r+1)*M<N)
    (b : ℝ) (hb : 0≤b) (support : ∀ t : ZMod N, -b ≤ 2*wave a w (angle t)) :
    b*words a w (2*r) ≤ b^(2*r+1)+words a w (2*r+1) := by
  have small (m : ℕ) (h : m ≤ 2*r+1) : m*M<N := (Nat.mul_le_mul_right M h).trans_lt large
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have mass : (∑ _t : ZMod N,(N:ℝ)⁻¹)=1 := by simp [hn]
  have center := normalized (N:=N) a w 1 bound (small _ (by omega))
  rw [first a pos w] at center
  simp only [moment,pow_one] at center
  have h := one_sided (univ : Finset (ZMod N)) (fun _ => (N:ℝ)⁻¹) (fun t => 2*wave a w (angle t))
    (fun _ _ => by positivity) mass center b hb (fun t _ => support t) r
  rwa [normalized a w (2*r) bound (small _ (by omega)),normalized a w (2*r+1) bound large] at h

theorem global_bound (a : ι → ℕ) (w : ι → ℝ) (pos : ∀ i,0<a i) (r : ℕ)
    (b : ℝ) (hb : 0≤b) (support : ∀ θ : ℝ,-b ≤ 2*wave a w θ) :
    b*words a w (2*r) ≤ b^(2*r+1)+words a w (2*r+1) := by
  let M := ∑ i,a i
  let N := (2*r+1)*M+1
  let _ : NeZero N := ⟨by dsimp [N]; omega⟩
  exact finite_bound (M:=M) (N:=N) a w pos (fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    r (Nat.lt_succ_self _) b hb (fun t => support (angle t))

end Erdos510GridMomentCertificate
