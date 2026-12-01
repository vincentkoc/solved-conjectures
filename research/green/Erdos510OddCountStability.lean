import Erdos510GridMomentCertificate
import Erdos510CosineVariance
import Erdos510VarianceOddMoment

/-! A shallow cosine minimum forces signed integer returns of every odd
length. The finite variance inequality is sharp among centered laws. -/

open Finset Erdos510CosineGridFrequencies Erdos510CosineVariance
  Erdos510GridMomentCertificate Erdos510OneSidedOddMoments

namespace Erdos510OddCountStability

variable {ι : Type*} [Fintype ι]

theorem variance_bound (a : ι → ℕ) (w : ι → ℝ) (pos : ∀ i,0<a i) (inj : Function.Injective a)
    (r : ℕ) (b : ℝ) (hb : 0<b) (supp : ∀ θ,-b ≤ 2*wave a w θ)
    {v : ℝ} (variance : 2*∑ i,(w i)^2=v) :
    b^2*(v/b)^(2*r+1) ≤ (v+b^2)*words a w (2*r+1)+v*b^(2*r+1) := by
  let M := ∑ i,a i
  let N := (2*r+3)*M+1
  let _ : NeZero N := ⟨by dsimp [N]; omega⟩
  have bd (i : ι) : a i≤M := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have large (j : ℕ) (hj : j≤2*r+3) : j*M<N :=
    (Nat.mul_le_mul_right M hj).trans_lt (Nat.lt_succ_self _)
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have center := normalized (N:=N) a w 1 bd (large 1 (by omega))
  simp only [first a pos w,moment,pow_one] at center
  have vgrid := normalized (N:=N) a w 2 bd (large 2 (by omega))
  rw [second a w pos inj,variance] at vgrid
  have h := Erdos510VarianceOddMoment.lower (univ : Finset (ZMod N)) (fun _ => (N:ℝ)⁻¹)
    (fun t => 2*wave a w (angle t)) (fun _ _ => by positivity) (by simp [hn]) center
    b hb (fun t _ => supp (angle t)) v vgrid r
  rwa [normalized a w (2*r+1) bd (large _ (by omega))] at h

theorem normalize {u t W : ℝ} (hu : 0<u) (ht : 0<t) (k : ℕ)
    (h : (u*t)^2*(t^2/(u*t))^(k+2) ≤ (t^2+(u*t)^2)*W+t^2*(u*t)^(k+2)) :
    t^(k+2) ≤ (1+u^2)*u^k*W+u^(2*k+2)*t^(k+2) := by
  rw [show t^2/(u*t)=t/u by field_simp] at h
  rw [div_pow,div_eq_mul_inv] at h
  have m := mul_le_mul_of_nonneg_left h (show 0≤u^k by positivity)
  have lhs : u^k*((u*t)^2*(t^(k+2)*(u^(k+2))⁻¹))=t^2*t^(k+2) := by
    rw [pow_add u k 2]
    field_simp
  rw [lhs] at m
  have rhs : u^k*((t^2+(u*t)^2)*W+t^2*(u*t)^(k+2)) =
      t^2*((1+u^2)*u^k*W+u^(2*k+2)*t^(k+2)) := by
    rw [mul_pow u t (k+2),show 2*k+2=k+(k+2) by omega,pow_add u k (k+2)]
    ring
  rw [rhs] at m
  exact le_of_mul_le_mul_left m (sq_pos_of_pos ht)

theorem shallow {u t W : ℝ} (hu : 0<u) (small : u≤1/2) (ht : 0<t) (hw : 0≤W) (k : ℕ)
    (h : (u*t)^2*(t^2/(u*t))^(k+2) ≤ (t^2+(u*t)^2)*W+t^2*(u*t)^(k+2)) :
    t^(k+2) ≤ 4*u^k*W := by
  have z := normalize hu ht k h
  have u1 : u≤1 := by linarith
  have e : u^(2*k+2) ≤ 1/2 := calc
    _ = u^(2*k+1)*u := pow_succ _ _
    _ ≤ 1*u := mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le u1) hu.le
    _ ≤ _ := by simpa using small
  have v : u^2≤1 := pow_le_one₀ hu.le u1
  nlinarith only [z,mul_le_mul_of_nonneg_right e (show 0≤t^(k+2) by positivity),
    mul_le_mul_of_nonneg_right v (show 0≤u^k*W by positivity)]

end Erdos510OddCountStability
