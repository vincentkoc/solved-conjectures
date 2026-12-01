import CunninghamJonesEvenTraceFamily
import CunninghamJonesRungeTraceSize
import CunninghamJonesRungeConjugate

/-! The integral square-root approximation has a uniformly small real part at every late root. -/
namespace CunninghamChain.JonesEvenTrace
open Polynomial Finset JonesRunge JonesQuadraticTrace
noncomputable section

theorem small_real_part (k : ℕ) {w E : ℂ} {m r D L N : ℝ}
    (nonnegative : 0 ≤ m) (radius : 1 ≤ r)
    (height : r^(2*(k+1)) ≤ 2*m) (error : ‖E‖ ≤ L*r^k)
    (residual_eq : E=w^2+((D^2*m:ℝ):ℂ)) (large : 2*N^2*L^2 < D^2*r^2) :
    |2*w.re| * N < 1 := by
  by_contra! big
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤ 1) big 2
  rw [one_pow,mul_pow,sq_abs] at hb
  have sq := square_error w (D^2*m)
  rw [←residual_eq] at sq
  have err2 := pow_le_pow_left₀ (norm_nonneg _) error 2
  have low:=mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg D) nonnegative)
  have high:=mul_le_mul_of_nonneg_left (sq.trans err2) (sq_nonneg N)
  have bad:=mul_lt_mul_of_pos_right large (show 0 < (r^k)^2 by positivity)
  rw [show 2*(k+1)=k*2+2 by omega,pow_add,pow_mul] at height
  have h:=mul_le_mul_of_nonneg_left height (sq_nonneg D)
  nlinarith only [low,high,bad,h]

def analyticBound (q : ℕ) : ℕ :=
  let n:=2*q
  let L:=lengthBound (coefficients (residual q))
  n*(1+2*n^2*L^2)^q

theorem root_equations {m n : ℕ} {z : ℂ} (root : (shifted n (m:ℂ)).IsRoot z) :
    (m:ℂ)+z*value z (List.replicate n 1)=0 ∧
    z^(n+1)=(m:ℂ)-((m:ℂ)-1)*z := by
  let f:=Int.castRingHom ℂ
  have phys : ((jonesSumPolynomial m n).map f).IsRoot z := by
    change ((shifted n (m:ℤ)).map f).IsRoot z
    simpa only [shifted_map,f,Int.coe_castRingHom,Int.cast_natCast] using root
  have rv:=root
  rw [IsRoot.def,shifted,eval_add,eval_C,eval_finsetSum] at rv
  simp only [eval_pow,eval_X] at rv
  constructor
  · simpa only [ones_value,mul_sum,←pow_succ'] using rv
  · have h:=congrArg (Polynomial.eval z) (jones_geometric_map f m n)
    change ((jonesSumPolynomial m n).map f).eval z=0 at phys
    simp only [eval_mul,eval_sub,eval_one,eval_add,eval_C,eval_pow,eval_X,phys,mul_zero] at h
    change 0=z^(n+1)+((m:ℂ)-1)*z-m at h
    linear_combination -h

theorem root_radius {m n : ℕ} {z : ℂ} (large : n < m) (root : (shifted n (m:ℂ)).IsRoot z) :
    1 ≤ ‖z‖ := by
  by_contra! small
  rw [IsRoot.def,shifted,eval_add,eval_C,eval_finsetSum] at root
  simp only [eval_pow,eval_X] at root
  have eq : ∑ i ∈ range n,z^(i+1)=-(m:ℂ) := by linear_combination root
  have h : ‖∑ i ∈ range n,z^(i+1)‖ ≤ ∑ _i ∈ range n,(1:ℝ) := by
    apply norm_sum_le_of_le
    intro i _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) small.le
  rw [eq,norm_neg,Complex.norm_natCast] at h
  have hn : (m:ℝ) ≤ n := by simpa using h
  exact (not_le.mpr large) (by exact_mod_cast hn)

theorem late_real_part {k m : ℕ} {z : ℂ} (large : analyticBound (k+1) < m)
    (root : (shifted (2*(k+1)) (m:ℂ)).IsRoot z) :
    |2*(atValue (truncation (k+1)) z).re| * (2*(k+1):ℕ) < 1 := by
  let n:=2*(k+1)
  let L:=lengthBound (coefficients (residual (k+1)))
  let B:=1+2*n^2*L^2
  change n*B^(k+1) < m at large
  have Bpos : 0 < B := by dsimp [B];omega
  have step : n < m := (Nat.le_mul_of_pos_right n (Nat.pow_pos Bpos)).trans_lt large
  have rad:=root_radius step root
  obtain ⟨rv,aff⟩:=root_equations root
  have hsize:=size_bounds (2*k+1) (show 2≤ m by dsimp [n] at step;omega) rad
  rw [show 2*k+1+1=2*(k+1) by omega] at hsize
  obtain ⟨lo,up⟩:=hsize rv aff
  have big : (B:ℝ) < ‖z‖^2 := by
    by_contra! bad
    have h:=pow_le_pow_left₀ (sq_nonneg ‖z‖) bad (k+1)
    rw [←pow_mul] at h
    have : (m:ℝ) ≤ (n:ℝ)*B^(k+1) := up.trans (mul_le_mul_of_nonneg_left h (by positivity))
    exact (not_le.mpr large) (by exact_mod_cast this)
  let D:=scale (k+1)
  have Dpos : (1:ℝ) ≤ (D:ℝ) := by exact_mod_cast scale_pos (k+1)
  have hB : (2:ℝ)*(n:ℝ)^2*(L:ℝ)^2 < (D:ℝ)^2*‖z‖^2 := by
    have bh : (B:ℝ)=1+2*(n:ℝ)^2*(L:ℝ)^2 := by simp [B]
    rw [bh] at big
    exact (by linarith : (2:ℝ)*n^2*L^2 < ‖z‖^2).trans_le
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ Dpos))
  have residual_eq : atValue (residual (k+1)) z =
      (atValue (truncation (k+1)) z)^2+(((D:ℝ)^2*(m:ℝ):ℝ):ℂ) := by
    rw [ones_value] at rv
    change atValue (truncation (k+1)^2-C (scale (k+1)^2)*(X*∑ i ∈ range (2*(k+1)),X^i)) z = _
    simp only [atValue,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,eval₂_finsetSum,
      Int.coe_castRingHom,Int.cast_pow,D,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_intCast,
      Complex.ofReal_natCast]
    linear_combination -((scale (k+1):ℂ)^2)*rv
  exact small_real_part k (by positivity) rad lo (residual_bound k rad) residual_eq hB

#print axioms late_real_part
end
end CunninghamChain.JonesEvenTrace
