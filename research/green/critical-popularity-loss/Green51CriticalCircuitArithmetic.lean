import Mathlib

/-! # Codimension and density estimates at the strict representation threshold -/

open scoped Pointwise

open Real
namespace Green51SharpLoss

theorem rank_shortage {n g N P a ε : ℝ} (npos : 0<n) (gpos : 0<g) (vol : 0<N)
    (rank : g≤n+1) (eps : 0≤ε) (density : N-2*a≤2*ε*N) (rare : 2*n*P≤g*N)
    (law : (N-2*P)*(2*(g-1)+5*sqrt (2*g+1))≤5*g*sqrt (2*g+1)*(N-2*a)) :
    n-g≤5*n*sqrt (2*n+3)*ε := by
  let w := sqrt (2*g+1)
  let v := sqrt (2*n+3)
  have one : (1:ℝ)≤w := by dsimp [w];apply (le_sqrt (by norm_num) (by linarith)).2;linarith
  have upper : w≤v := sqrt_le_sqrt (by linarith)
  have w0 : 0≤w := sqrt_nonneg _
  have wv : 0≤v := sqrt_nonneg _
  have weight : 2*g≤2*(g-1)+5*w := by linarith
  by_cases gap : g≤n
  · have lhs : (n-g)*N≤n*(N-2*P) := by linarith only [rare]
    have mid := mul_le_mul_of_nonneg_right lhs (show 0≤2*(g-1)+5*w by linarith)
    have step := mul_le_mul_of_nonneg_left weight (mul_nonneg (sub_nonneg.mpr gap) vol.le)
    have hi := mul_le_mul_of_nonneg_left density (show 0≤5*g*w by positivity)
    change (N-2*P)*(2*(g-1)+5*w)≤5*g*w*(N-2*a) at law
    have eq : (n-g)*(2*g*N)≤(5*n*w*ε)*(2*g*N) := by
      nlinarith only [mid,step,mul_le_mul_of_nonneg_left (law.trans hi) npos.le]
    apply (le_of_mul_le_mul_right eq (by positivity : 0<2*g*N)).trans
    nlinarith only [mul_le_mul_of_nonneg_right upper (mul_nonneg npos.le eps)]
  · change n-g≤5*n*v*ε
    have := mul_nonneg (mul_nonneg (show 0≤5*n by positivity) wv) eps
    linarith

theorem address_room {n g Q N L ε : ℝ} (big : 9≤n) (rank : g≤n+1) (g0 : 0≤g) (q0 : 0≤Q) (vol : 0<N)
    (thin : 8*n*ε≤1) (err : n*L≤(1+2*n*ε)*N) (capacity : 5*N≤(3*g+2*Q)*L) :
    n≤4*Q := by
  have hi : 1+2*n*ε≤5/4 := by linarith
  have le := err.trans (mul_le_mul_of_nonneg_right hi vol.le)
  have eq : (4*n)*N≤(3*g+2*Q)*N := by
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0≤3*g+2*Q by positivity),
      mul_le_mul_of_nonneg_left capacity (show 0≤n by linarith)]
  have r := le_of_mul_le_mul_right eq vol
  linarith

end Green51SharpLoss

#print axioms Green51SharpLoss.rank_shortage
#print axioms Green51SharpLoss.address_room
