import Green51UnbalancedFlatEntropy
import Green51RectangularPowerBounds
import Green51SparseCouponEntropy

/-! # Parameters for conditioning and the union over all affine flats -/

open scoped Pointwise

open Green51RectangularGraphFlats
namespace Green51UniformSliceFlatLaw

def slice_cut (n : ℕ) := block_dim n+1

theorem slice_parameters (n m : ℕ) (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n) :
    let k := slice_cut n
    let r := 8*(k+1)
    let P := r^3+1
    let t := 2^k-P
    let g := n*(k+3+k/8)+m+3
    let h := m/2
    k+2<n ∧ 2*(k+1)+1+h ≤ m ∧ g+n ≤ h*r ∧ P+t=2^k ∧ 16*(g+k*P) ≤ t := by
  let k := block_dim n
  let r := 8*(k+2)
  let P := r^3+1
  let qcap := 4*r^3+1
  let g := n*(k+4+(k+1)/8)+m+3
  obtain ⟨small,_,_,_,fill,entropy⟩ := row_parameters n m large span lower
  change 8*k+12 ≤ m at small
  change qcap+(2^k-qcap)=2^k at fill
  change 16*(n*(k+1)+m+3+k*qcap) ≤ 2^k-qcap at entropy
  have kbig : 5 ≤ k := by dsimp [k,block_dim];omega
  have cmp : g+n ≤ m/2*r := by
    have half : m ≤ 2*(m/2)+1 := by omega
    dsimp [g,r]
    nlinarith only [Nat.mul_le_mul_right (k+5+(k+1)/8) span,Nat.mul_le_mul_right (k+2) half,
      Nat.mul_le_mul_left m (show 2*((k+1)/8)+3 ≤ k by omega), Nat.mul_le_mul_left m kbig,small,kbig,half,show (k+1)/8 ≤ k by omega]
  have pQ : P ≤ qcap := by dsimp [P,qcap];omega
  have pol : (k+1)*P ≤ 2*(k*qcap) := by
    nlinarith only [Nat.mul_le_mul_left (k+1) pQ, Nat.mul_le_mul_right qcap kbig]
  have gp : g ≤ 2*(n*(k+1)+m+3) := by dsimp [g];nlinarith only [Nat.mul_le_mul_left n (show (k+1)/8+2 ≤ k by omega)]
  have spare : P+16*(g+(k+1)*P) ≤ 2^(k+1) := by rw [pow_succ];omega
  change k+1+2<n ∧ 2*(k+1+1)+1+m/2 ≤ m ∧ g+n ≤ m/2*r ∧
    P+(2^(k+1)-P)=2^(k+1) ∧ 16*(g+(k+1)*P) ≤ 2^(k+1)-P
  omega

theorem cell_power_bounds {n m k h r g : ℕ} {q S : ℝ} (sp : 0 ≤ S) (qp : 0 ≤ q)
    (card : q*S ≤ 2*((2:ℝ)^m)^2) (qs : q ≤ (2:ℝ)^n) (hs : S ≤ (2:ℝ)^(k+1))
    (small : 2*(k+1)+1+h ≤ m) (steps : g+n ≤ h*r) :
    (2:ℝ)^g*(q*(S/(2:ℝ)^m)^r) ≤ 1 ∧ (2:ℝ)^g*(q*(S/(2:ℝ)^m)^3)^r ≤ 1 := by
  let a := S/(2:ℝ)^m
  have ap : 0 ≤ a := div_nonneg sp (by positivity)
  have first : (2:ℝ)^h*a ≤ 1 := by
    dsimp [a]
    rw [←mul_div_assoc,div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by rw [←pow_add];apply exp_le;omega)
  have second : (2:ℝ)^h*(q*a^3) ≤ 1 := by
    dsimp only [a]
    rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_le_one (by positivity)]
    calc _ = (q*S)*(2^h*S^2) := by ring
         _ ≤ (2*((2:ℝ)^m)^2)*(2^h*((2:ℝ)^(k+1))^2) := by gcongr
         _ ≤ ((2:ℝ)^m)^3 := by
           have z : (2:ℝ)^((k+1)*2+h+1) ≤ 2^m := exp_le (by omega)
           rw [pow_succ,pow_add,pow_mul] at z
           nlinarith only [mul_le_mul_of_nonneg_left z (sq_nonneg ((2:ℝ)^m))]
  have one := pow_le_pow_left₀ (mul_nonneg (by positivity) ap) first r
  have two := pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg qp (pow_nonneg ap _))) second r
  rw [mul_pow,one_pow,←pow_mul] at one two
  have cap : (2:ℝ)^g*q ≤ 2^(h*r) :=
    (mul_le_mul_of_nonneg_left qs (by positivity)).trans (by rw [←pow_add];exact exp_le steps)
  exact ⟨by change _*(q*a^r) ≤ _;rw [←mul_assoc];exact (mul_le_mul_of_nonneg_right cap (pow_nonneg ap _)).trans one,
    (mul_le_mul_of_nonneg_right (exp_le (by omega : g ≤ h*r)) (pow_nonneg (mul_nonneg qp (pow_nonneg ap _)) _)).trans two⟩

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.slice_cut
#print axioms Green51UniformSliceFlatLaw.slice_parameters
#print axioms Green51UniformSliceFlatLaw.cell_power_bounds
