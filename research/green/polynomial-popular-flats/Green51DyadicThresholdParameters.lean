import Green51ThresholdPowerRoom

/-! # Cardinality estimates for dyadic representation levels -/

open scoped Pointwise

open Green51SparseFlatMatchings Green51RectangularGraphFlats
namespace Green51PolynomialPopularFlats

theorem threshold_parameters {n m j : ℕ} (large : 2^40≤n) (span : n≤2*m+1) (mn : m≤n)
    (jl : j≤Nat.log 2 n) (big : 4*Nat.log 2 (Nat.log 2 n+1)+50<j) :
    let k := upper_level n j
    let r := 8*(k+2)
    let g := n*(k+1)+m+2
    8*k+12≤ m ∧ g+(m+1)≤ m/2*r ∧ 4*r^2*(g+4*2^k)≤2^j*(2^k-1) := by
  let L := Nat.log 2 n
  let s := L+1
  let l := Nat.log 2 s
  let k := upper_level n j
  let r := 8*(k+2)
  let g := n*(k+1)+m+2
  change j≤L at jl
  change 4*l+50<j at big
  have lg : 40≤L := (Nat.le_log_iff_pow_le (by decide : 1<(2:ℕ)) (by omega : n≠0)).mpr large
  have nl : 2^L≤n := Nat.pow_log_le_self 2 (by omega)
  have v := (scale_budget lg).trans nl
  have small : l≤L+1 := Nat.log_le_self _ _
  have ks : k≤2*L+15 := by dsimp [k,upper_level];change Nat.log 2 n-j+5*l+64≤2*L+15;change L-j+5*l+64≤_;omega
  have thin : 8*k+12≤ m := by omega
  have kpos : 1≤k := by dsimp [k,upper_level];omega
  have mb : 4≤ m := by omega
  have mult : 3*m≤8*(m/2) := by omega
  have gexp : g+(m+1)≤ m/2*r := by
    dsimp only [g,r]
    have a := Nat.mul_le_mul_right (k+1) (show n≤3*m by omega)
    have b := Nat.mul_le_mul_right (k+2) mult
    nlinarith only [a,b,mb]
  have rb : r≤32*s := by dsimp [r,s];omega
  have gb : g≤8*n*s := by
    dsimp [g,s]
    have a := Nat.mul_le_mul_left n (show k+1≤6*(L+1) by omega)
    nlinarith only [a,mn,large,Nat.zero_le (n*L)]
  have two : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) kpos
  exact ⟨thin,gexp,scaled_room two rb gb (large_product jl) (threshold_square big)⟩

theorem lower_room {n m j : ℕ} (large : 2^40≤n) (span : n≤2*m+1)
    (fit : j+2*Nat.log 2 (Nat.log 2 n+1)+8≤Nat.log 2 n) :
    2*((j+2)*2^j)≤ m ∧ j< m := by
  let L := Nat.log 2 n
  let l := Nat.log 2 (L+1)
  change j+2*l+8≤L at fit
  have v : 2^L≤n := Nat.pow_log_le_self 2 (by omega)
  have y : L+1≤2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) (L+1)).le
  have jb : j+2≤2^(l+1) := by omega
  have b : (j+2)*2^j≤2^(l+1+j) := by rw [pow_add];exact Nat.mul_le_mul_right _ jb
  have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show l+1+j+3≤L by omega)
  rw [pow_add] at cap
  have one : 1≤2^j := Nat.one_le_pow _ _ (by decide)
  have base : j+2≤(j+2)*2^j := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (j+2) one
  constructor <;> omega

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.threshold_parameters
#print axioms Green51PolynomialPopularFlats.lower_room
