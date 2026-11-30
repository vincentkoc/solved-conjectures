import Green51SparseFlatEntropy

/-! # The entropy budget for fixed-dimensional affine targets -/

open scoped Pointwise

open Green51SparseFlatMatchings
namespace Green51RectangularGraphFlats

def block_dim (n : ℕ) := cut_dim n+7

theorem poly_budget {j : ℕ} (big : 40≤j) :
    (16*(j+1)+1)*(2048*(j+3)^3+1)≤2^j := by
  induction j, big using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih,hj,Nat.mul_le_mul_right (j^3) hj,Nat.mul_le_mul_right (j^2) hj,Nat.mul_le_mul_right j hj]

theorem scale_budget {L : ℕ} (big : 40≤L) : 64*L+600≤2^L := by
  induction L, big using Nat.le_induction with
  | base => decide
  | succ L h ih => rw [pow_succ 2 L];omega

theorem row_parameters (n m : ℕ) (large : 2^40≤n) (span : n≤2*m+1) (lower : m≤n) :
    let k := block_dim n
    let u := 2^k
    let r := 8*(k+2)
    let P := 4*r^3+1
    let t := u-P
    let h := m/2
    let g := n*(k+1)+m+3
    8*k+12≤ m ∧ 2*k+1+h≤ m ∧ (m+1)+2*(2*k+1)+h≤2*m ∧
      g+(m+1)≤h*r ∧ P+t=u ∧ 16*(g+k*P)≤t := by
  let L := Nat.log 2 n
  let J := Nat.log 2 (L+1)
  let j := L+J+13
  let k := j+1
  let r := 8*(k+2)
  let P := 4*r^3+1
  let g := n*(k+1)+m+3
  have Lbig : 40≤L := Nat.le_log_of_pow_le (by decide) large
  have JL : J≤L := by have z := Nat.log_lt_self 2 (by omega : L+1≠0);dsimp [J];omega
  have cap := (scale_budget Lbig).trans (Nat.pow_log_le_self 2 (show n≠0 by omega))
  have small : 8*k+12≤ m := by dsimp [k,j] at *;omega
  have first : g+(m+1)≤ m/2*r := by
    dsimp only [g,r]
    have e : m≤2*(m/2)+1 := by omega
    nlinarith only [Nat.mul_le_mul_right (k+1) span,Nat.mul_le_mul_right (k+2) e,small,e,
      Nat.zero_le (m*k)]
  have pol : (16*k+1)*P≤2^j := by
    have b := poly_budget (j:=j) (by dsimp [j];omega)
    dsimp only [P,r,k]
    convert b using 1 <;> ring
  have dp : n+1≤2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lp : L+1≤2^(J+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have width : k+1≤2*L+15 := by dsimp [k,j];omega
  have ent : 16*g≤2^j := calc
    _ ≤ 2048*(n+1)*(L+1) := by
      dsimp [g]; nlinarith only [Nat.mul_le_mul_left n width,lower,Nat.zero_le (n*L),Nat.zero_le L]
    _ ≤ 2048*2^(L+1)*2^(J+1) := by gcongr
    _ = 2^j := by dsimp [j];simp only [pow_add];ring
  change 8*k+12≤ m ∧ 2*k+1+m/2≤ m ∧ m+1+2*(2*k+1)+m/2≤2*m ∧
    g+(m+1)≤ m/2*r ∧ P+(2^k-P)=2^k ∧ 16*(g+k*P)≤2^k-P
  have two : 2^k=2^j*2 := pow_succ 2 j
  have room : P+16*(g+k*P)≤2^k := by nlinarith only [ent,pol,two]
  omega

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.block_dim
#print axioms Green51RectangularGraphFlats.poly_budget
#print axioms Green51RectangularGraphFlats.scale_budget
#print axioms Green51RectangularGraphFlats.row_parameters
