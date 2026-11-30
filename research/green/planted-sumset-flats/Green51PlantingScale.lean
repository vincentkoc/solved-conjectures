import Green51SliceFlatParameters

/-! # Square-root insertion budgets at the logarithmic flat threshold -/

open scoped Pointwise

open Green51RectangularGraphFlats Green51UniformSliceFlatLaw
namespace Green51PlantedSumsetFlats

def plant_dim (n : ℕ) := slice_cut n+2
def safe_insertions (k : ℕ) := 2^(k/2)/16

theorem budget_square (k : ℕ) : 256*(safe_insertions k)^2 ≤ 2^k := by
  have cap : 16*safe_insertions k ≤ 2^(k/2) := Nat.mul_div_le ..
  have sq := Nat.pow_le_pow_left cap 2
  calc _ = (16*safe_insertions k)^2 := by ring
       _ ≤ _ := sq
       _ ≤ _ := by rw [←pow_mul];apply Nat.pow_le_pow_right (by decide);omega

theorem planting_parameters (n m : ℕ) (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n) :
    let k := plant_dim n
    let u := safe_insertions k
    let r := 8*(slice_cut n+1)
    let g := n*(k+3)+m+3
    let h := m/2
    k+2<n ∧ 2*(k+1)+1+h ≤ m ∧ g+n ≤ h*r ∧ 32*(g+(u*(r+u)+r^3))+1 ≤ 2^k := by
  let d := slice_cut n
  let k := d+2
  let r := 8*(d+1)
  let P := r^3+1
  let u := safe_insertions k
  let g := n*(k+3)+m+3
  let G := n*(d+3+d/8)+m+3
  obtain ⟨far,small,steps,fill,entropy⟩ := slice_parameters n m large span lower
  change G+n ≤ m/2*r at steps
  change P+(2^d-P)=2^d at fill
  change 16*(G+d*P) ≤ 2^d-P at entropy
  have lg : 40 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) large
  have dbig : 40 ≤ d := by dsimp [d,slice_cut,block_dim,Green51SparseFlatMatchings.cut_dim];omega
  have ds := (row_parameters n m large span lower).1
  change 8*block_dim n+12 ≤ m at ds
  have dim : d=block_dim n+1 := rfl
  have ge : g ≤ G := by
    dsimp [g,G,k]
    have j : d+2+3 ≤ d+3+d/8 := by omega
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left n j) m) 3
  have ub := budget_square k
  have power : 2^k=4*2^d := by dsimp [k]; rw [pow_add];ring
  have patch : u*r ≤ u^2+r^2 := by
    rcases le_total u r with le|le
    · nlinarith only [Nat.mul_le_mul_right r le,Nat.zero_le (u^2)]
    · nlinarith only [Nat.mul_le_mul_left u le,Nat.zero_le (r^2)]
  have rp : r^2 ≤ r^3 := by
    have rpos : 1 ≤ r := by dsimp [r];omega
    nlinarith only [Nat.mul_le_mul_left (r^2) rpos]
  have dp : r^3+r^2 ≤ d*P := by dsimp [P]; nlinarith only [Nat.mul_le_mul_right (r^3+1) dbig,rp]
  change k+2<n ∧ 2*(k+1)+1+m/2 ≤ m ∧ g+n ≤ m/2*r ∧ 32*(g+(u*(r+u)+r^3))+1 ≤ 2^k
  refine ⟨by dsimp [k];omega,by dsimp [k];omega,by omega,?_⟩
  change 256*u^2 ≤ 2^k at ub
  nlinarith only [fill,entropy,ge,ub,power,patch,dp,show 1≤2^d from Nat.one_le_pow d 2 (by decide),Nat.sub_le (2^d) P]

theorem coupon_loss {g l b : ℕ} (room : 32*(g+l) ≤ b) :
    (2:ℝ)^g*(2^l*(31/32:ℝ)^b) ≤ 1 := by
  have e : (31/32:ℝ)^b ≤ (1/2:ℝ)^(g+l) := calc
    _ ≤ (31/32:ℝ)^(32*(g+l)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) room
    _ = ((31/32:ℝ)^32)^(g+l) := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc _ ≤ 2^g*(2^l*(1/2:ℝ)^(g+l)) := by gcongr
       _ = 1 := by rw [←mul_assoc,←pow_add,←mul_pow];norm_num

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.plant_dim
#print axioms Green51PlantedSumsetFlats.safe_insertions
#print axioms Green51PlantedSumsetFlats.budget_square
#print axioms Green51PlantedSumsetFlats.planting_parameters
#print axioms Green51PlantedSumsetFlats.coupon_loss
