import Green50RandomImages

/-! # Finite parameter bounds for sparse images near the square-root size -/

open scoped Pointwise

open Finset
namespace Green51BirthdayFlatBound

def flat_cutoff (Q n : ℕ) := 2*(Nat.log 2 (2*(Q*n)+1)+1)
def density_bits (Q k : ℕ) := k+8+(k+1)/Q

theorem cutoff_power {N n : ℕ} (Q : ℕ) (small : N≤n) : (2*(Q*N)+1)^2<2^(flat_cutoff Q n) := by
  have low := Nat.lt_pow_succ_log_self (by decide : 1<2) (2*(Q*n)+1)
  have inc : 2*(Q*N)+1≤2*(Q*n)+1 := by gcongr
  have pow := Nat.pow_lt_pow_left (inc.trans_lt low) (by decide : 2≠0)
  simpa [flat_cutoff,←pow_mul,Nat.mul_comm 2] using pow

theorem flat_entropy {N m k Q : ℕ} (pos : 0<Q)
    (size : 2*m+density_bits Q k≤N) :
    1+N*(k+1)+(m+2)*(2*(Q*N))+k*(Q*N)<N*(Q*N) := by
  let t := Q*N
  let j := (k+1)/Q
  have hi : k+1<Q*(j+1) := by
    have usingMod := Nat.mod_lt (k+1) pos
    have eqn := Nat.mod_add_div (k+1) Q
    dsimp [j];nlinarith only [usingMod,eqn]
  have cost : N*(k+1)≤N*(Q*(j+1)) := Nat.mul_le_mul_left _ hi.le
  have total := Nat.mul_le_mul_right t size
  have np : 0<N := (show 0<2*m+density_bits Q k by unfold density_bits; positivity).trans_le size
  have tp : 0<t := Nat.mul_pos pos np
  change 1+N*(k+1)+(m+2)*(2*t)+k*t<N*t
  dsimp [density_bits] at total
  change (2*m+(k+8+j))*t≤N*t at total
  have capacity : N*(k+1)≤t*(j+1) := by simpa [t,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cost
  nlinarith only [capacity,total,tp]

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.flat_cutoff
#print axioms Green51BirthdayFlatBound.density_bits
#print axioms Green51BirthdayFlatBound.cutoff_power
#print axioms Green51BirthdayFlatBound.flat_entropy
