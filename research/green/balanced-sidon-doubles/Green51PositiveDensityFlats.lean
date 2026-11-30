import Green51DenseCubeCenters

/-! # Affine-flat lower bounds for arbitrary positive-density binary sets -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2

def loss (b r : ℕ) := (b+1)*2^r-1

theorem loss_succ (b r : ℕ) : loss b (r+1)=2*loss b r+1 := by
  have pos : 0<(b+1)*2^r := by positivity
  unfold loss
  rw [pow_succ,←Nat.mul_assoc]
  omega

theorem gain_step {P H T U : ℕ} (pos : 0<P) (base : P≤H*T) (step : T^2≤2*P*U) :
    P≤(2*H^2)*U := by
  apply Nat.le_of_mul_le_mul_left (a:=P) _ pos
  calc
    P*P ≤ H^2*T^2 := by simpa [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul base base
    _ ≤ H^2*(2*P*U) := Nat.mul_le_mul_left _ step
    _ = _ := by ring

theorem positive_centers {n b : ℕ} (D : Finset (Cube n)) (mass : 2^n≤2^b*D.card)
    (r : ℕ) (room : (b+1)*2^r+r≤n) :
    ∃ W : Submodule F (Cube n),finrank F W=r ∧ 2^n≤2^(loss b r)*(centers D W).card := by
  induction r with
  | zero =>
    refine ⟨⊥,finrank_bot F _,?_⟩
    simpa [loss,bottom_centers] using mass
  | succ r ih =>
    have prev : (b+1)*2^r+r≤n := by rw [pow_succ,←Nat.mul_assoc] at room;omega
    obtain ⟨W,rank,count⟩ := ih prev
    have fit : loss b r+(r+1)≤n := by
      have pos : 0<(b+1)*2^r := by positivity
      unfold loss
      omega
    have high : 2^(r+1)≤(centers D W).card := by
      have pow := (Nat.pow_le_pow_right (by decide : 0<2) fit).trans count
      rw [pow_add] at pow
      exact Nat.le_of_mul_le_mul_left pow (by positivity)
    obtain ⟨V,next,better⟩ := extend_centers D W (by rw [rank];simpa [pow_succ,Nat.mul_comm] using high)
    refine ⟨V,by omega,?_⟩
    have bound := gain_step (Nat.two_pow_pos n) count better
    rwa [loss_succ,pow_succ,Nat.mul_comm 2 (loss b r),pow_mul,Nat.mul_comm _ 2]

theorem forced_dimension {n b r : ℕ} (D : Finset (Cube n)) (mass : 2^n≤2^b*D.card)
    (room : (b+1)*2^r+r≤n) : r≤ maxCosetDim F (Cube n) (↑D:Set _) := by
  obtain ⟨W,rank,c⟩ := positive_centers D mass r room
  have nz : (centers D W).card≠0 := by intro h;rw [h,Nat.mul_zero] at c;exact (Nat.not_le_of_lt (Nat.two_pow_pos n)) c
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
  exact rank ▸ center_dimension hp

theorem sixteenth_dimension {n : ℕ} (hn : 16≤n) (D : Finset (Cube n)) (mass : 2^n≤16*D.card) :
    Nat.log 2 n-4≤ maxCosetDim F (Cube n) (↑D:Set _) := by
  let r := Nat.log 2 n-4
  have four : 4≤Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have eq : Nat.log 2 n=r+4 := by dsimp [r];omega
  have above := Nat.pow_log_le_self 2 (show n≠0 by omega)
  rw [eq,pow_add] at above
  have sr : r≤2^r := (Nat.lt_pow_self (by decide : 1<2)).le
  apply forced_dimension (b:=4) D (by simpa using mass)
  change 5*2^r+r≤n
  norm_num at above
  omega

end Green51SidonThinning

#print axioms Green51SidonThinning.loss
#print axioms Green51SidonThinning.loss_succ
#print axioms Green51SidonThinning.gain_step
#print axioms Green51SidonThinning.positive_centers
#print axioms Green51SidonThinning.forced_dimension
#print axioms Green51SidonThinning.sixteenth_dimension
