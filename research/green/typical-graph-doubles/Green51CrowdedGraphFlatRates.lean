import Green51RandomGraphFlatTails
import Green51RegularGraphCapacity
import Green51SidonFlatFamilies

/-! # Exponential exceptional fraction for balanced graph doubles -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings Green53BasisHoles
namespace Green51TypicalGraphDoubles
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem balanced_crowd (m k : ℕ) (small : 4*k≤ m) (one : 1≤ m) :
    let d := 2*m
    let b := 4*(k+3)
    8*2^m*2^(d*(k+1))*(2^d*(2^k)^b) ≤ (2^m)^b := by
  dsimp only
  rw [show 8=2^3 by decide]
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right k small,small,one,Nat.zero_le (m*k)]

theorem balanced_wedges (m k : ℕ) (small : 4*k≤ m) (one : 1≤ m) :
    let d := 2*m
    let b := 4*(k+3)
    8*2^m*2^(d*(k+1))*(2^d*(2^k)^2)^b ≤ (2^m)^(b*3) := by
  dsimp only
  rw [show 8=2^3 by decide]
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right k small,small,one,Nat.zero_le (m*k)]

theorem balanced_colors (m k h t : ℕ) (one : 1≤ m) (fill : h+t=2^k)
    (room : 3+m+(2*m)*(k+1)+k*h≤t) :
    8*2^m*2^((2*m)*(k+1))*((2^k).choose t*(2^(2*m-1))^t) ≤ (2^m)^(t*2) := by
  have hc : (2^k).choose t≤(2^k)^h := by
    rw [show t=2^k-h by omega,Nat.choose_symm (by omega)]
    exact Nat.choose_le_pow _ _
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)).trans ?_
  rw [show 8=2^3 by decide]
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hmul := congrArg (· *t) (show (2*m-1)+1=2*m by omega)
  nlinarith only [room,hmul]

theorem flat_tail (m : ℕ) (large : 2^28 ≤ 2*m) (e : Cube (2*m) ≃ Cube m × Cube m) :
    let k := cut_dim (2*m)+1
    2^m*(covered e (Green51SidonThinning.targets k univ)).card ≤ (2^m)^(2^m) := by
  classical
  let k := cut_dim (2*m)+1
  let U := Green51SidonThinning.targets k (univ:Finset (Cube (2*m)))
  let b := 4*(k+3)
  let h := 3*b^2+1
  let t := 2^k-h
  have c (i : ℕ) : Fintype.card (Cube i)=2^i := by simp [Cube,Fintype.card_pi]
  have one : 1≤ m := by norm_num at large;omega
  obtain ⟨small,fill,room⟩ := balanced_parameters m large
  change 4*k≤ m at small
  change h+t=2^k at fill
  change 3+m+(2*m)*(k+1)+k*h≤t at room
  have nU : U.card≤2^((2*m)*(k+1)) := Green51SidonThinning.target_count ..
  have tail := family_tail e U (2^k) b t (2^(2*m-1)) (2^m)
    (fun _ hz => (Green51SidonThinning.target_inside hz).1) (by dsimp [h] at fill;omega)
    (by rw [c];have eq : 2^(2*m)=2^(2*m-1)*2 := (congrArg (fun i : ℕ => 2^i) (show 2*m=(2*m-1)+1 by omega)).trans (pow_succ _ _)
        rw [eq,Nat.mul_div_cancel _ (by decide : 0<2)])
    (by rw [c];positivity)
    (by rw [c,c];exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ nU)).trans (balanced_crowd m k small one))
    (by rw [c,c];exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ nU)).trans (balanced_wedges m k small one))
    (by rw [c];exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ nU)).trans (balanced_colors m k h t one fill room))
  simpa only [c] using tail

theorem dimension_tail (m : ℕ) (large : 2^28≤2*m) (e : Cube (2*m) ≃ Cube m×Cube m) :
    2^m*(univ.filter fun f : Cube m → Cube m =>
      cut_dim (2*m)+1 < maxCosetDim F (Cube (2*m)) (↑(sample e f + sample e f):Set _)).card
      ≤ (2^m)^(2^m) := by
  classical
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (flat_tail m large e)
  intro f hf
  simp only [covered,mem_filter,mem_univ,true_and]
  by_contra! h
  have rank := Green51ExponentialDensityRate.dimension_of_direction_bound
    (A:=sample e f) (k:=cut_dim (2*m)+1) (by
      intro W x incl
      by_contra! fail
      obtain ⟨T,ht,hit⟩ := Green51SidonThinning.witness_target (subset_univ (sample e f+sample e f)) W x fail incl
      exact h T ht hit)
  exact (not_lt_of_ge rank) (mem_filter.mp hf).2

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.balanced_crowd
#print axioms Green51TypicalGraphDoubles.balanced_wedges
#print axioms Green51TypicalGraphDoubles.balanced_colors
#print axioms Green51TypicalGraphDoubles.flat_tail
#print axioms Green51TypicalGraphDoubles.dimension_tail
