import Green24BalancedEndpointCeiling

/-! # The cost of a residue bias in the unrestricted endpoint estimate -/

namespace Green24EndpointBias

open Finset Green24AffineEndpointCount Green24BalancedEndpointCeiling Green24EndpointWindowStability

/-- Exact identity before discarding failed trisections. -/
theorem variance_identity (A : Finset ℤ) :
    let a : ℤ := occupancy A 0
    let b : ℤ := occupancy A 1
    let c : ℤ := occupancy A 2
    3*((copies A).card:ℤ)+3*((missing A).card:ℤ)+3*A.card =
      (A.card:ℤ)^2+(a-b)^2+(b-c)^2+(c-a)^2 := by
  dsimp only
  have h := endpoint_formula A
  simp [residues] at h
  have count := count_decomposition A
  have natEq : (copies A).card + (missing A).card + A.card =
      occupancy A 0 ^ 2+occupancy A 1 ^ 2+occupancy A 2 ^ 2 := by
    rw [count,h,total A]
    have p0 := Nat.sub_add_cancel (Nat.le_mul_self (occupancy A 0))
    have p1 := Nat.sub_add_cancel (Nat.le_mul_self (occupancy A 1))
    have p2 := Nat.sub_add_cancel (Nat.le_mul_self (occupancy A 2))
    simp only [pow_two]
    omega
  have lifted : ((copies A).card:ℤ)+(missing A).card+A.card =
      (occupancy A 0:ℤ)^2+(occupancy A 1:ℤ)^2+(occupancy A 2:ℤ)^2 := by exact_mod_cast natEq
  have total' : (A.card:ℤ) = (occupancy A 0:ℤ)+occupancy A 1+occupancy A 2 := by exact_mod_cast total A
  rw [total'] at lifted ⊢
  nlinarith only [lifted]

/-- A finite upper bound retaining both the squared residue imbalance and the
sharp penalty for irregular windows in the sorted set. -/
theorem penalized (A : Finset ℤ) :
    let a : ℝ := occupancy A 0
    let b : ℝ := occupancy A 1
    let c : ℝ := occupancy A 2
    3*((copies A).card:ℝ)+(3/2:ℝ)*(bad A).card+3*A.card ≤
      (A.card:ℝ)^2+(a-b)^2+(b-c)^2+(c-a)^2 := by
  dsimp only
  have eq : 3*((copies A).card:ℝ)+3*((missing A).card:ℝ)+3*A.card =
      (A.card:ℝ)^2+((occupancy A 0:ℝ)-occupancy A 1)^2+
      ((occupancy A 1:ℝ)-occupancy A 2)^2+((occupancy A 2:ℝ)-occupancy A 0)^2 := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (variance_identity A)
    push_cast at h
    exact h
  have s : ((bad A).card:ℝ) ≤ 2*(missing A).card := by exact_mod_cast stability A
  linarith

/-- A set exceeding the one-third coefficient must have a proportionally
large difference between two residue counts. -/
theorem bias_obstruction {A : Finset ℤ} {e : ℝ}
    (bias : ∀ i ∈ residues, ∀ j ∈ residues,
      |(occupancy A i:ℝ)-occupancy A j| ≤ e*A.card) :
    ((copies A).card:ℝ) ≤ (1/3+e^2)*(A.card:ℝ)^2 - A.card := by
  have term {i j : ℤ} (hi : i ∈ residues) (hj : j ∈ residues) :
      ((occupancy A i:ℝ)-occupancy A j)^2 ≤ (e*A.card)^2 := by
    rw [← sq_abs ((occupancy A i:ℝ)-occupancy A j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (bias i hi j hj) 2
  have t := penalized A
  dsimp only at t
  have a := term (i:=0) (j:=1) (by decide) (by decide)
  have b := term (i:=1) (j:=2) (by decide) (by decide)
  have c := term (i:=2) (j:=0) (by decide) (by decide)
  nlinarith only [t,a,b,c,Nat.cast_nonneg (α:=ℝ) (bad A).card]

end Green24EndpointBias

#print axioms Green24EndpointBias.variance_identity
#print axioms Green24EndpointBias.penalized
#print axioms Green24EndpointBias.bias_obstruction
