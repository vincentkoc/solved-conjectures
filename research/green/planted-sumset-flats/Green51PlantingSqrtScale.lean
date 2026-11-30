import Green51AdversarialFlatPlanting

/-! # The square-root order of the minimum number of additions -/

open scoped Pointwise

open Finset Green53BasisHoles Green51RectangularGraphFlats Green51UniformSliceFlatLaw
namespace Green51PlantedSumsetFlats
open scoped Classical Pointwise

theorem plant_dim_eq (n : ℕ) :
    plant_dim n = Nat.log 2 n + Nat.log 2 (Nat.log 2 n+1) + 17 := by
  unfold plant_dim slice_cut block_dim Green51SparseFlatMatchings.cut_dim
  omega

theorem target_size {n : ℕ} (pos : 0<n) :
    32768*n*(Nat.log 2 n+1) ≤ 2^plant_dim n ∧
      2^plant_dim n ≤ 131072*n*(Nat.log 2 n+1) := by
  let L := Nat.log 2 n
  let J := Nat.log 2 (L+1)
  have a : 2^L ≤ n := Nat.pow_log_le_self 2 pos.ne'
  have b : 2^J ≤ L+1 := Nat.pow_log_le_self 2 (by omega)
  have c := Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  have d := Nat.lt_pow_succ_log_self (b:=2) (by decide) (L+1)
  change n < 2^(L+1) at c
  change L+1 < 2^(J+1) at d
  rw [pow_succ] at c d
  have p : 2^plant_dim n = 131072*2^L*2^J := by
    rw [plant_dim_eq,pow_add,pow_add]
    change 2^L*2^J*2^17=131072*2^L*2^J
    ring
  rw [p]
  change 32768*n*(L+1) ≤ _ ∧ _ ≤ 131072*n*(L+1)
  constructor
  · nlinarith only [Nat.mul_le_mul c.le d.le]
  · nlinarith only [Nat.mul_le_mul a b]

theorem arm_cost (k : ℕ) :
    arms_budget k ≤ 3*2^(k/2) ∧ 2^k ≤ 2*(2^(k/2))^2 ∧ (2^(k/2))^2 ≤ 2^k := by
  have h : k-k/2 ≤ k/2+1 := by omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [pow_succ] at e
  refine ⟨by unfold arms_budget;omega,?_,?_⟩
  · have u : k ≤ k/2*2+1 := by omega
    have le := Nat.pow_le_pow_right (by decide : 0<2) u
    rwa [pow_succ,pow_mul,Nat.mul_comm] at le
  · rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega

theorem minimum_square {n : ℕ} (large : 2^40 ≤ n) (A : Finset (Cube n)) (sz : A.card=2^((n+1)/2))
    (outside : A∉vulnerable n (2^((n+1)/2))) :
    64*n*(Nat.log 2 n+1) < (minimum_additions A (plant_dim n))^2 ∧
      (minimum_additions A (plant_dim n))^2 ≤ 1179648*n*(Nat.log 2 n+1) := by
  let k := plant_dim n
  let z := minimum_additions A k
  obtain ⟨lower,upper⟩ := minimum_window large A sz outside
  change 2^(k/2)/16 < z at lower
  change z ≤ arms_budget k at upper
  obtain ⟨rl,ru⟩ := target_size (n:=n) (by omega)
  obtain ⟨a,b,c⟩ := arm_cost k
  have lo : 2^(k/2) < 16*z := by omega
  have lo2 := Nat.mul_lt_mul_of_pos_left lo (Nat.two_pow_pos (k/2))
  have cross := Nat.mul_le_mul_right (16*z) lo.le
  have hi2 := Nat.pow_le_pow_left (upper.trans a) 2
  change 32768*n*(Nat.log 2 n+1) ≤ 2^k at rl
  change 2^k ≤ 131072*n*(Nat.log 2 n+1) at ru
  change 64*n*(Nat.log 2 n+1)<z^2 ∧ z^2 ≤ 1179648*n*(Nat.log 2 n+1)
  constructor <;> nlinarith only [lo2,cross,b,c,rl,ru,hi2]

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.plant_dim_eq
#print axioms Green51PlantedSumsetFlats.target_size
#print axioms Green51PlantedSumsetFlats.arm_cost
#print axioms Green51PlantedSumsetFlats.minimum_square
