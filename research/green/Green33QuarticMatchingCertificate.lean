import Green33ForcedPairMatching
import Green33QuarticSeed

/-! Nine disjoint ordinary unique-sum rows in the eighteen-label Lewis seed. -/
namespace Green33ForcedLift
open Finset Green33QuarticSeed
open scoped Pointwise

def seedLeft : Fin 9 → ZMod 130 := ![0,8,14,36,56,74,94,116,122]
def seedRight : Fin 9 → ZMod 130 := ![2,13,32,39,65,91,98,117,128]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem unique_seed_rows : ∀ i, forced seed (seedLeft i) (seedRight i) := by
  unfold forced
  decide +kernel

set_option maxRecDepth 10000 in
def seedPairing : Pairing seed (Fin 9) where
  left := seedLeft
  right := seedRight
  endpoints := by decide +kernel
  rows := by decide +kernel
  unique := unique_seed_rows

/-- The quotient map for every cofactor, including those sharing a divisor with 130. -/
def reduce130 (n : ℕ+) : ZMod (130*n.val) →+ ZMod 130 :=
  (ZMod.castHom (dvd_mul_right 130 n.val) (ZMod 130)).toAddMonoidHom

theorem reduce_onto (n : ℕ+) : Function.Surjective (reduce130 n) :=
  ZMod.castHom_surjective (dvd_mul_right 130 n.val)

theorem kernel_130 (n : ℕ+) : (part (reduce130 n) univ 0).card=n.val := by
  have h := fiber_order (reduce130 n) (reduce_onto n)
  simp only [ZMod.card] at h
  omega

theorem quartic_robust (n : ℕ+) (A : Finset (ZMod (130*n.val))) :
    18*(n.val:ℝ) ≤ Real.sqrt n*(inside (reduce130 n) A seed).card+
      2*((missing A).card+((A\inside (reduce130 n) A seed).card:ℝ)*A.card) := by
  have h := robust_matching_bound (reduce130 n) (reduce_onto n) A seed seedPairing
  rw [kernel_130,Fintype.card_fin] at h
  norm_num at h ⊢
  exact h

theorem quartic_size (n : ℕ+) (A : Finset (ZMod (130*n.val))) (full : A+A=univ)
    (support : ∀ a∈A, reduce130 n a∈seed) : 18*Real.sqrt n ≤ (A.card:ℝ) := by
  have inA : inside (reduce130 n) A seed=A := filter_true_of_mem support
  have h := quartic_robust n A
  simp [inA,missing,full] at h
  have root : 0 < Real.sqrt (n.val:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast n.property)
  by_contra! less
  nlinarith only [h,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n.val),mul_lt_mul_of_pos_right less root]

/-- At normalized size at most 81/5 per square root of the cofactor,
missing sums or labels outside the seed cost a fixed positive fraction. -/
theorem quartic_escape (n : ℕ+) (A : Finset (ZMod (130*n.val)))
    (small : 5*(A.card:ℝ)≤81*Real.sqrt n) :
    9*(n.val:ℝ) ≤ 157*Real.sqrt n*(A\inside (reduce130 n) A seed).card+10*(missing A).card := by
  let C := inside (reduce130 n) A seed
  have sub : C⊆A := filter_subset ..
  have parts : ((A\C).card:ℝ)+C.card=A.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
  have root := Real.sqrt_nonneg (n.val:ℝ)
  have h := quartic_robust n A
  change 18*(n.val:ℝ)≤Real.sqrt n*C.card+2*((missing A).card+((A\C).card:ℝ)*A.card) at h
  change 9*(n.val:ℝ) ≤ 157*Real.sqrt n*(A\C).card+10*(missing A).card
  nlinarith only [h, congrArg (fun x:ℝ=>Real.sqrt n*x) parts,
    mul_le_mul_of_nonneg_left small root,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) (A\C).card),
    Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n.val)]

#print axioms unique_seed_rows
#print axioms reduce_onto
#print axioms kernel_130
#print axioms quartic_robust
#print axioms quartic_size
#print axioms quartic_escape
end Green33ForcedLift
