import CunninghamJonesDeficitCoefficientBounds
import CunninghamJonesBoundedSquareValues

/-! A uniform quadratic threshold in the largest allowed shift. -/
namespace CunninghamChain.JonesMixedShiftFields
open JonesEffectiveSquareGaps Finset
open scoped Classical
noncomputable section

def argument (H u : ℕ) := 24*2^H*2^u

theorem card_window {H : ℕ} {S : Finset ℕ} (inside : ∀ k∈S,k/2≤H) :
    S.card≤2*(H+1) := by
  have inc : S⊆range (2*(H+1)) := fun k hk => mem_range.mpr (by have := inside k hk;omega)
  simpa using card_le_card inc

theorem budget_lower (H : ℕ) {S : Finset ℕ} (ne : S.Nonempty) : halfDegree S+1≤budget H S := by
  have m := (half_bounds ne).2
  have exp := Nat.lt_pow_self (n:=S.card) (by decide : 1<3)
  have r : 3≤radius H := by
    unfold radius
    have : 0<4^H := pow_pos (by decide) _
    omega
  have h := Nat.mul_le_mul_left (3^S.card) r
  unfold budget
  omega

theorem budget_upper {H : ℕ} {S : Finset ℕ} (inside : ∀ k∈S,k/2≤H) :
    budget H S≤2^(20*(H+1)) := by
  have h := card_window inside
  have base : 3^S.card≤(2^2)^S.card := Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ (2^2)^S.card*(2^16*(2^2)^H) := Nat.mul_le_mul_right _ base
    _ = 2^(2*S.card+(16+2*H)) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_estimate {B m L : ℕ} (lp : 0<L) (mp : 0 < m) (bp : 0<B)
    (small : m≤4*L) (growth : B≤2^(20*L)) :
    cutoff B m≤2^(331*L^2) := by
  let A := B^(2*m)
  have ap : 1≤A := pow_pos bp _
  have bound : A≤2^(20*L*(2*m)) := by rw [pow_mul];exact Nat.pow_le_pow_left growth _
  have ms : m≤2^m := (Nat.lt_pow_self (by decide : 1<2)).le
  have body : cutoff B m≤8*m^2*A^2 := by
    change m*(2*A+(A+m*(2*A)^2))≤_
    have ma : 1 ≤ m*A := Nat.mul_pos mp ap
    have h := Nat.mul_le_mul_left (m*A) ma
    nlinarith
  calc
    _ ≤ 8*m^2*A^2 := body
    _ ≤ 2^3*(2^m)^2*(2^(20*L*(2*m)))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ms _)) (Nat.pow_le_pow_left bound _)
    _ = 2^(3+2*m+80*L*m) := by
      rw [←pow_mul,←pow_mul,←pow_add,←pow_add];congr 1;ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h := Nat.mul_le_mul_left L small
      have l2 := Nat.mul_le_mul_left L lp
      nlinarith

theorem argument_above {H u : ℕ} {S : Finset ℕ} (ne : S.Nonempty) (inside : ∀ k∈S,k/2≤H)
    (large : 1024*(H+1)^2≤2*u+1) : cutoff (budget H S) (halfDegree S) < argument H u := by
  obtain ⟨mp,small⟩ := half_bounds ne
  have sz := card_window inside
  have step := cutoff_estimate (L:=H+1) (by omega) mp (show 0<budget H S by have := budget_lower H ne;omega)
    (by omega) (budget_upper inside)
  have grow : 331*(H+1)^2<u := by
    have pos : 0 < (H+1)^2 := Nat.pow_pos (Nat.succ_pos H)
    omega
  have diff := Nat.pow_lt_pow_right (by decide : 1<2) grow
  have factor : 0<24*2^H := by positivity
  exact step.trans_lt (diff.trans_le (Nat.le_mul_of_pos_left _ factor))

#print axioms cutoff_estimate
#print axioms argument_above
end
end CunninghamChain.JonesMixedShiftFields
