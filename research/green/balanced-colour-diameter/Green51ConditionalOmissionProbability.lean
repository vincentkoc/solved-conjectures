import Green51FixedSizeOmissionUpper
import Green51RelativeOmissionErrors

/-! # Relative probability for prescribed missing directions after earlier cells are removed -/

open scoped Pointwise

open Finset Real Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V]

theorem conditional_log_probability (A T : Finset V) (nz : 0∉T) (k c : ℕ) (kp : 1≤k)
    (used : Fintype.card V-A.card ≤ c*k) (scale : 2*(c+T.card+1)*k ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    let r : ℝ := T.card
    0<omission_rate A T k ∧
      |log (omission_rate A T k)+r*k*((k:ℝ)-1)/(2*N)| ≤
        r/N+(r*(c+r+1)+4*r*c+8*r^2)*k^3/N^2 := by
  intro N r
  let a : ℝ := A.card
  let D := a-(r+1)*k
  have np : 0<N := by dsimp only [N];exact_mod_cast Fintype.card_pos
  have rk : 0≤r := Nat.cast_nonneg _
  have ar : a≤N := by dsimp only [a,N];exact_mod_cast card_le_univ A
  have miss : N-a ≤ (c:ℝ)*k := by
    have key := (Nat.cast_le (α:=ℝ)).mpr used
    simpa only [Nat.cast_sub (card_le_univ A),Nat.cast_mul] using key
  have sc : 2*((c:ℝ)+r+1)*k ≤ N := by dsimp only [N,r];exact_mod_cast scale
  have half : N/2 ≤ D := by dsimp only [D];nlinarith only [sc,miss]
  have dp : 0<D := by linarith
  have room : (T.card+1)*k < A.card := by
    have h := sub_pos.mp dp
    dsimp only [r,a] at h
    exact_mod_cast h
  have loss : N-D ≤ ((c:ℝ)+r+1)*k := by dsimp only [D];nlinarith only [miss]
  have kr : (1:ℝ)≤k := by exact_mod_cast kp
  have cp : (0:ℝ)≤c := Nat.cast_nonneg _
  have small := lower_log_loss np kr rk cp half loss
  have large := accumulated_overlap (r:=r) np (Nat.cast_nonneg (α:=ℝ) k) rk cp ar half miss
  have lo := fixed_size_lower A T nz room
  have hi := fixed_size_upper A T nz room
  change exp (-(r*k*((k:ℝ)-1)/(2*D))) ≤ omission_rate A T k at lo
  change omission_rate A T k ≤ exp (-(r*((k:ℝ)*((k:ℝ)-1)-2)/(2*N))+k*collision_allowance N a r k D) at hi
  have pos := (exp_pos _).trans_le lo
  have low := log_le_log (exp_pos _) lo
  have high := log_le_log pos hi
  rw [log_exp] at low high
  have h1 : 0 ≤ r/N := by positivity
  have h2 : 0 ≤ r*(c+r+1)*k^3/N^2 := by positivity
  have h3 : 0 ≤ (4*r*c+8*r^2)*k^3/N^2 := by positivity
  have split : (r*(c+r+1)+4*r*c+8*r^2)*k^3/N^2 =
      r*(c+r+1)*k^3/N^2 + (4*r*c+8*r^2)*k^3/N^2 := by ring
  have shift : -(r*((k:ℝ)*((k:ℝ)-1)-2)/(2*N)) =
      -(r*k*((k:ℝ)-1)/(2*N))+r/N := by field_simp [np.ne'] <;> ring
  rw [shift] at high
  rw [split]
  refine ⟨pos,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [small,low,h1,h3]
  · linarith only [high,large,h2]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.conditional_log_probability
