import Erdos722RowCentralizerOrder
import Mathlib.Data.Nat.Choose.Central

/-! # The common dimension is intrinsic to the unmarked permutation action -/
namespace Erdos722.MotionNormalizer
open Equiv FourPoint MaximalMotions ThreeColourRows
noncomputable section

private theorem twice_factorial {n : ℕ} (hn : 0<n) : n.factorial^2<(n+n).factorial := by
  have h : 2≤(n+n).choose n := by simpa [Nat.centralBinom,two_mul] using Nat.two_le_centralBinom n hn
  have fact := Nat.add_choose_mul_factorial_mul_factorial n n
  have p := Nat.factorial_pos n
  rw [←fact,pow_two, mul_assoc]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1<(n+n).choose n by omega) (Nat.mul_pos p p)

theorem centralOrder_step {d k : ℕ} (hk : k<d) : centralOrder d k<centralOrder d (k+1) := by
  let n := 2^k
  have scale : 2^(k+1)=n+n := by simp [n,pow_succ,Nat.mul_two]
  have exp : d-k=d-(k+1)+1 := by omega
  rw [centralOrder,centralOrder,scale,exp,pow_succ,mul_comm (2^(d-(k+1))) 2,pow_mul]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (twice_factorial (by positivity : 0<n))
    (by positivity)) (by positivity)

theorem strict_centralOrder (d : ℕ) : StrictMono (fun i : Fin (d+1) => centralOrder d i.val) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact centralOrder_step i.isLt

theorem centralOrder_injective {d k j : ℕ} (hk : k≤d) (hj : j≤d)
    (h : centralOrder d k=centralOrder d j) : k=j := by
  exact congrArg Fin.val ((strict_centralOrder d).injective
    (a₁:=⟨k,by omega⟩) (a₂:=⟨j,by omega⟩) h)

theorem common_dim_of_conjugacy {d : ℕ} (g g' : Gauge d) (W Z : RowSpace d)
    (e : Perm (Fin (4*2^d)))
    (h : ∀ n,n∈rowGroup g W ↔ e*n*e⁻¹∈rowGroup g' Z) :
    dim (common W)=dim (common Z) := by
  let m := MulAut.conj e
  let CW := Subgroup.centralizer (rowGroup g W : Set (Perm (Fin (4*2^d))))
  let CZ := Subgroup.centralizer (rowGroup g' Z : Set (Perm (Fin (4*2^d))))
  have eq (p) : m p∈CZ ↔ p∈CW := transport_centralizer m (fun n => (h n).symm) p
  let iso : CW ≃ CZ := {
    toFun := fun p => ⟨m p.1,(eq _).mpr p.2⟩
    invFun := fun p => ⟨m.symm p.1,(eq _).mp (by rw [m.apply_symm_apply];exact p.2)⟩
    left_inv := fun p => Subtype.ext (m.symm_apply_apply p.1)
    right_inv := fun p => Subtype.ext (m.apply_symm_apply p.1) }
  have bound (K : AxisSpace d) : dim K≤d := by simpa [Cube] using K.finrank_le
  apply centralOrder_injective (bound _) (bound _)
  exact (labelled_centralizer_card g W).symm.trans
    ((Nat.card_congr iso).trans (labelled_centralizer_card g' Z))

#print axioms centralOrder_injective
#print axioms common_dim_of_conjugacy
end
end Erdos722.MotionNormalizer
