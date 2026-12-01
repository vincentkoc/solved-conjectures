import Green66SimultaneousPhaseBoxes
import Green66ShiftedShoulderBounds

/-! Integer parameters for a common return of the first square-root phases. -/

namespace Green66QuantifiedShellReturns
open Real

def multiplier (D H : ℕ) : ℕ := 2*(D*H)*(D*(H^4+2))
def axis (D H W : ℕ) : ℕ := 2*W*((D*H)^2*W-1)

theorem parameters {D H : ℕ} (d : 4≤D) (h : 1≤H) :
    ∃ q : ℕ, 0<q ∧ q≤(4*D*H)^(H^2) ∧
      ∀ j : ℕ, 1≤j → j≤H^2 → ∃ z : ℤ,
        |((multiplier D H*q:ℕ):ℝ)*sqrt j-z| < 1/((4:ℝ)*D*H) := by
  have l : 0<4*D*H := by positivity
  obtain ⟨q,qp,cap,a⟩ := Green66SimultaneousPhaseBoxes.multiple l (multiplier D H)
    (fun i : Fin (H^2) => sqrt ((i.val+1:ℕ):ℝ))
  refine ⟨q,qp,cap,?_⟩
  intro j j1 jh
  let i : Fin (H^2) := ⟨j-1,by omega⟩
  have id : i.val+1=j := by dsimp [i]; omega
  simpa only [id,Nat.cast_mul,Nat.cast_ofNat] using a i

theorem axis_identity {D H W : ℕ} (d : 4≤D) (h : 1≤H) (w : 0<W) :
    2*(axis D H W:ℝ) = (2*(D:ℝ)*H*W)^2-4*W := by
  have base : 1≤(D*H)^2*W := by change 0 < (D*H)^2*W; positivity
  simp only [axis,Nat.cast_mul,Nat.cast_sub base,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem axis_large {D H W : ℕ} (d : 4≤D) (h : 1≤H) (w : 0<W) :
    H^2+1 ≤ axis D H W := by
  have H0 : 0<H := by omega
  have D0 : 0<D := by omega
  have hh : 1≤H^2 := Nat.one_le_pow _ _ H0
  have dd : 16≤D^2 := by nlinarith only [Nat.pow_le_pow_left d 2]
  have p : H^2+1 ≤ (D*H)^2*W-1 := by
    rw [mul_pow]
    have a := Nat.mul_le_mul_right (H^2) dd
    have b := Nat.mul_le_mul_left (D^2*H^2) (show 1≤W by omega)
    omega
  have q := Nat.mul_le_mul_right ((D*H)^2*W-1) (show 1≤2*W by omega)
  dsimp [axis]
  omega

#print axioms Green66QuantifiedShellReturns.multiplier
#print axioms Green66QuantifiedShellReturns.axis
#print axioms Green66QuantifiedShellReturns.parameters
#print axioms Green66QuantifiedShellReturns.axis_identity
#print axioms Green66QuantifiedShellReturns.axis_large

end Green66QuantifiedShellReturns
