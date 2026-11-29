import Green53HeavyRowVariance

/-! # Decomposing each physical Hamming reading into heavy and residual characters -/

open scoped Pointwise

namespace Green53HeavyBasisWindows
open Finset Green53SparseFrameReadings
open Green53ThinBasisPeeling (internalRows)
open Green53Threshold (spin)
open scoped Classical
variable {E I P J : Type*} [Fintype E] [Fintype I] [Fintype P] [Fintype J] {m : ℕ}

noncomputable def term (S : E → Finset J) (w : Fin m → E → ℤ) (r : Fin m) (x : J → F) (e : E) :=
  w r e * ∏ h∈S e,Green51Hadamard.sign (x h)

theorem split_reading (S : E → Finset J) (H : Finset J) (w : Fin m → E → ℤ) (r : Fin m) (x : J → F) :
    reading S w x r = (∑ e∈internalRows S H,term S w r x e) +
      reading (fun e : residualRows S H => S e.val) (fun i e => w i e.val) x r := by
  classical
  have rest : reading (fun e : residualRows S H => S e.val) (fun i e => w i e.val) x r =
      ∑ e∈residualRows S H,term S w r x e := sum_coe_sort (residualRows S H) (term S w r x)
  rw [rest]
  exact (sum_filter_add_sum_filter_not univ (fun e => S e ⊆ H) (term S w r x)).symm

theorem heavy_identity (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F) (p : P → J → F)
    (H : Finset J) (i : I) (u : P) (x : J → F) :
    ((∑ e ∈ internalRows (frameSupport b) H,
      term (frameSupport b) (frameWeight b c p) (Fintype.equivFin (I×P) (i,u)) x e:ℤ):ℝ) =
      heavyScore b c p H (i,u) x := by
  classical
  let V := internalRows (rowSupport (b i)) H
  let f (j:J) := Green51Hadamard.sign (c i j)*Green51Hadamard.sign (b i (p u) j)*Green51Hadamard.sign (b i x j)
  have reduce : (∑ e∈internalRows (frameSupport b) H,
      term (frameSupport b) (frameWeight b c p) (Fintype.equivFin (I×P) (i,u)) x e) = ∑ j∈V,f j := by
    rw [internalRows,sum_filter,Fintype.sum_prod_type,sum_eq_single i]
    · simp [V,internalRows,sum_filter,f,term,frameWeight,frameSupport,←sign_row]
    · intro k _ ne
      simp [term,frameWeight,ne]
    · simp
  rw [reduce]
  unfold heavyScore partialSum
  push_cast
  apply sum_congr rfl
  intro j _
  simp only [f,spin_as_int,Pi.add_apply,Green51Hadamard.sign_add,Int.cast_mul]

theorem residual_identity (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F) (p : P → J → F)
    (H : Finset J) (i : I) (u : P) (x : J → F) :
    let S := frameSupport b
    let w := frameWeight b c p
    (Fintype.card J:ℝ)-2*(hammingDist (b i (x+p u)) (c i):ℝ) = heavyScore b c p H (i,u) x +
      (reading (fun e : residualRows S H => S e.val) (fun r e => w r e.val) x (Fintype.equivFin (I×P) (i,u)):ℝ) := by
  classical
  dsimp only
  rw [←frame_score,split_reading (frameSupport b) H,Int.cast_add,heavy_identity]
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.term
#print axioms Green53HeavyBasisWindows.split_reading
#print axioms Green53HeavyBasisWindows.heavy_identity
#print axioms Green53HeavyBasisWindows.residual_identity
