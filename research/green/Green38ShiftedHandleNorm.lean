import Green38HeptagonEdgeHarmonics
import FormalConjectures.GreensOpenProblems.«38»
import Mathlib.Analysis.Matrix.Order

/-! Product bounds from vertex-dependent handles for heptagon codes. -/

namespace Green38ShiftedHandleNorm

open Matrix Finset
open scoped Matrix ComplexOrder Pointwise

variable {ι : Type*}

noncomputable def gram (v : ι → ℝ) : Matrix ι ι ℂ :=
  vecMulVec (fun i => (v i:ℂ)) (star fun i => (v i:ℂ))

theorem gram_apply (v : ι → ℝ) (i j : ι) : gram v i j = (v i:ℂ)*(v j:ℂ) := by
  simp [gram,vecMulVec]

theorem gram_positive [Finite ι] (v : ι → ℝ) : (gram v).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem product_bound [Finite ι] {κ : Type*} [DecidableEq κ]
    (K : κ → Matrix ι ι ℂ) (v : κ → ι → ℝ) (h : ∀ i, (K i - gram (v i)).PosSemidef)
    (S : Finset κ) :
    ((Matrix.of fun x y => ∏ i ∈ S, K i x y) -
      gram (fun x => ∏ i ∈ S, v i x)).PosSemidef := by
  induction S using Finset.induction_on with
  | empty =>
    convert (PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef) using 1
    ext x y
    simp [gram_apply]
  | @insert i S hi ih =>
    let G : Matrix ι ι ℂ := Matrix.of fun x y => ∏ j ∈ S, K j x y
    let u : ι → ℝ := fun x => ∏ j ∈ S, v j x
    have hG : G.PosSemidef := by
      have hm := ih.add (gram_positive u)
      simpa [G,u] using hm
    have hr := ((h i).hadamard hG).add ((gram_positive (v i)).hadamard ih)
    have he : (Matrix.of fun x y => ∏ j ∈ insert i S, K j x y) -
          gram (fun x => ∏ j ∈ insert i S, v j x) =
        (K i - gram (v i)) ⊙ G + gram (v i) ⊙ (G - gram u) := by
      ext x y
      simp [hadamard_apply,gram_apply,Finset.prod_insert hi,G,u]
      ring
    rw [he]
    exact hr

theorem sum_sq_bound [Fintype ι] [DecidableEq ι] (D : ℝ) (hD : 0 ≤ D) (w : ι → ℝ)
    (h : (diagonal (fun _ : ι => (D:ℂ)) - gram w).PosSemidef) : ∑ x, w x ^ 2 ≤ D := by
  let z : ι → ℂ := fun x => (w x:ℂ)
  let mass : ℝ := ∑ x, w x^2
  have hmass : star z ⬝ᵥ z = (mass:ℂ) := by
    simp [dotProduct,z,mass,pow_two]
  have hlin : (diagonal (fun _ : ι => (D:ℂ)) - gram w) *ᵥ z = ((D-mass:ℝ):ℂ) • z := by
    rw [sub_mulVec]
    ext x
    rw [Pi.sub_apply,mulVec_diagonal,gram,vecMulVec_mulVec]
    change (D:ℂ)*z x - z x*(star z ⬝ᵥ z) = ((D-mass:ℝ):ℂ)*z x
    rw [hmass,Complex.ofReal_sub]
    ring
  have he := h.dotProduct_mulVec_nonneg z
  rw [hlin,dotProduct_smul,hmass,smul_eq_mul, ← Complex.ofReal_mul] at he
  have hh : 0 ≤ (D-mass)*mass := by exact_mod_cast he
  have hm : 0 ≤ mass := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change mass ≤ D
  rcases eq_or_lt_of_le hm with hz | hp
  · linarith
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hp)

private theorem diagonal_on_code {n : ℕ} (A : Finset (Fin n → ZMod 7))
    (hA : Green38.IntersectsOnlyAtZero A)
    (K : Fin n → Matrix (ZMod 7) (ZMod 7) ℂ) (D : Fin n → ℝ)
    (hdiag : ∀ i x, K i x x = (D i:ℂ))
    (hoff : ∀ i x y, x-y ∉ ({-1,0,1}:Finset (ZMod 7)) → K i x y = 0) :
    (Matrix.of fun x y : A => ∏ i, K i (x.val i) (y.val i)) =
      diagonal (fun _ : A => ((∏ i, D i : ℝ):ℂ)) := by
  classical
  ext x y
  by_cases hx : x=y
  · subst y
    simp [hdiag]
  · rw [diagonal_apply_ne _ hx]
    have hd : ¬∀ i, x.val i - y.val i ∈ ({-1,0,1}:Finset (ZMod 7)) := by
      intro hw
      exact hx (Subtype.ext <| sub_eq_zero.mp (hA (x.val-y.val)
        (Finset.mem_sub.mpr ⟨x.val,x.property,y.val,y.property,rfl⟩) hw))
    obtain ⟨i,hi⟩ := not_forall.mp hd
    exact Finset.prod_eq_zero (mem_univ i) (hoff i _ _ hi)

theorem weighted_code {n : ℕ} (A : Finset (Fin n → ZMod 7)) (hA : Green38.IntersectsOnlyAtZero A)
    (K : Fin n → Matrix (ZMod 7) (ZMod 7) ℂ) (v : Fin n → ZMod 7 → ℝ) (D : Fin n → ℝ)
    (hD : ∀ i, 0 ≤ D i) (hdiag : ∀ i x, K i x x = (D i:ℂ))
    (hoff : ∀ i x y, x-y ∉ ({-1,0,1}:Finset (ZMod 7)) → K i x y = 0)
    (hcert : ∀ i, (K i - gram (v i)).PosSemidef) :
    ∑ x ∈ A, (∏ i, v i (x i))^2 ≤ ∏ i, D i := by
  classical
  let ev := fun (i : Fin n) (x : A) => x.val i
  let L := fun i => (K i).submatrix (ev i) (ev i)
  let z := fun i (x : A) => v i (ev i x)
  have hL (i : Fin n) : (L i - gram (z i)).PosSemidef := by
    have he : L i - gram (z i) = (K i - gram (v i)).submatrix (ev i) (ev i) := rfl
    rw [he]
    exact (hcert i).submatrix (ev i)
  have hp : (Matrix.of (fun x y : A => ∏ i, L i x y) -
      gram (fun x : A => ∏ i, z i x)).PosSemidef :=
    product_bound (ι := A) (κ := Fin n) L z hL Finset.univ
  have hmat : (Matrix.of fun x y : A => ∏ i, L i x y) =
      diagonal (fun _ : A => ((∏ i, D i : ℝ):ℂ)) := diagonal_on_code A hA K D hdiag hoff
  rw [hmat] at hp
  have hDprod : (0:ℝ) ≤ ∏ i, D i := Finset.prod_nonneg fun i _ => hD i
  calc
    _ = ∑ x : A, (∏ i, v i (x.val i))^2 :=
      (Finset.sum_coe_sort A (fun x => (∏ i, v i (x i))^2)).symm
    _ ≤ _ := sum_sq_bound (ι := A) (∏ i, D i) hDprod (fun x : A => ∏ i, z i x) hp

end Green38ShiftedHandleNorm
