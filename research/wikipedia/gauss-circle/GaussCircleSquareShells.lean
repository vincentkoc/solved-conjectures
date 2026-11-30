import Mathlib
/-! Exact square-shell counts and a uniform near-frequency bound for two-dimensional Fourier weights. -/
noncomputable section
open Finset Real
namespace GaussCircleProblem.SquareShells

def radius (k : ℤ × ℤ) := max k.1.natAbs k.2.natAbs
def box (s : ℕ) : Finset (ℤ × ℤ) := Icc (-(s:ℤ)) s ×ˢ Icc (-(s:ℤ)) s

theorem mem_box (k : ℤ × ℤ) (s : ℕ) : k∈box s ↔ radius k ≤ s := by
  simp only [box,mem_product,mem_Icc,radius,max_le_iff]
  omega

theorem card_box (s : ℕ) : (box s).card=(2*s+1)^2 := by
  rw [box,card_product,Int.card_Icc]
  have eq : ((s:ℤ)+1-(-(s:ℤ))).toNat=2*s+1 := by omega
  rw [eq,pow_two]

theorem shell_card (s : ℕ) : (box (s+1) \ box s).card=8*(s+1) := by
  have sub : box s⊆box (s+1) := fun x h => (mem_box x _).mpr (Nat.le_succ_of_le ((mem_box x _).mp h))
  rw [card_sdiff_of_subset sub,card_box,card_box]
  have eq : (2*(s+1)+1)^2=(2*s+1)^2+8*(s+1) := by ring
  omega

theorem shell_sum (f : ℤ × ℤ → ℝ) (at0 : f 0=0)
    (point : ∀ x : ℤ × ℤ,0 < radius x → f x ≤ ((radius x:ℝ)*√(radius x))⁻¹) (s : ℕ) :
    ∑ x∈box s,f x  ≤ 16*√(s:ℝ) := by
  induction s with
  | zero =>
    have b : box 0={0} := by ext ⟨x,y⟩;simp [box,Prod.ext_iff]
    simp [b,at0]
  | succ s ih =>
    let n : ℝ := (s:ℝ)+1
    have pos : 0<n := by dsimp [n];positivity
    have h : 0<√n := Real.sqrt_pos.mpr pos
    have sub : box s⊆box (s+1) := fun x hx => (mem_box x _).mpr (Nat.le_succ_of_le ((mem_box x _).mp hx))
    have w (x : ℤ × ℤ) (hx : x∈box (s+1) \ box s) : radius x=s+1 := by
      have hi := (mem_box x _).mp (mem_sdiff.mp hx).1
      have lo : ¬radius x ≤ s := fun e => (mem_sdiff.mp hx).2 ((mem_box x _).mpr e)
      omega
    have part : ∑ x∈box (s+1) \ box s,f x  ≤ 8*(√n)⁻¹ := by
      calc
        _  ≤ ∑ _x∈box (s+1) \ box s,(n*√n)⁻¹ := by
          apply sum_le_sum
          intro x hx
          have eq := w x hx
          simpa only [eq,Nat.cast_add,Nat.cast_one,n] using point x (by omega)
        _ = _ := by rw [sum_const,shell_card,nsmul_eq_mul];push_cast;dsimp [n] at *;field_simp
    have order : √(s:ℝ) ≤ √n := Real.sqrt_le_sqrt (by dsimp [n];linarith)
    have id : (√n-√(s:ℝ))*(√n+√(s:ℝ))=1 := by
      have a := Real.sq_sqrt pos.le
      have b := Real.sq_sqrt (show 0 ≤ (s:ℝ) by positivity)
      dsimp [n] at a ⊢
      nlinarith
    have inc : (√n)⁻¹  ≤ 2*(√n-√(s:ℝ)) := by
      rw [inv_le_iff_one_le_mul₀ h]
      nlinarith [mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr order)]
    have eq := sum_sdiff sub (f:=f)
    rw [Nat.cast_succ]
    change _ ≤ 16*√n
    linarith

#print axioms GaussCircleProblem.SquareShells.shell_card
#print axioms GaussCircleProblem.SquareShells.shell_sum
end GaussCircleProblem.SquareShells
