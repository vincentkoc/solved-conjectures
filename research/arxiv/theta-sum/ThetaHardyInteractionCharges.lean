import ThetaHardyUntouchedCoordinates

/-! Counting the damping factors lost to a coordinate-dependent interaction. -/
noncomputable section
open Real
namespace Arxiv.«2501.03234».ThetaHardyInteractionCharges
open ThetaHardyUntouchedCoordinates ThetaHardyIndependentShifts ThetaHardyPrimeLinearization

def used (D : Finset ℕ) (l : List Prime) := (l.filter (fun p => p.1∈D)).length

theorem inclusion (D E : Finset ℕ) (l : List Prime) :
    freeCount D l≤freeCount (D∪E) l+used E l := by
  induction l with
  | nil => simp [freeCount,used]
  | cons p l ih =>
    by_cases a : p.1∈D <;> by_cases b : p.1∈E <;>
      simp [freeCount,used,a,b] at ih ⊢ <;> omega

theorem price {ρ : ℝ} (pos : 0<ρ) (one : ρ≤1) (D E : Finset ℕ) (l : List Prime) :
    ρ^(freeCount (D∪E) l)≤ρ^(freeCount D l)*ρ⁻¹^(used E l) := by
  have A := pow_le_pow_of_le_one pos.le one (inclusion D E l)
  rw [pow_add] at A
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (pow_pos pos _)]
  exact A

theorem restrict_union_left (D E : Finset ℕ) (s : List Choice) :
    retained D (retained (D∪E) s)=retained D s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    by_cases h : c.prime∈D <;> by_cases g : c.prime∈E <;> simp [retained,h,g] at ih ⊢ <;> exact ih

theorem restrict_union_right (D E : Finset ℕ) (s : List Choice) :
    retained E (retained (D∪E) s)=retained E s := by rw [Finset.union_comm,restrict_union_left]

theorem split_draw (l : List Prime) (f g : List Choice → ℂ) :
    draw l (fun s => f s+g s)=draw l f+draw l g := by
  have eq : (fun s => f s+g s)=(fun s => f s-((-1:ℂ)*g s)) := by funext s;ring
  rw [eq,subtract,linear]
  ring

#print axioms price
end Arxiv.«2501.03234».ThetaHardyInteractionCharges
