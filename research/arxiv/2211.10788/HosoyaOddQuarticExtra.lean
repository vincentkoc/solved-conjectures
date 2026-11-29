import HosoyaOddQuarticFiberSigns
import HosoyaQuarticFixedEvents

/-! The part of the quartic obstruction missed by the quadratic test has conditional weight one quarter. -/
namespace Arxiv.«2211.10788».QuarticTests
open Finset Erdos478.FrobeniusCounts OddHosoyaAction
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] [Fintype (Aut K)] {n : ℕ}
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def extraEvent (v : Test → ℕ) : Bool := !(quadraticEvent v) && quarticEvent v

private theorem extra_bits (s : Fin 5 → Bool) :
    (!(quadraticBits s) && quarticBits s)=
      (s 0 && s 1 && s 2 && s 3 && !(s 4)) := by
  unfold quadraticBits quarticBits
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> decide

theorem extra_mean (r : Radicals K) (f : Aut K →* Motion n)
    (flips : ∀ b : Bool, ∃ h : Aut K, Radicals.KernelFlip r f b h) (w : Motion n → ℝ) :
    uniform (Aut K) (fun g => if extraEvent (fun t => fixed K (form ℤ t) g) then w (f g) else 0)=
      uniform (Aut K) (fun g => if r.bits g 0 && r.bits g 1 && r.bits g 2 then w (f g) else 0)/4 := by
  let U := fun (M : Motion n) (i u v : Bool) => if i && u && v then w M else 0
  let s : Fin 2 → Bool := ![true,false]
  have e (g : Aut K) : r.lastSigns g=s ↔ r.bits g 3=true ∧ r.bits g 4=false := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1⟩
    · rintro ⟨a,b⟩
      funext j;fin_cases j
      · exact a
      · exact b
  have point (g : Aut K) : (if extraEvent (fun t => fixed K (form ℤ t) g) then w (f g) else 0)=
      (if r.lastSigns g=s then U (f g) (r.bits g 0) (r.bits g 1) (r.bits g 2) else 0) := by
    obtain ⟨q,k⟩ := sign_events r g
    rw [extraEvent,q,k,extra_bits]
    simp only [e,U]
    cases r.bits g 3 <;> cases r.bits g 4 <;> simp
  have count := r.weighted_last_signs f flips U s
  change (∑ g,_)/(Fintype.card (Aut K):ℝ)=((∑ g,_)/(Fintype.card (Aut K):ℝ))/4
  simp_rw [point]
  have d : (∑ g,if r.lastSigns g=s then U (f g) (r.bits g 0) (r.bits g 1) (r.bits g 2) else 0)=
      (∑ g,U (f g) (r.bits g 0) (r.bits g 1) (r.bits g 2))/4 := by linarith only [count]
  rw [d]
  unfold U
  ring

#print axioms extra_mean
end
end Arxiv.«2211.10788».QuarticTests
