import Green53TypicalCoordinateBases
import Green53WideBallDimensions
import Green53BasisHoleScales

/-! # Overwhelmingly many basis tuples leave large affine holes for every choice of centres -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles
open scoped Classical

local notation "F" => ZMod 2

def uniform_hole {K n : ℕ} (Q : ℕ) (bases : Fin K → Frame n) : Prop :=
  ∃ H : Submodule F (Cube n), n ≤ 2*(Q*Q)*Module.finrank F H ∧
    ∀ centres : Fin K → Cube n, ∃ x : Cube n, ∀ h ∈ H, ∀ i,
      n/2+n/Q < hammingDist (bases i (x+h)) (bases i (centres i))

theorem typical_hamming_holes (K n s : ℕ) (logsize : 4*K≤2^s) (Q : ℕ)
    (scale : Q=hole_scale K s) (large : 2*(K+1)*(Q*Q) ≤ n) :
    (univ.filter fun bases : Fin K → Frame n => ¬uniform_hole Q bases).card * 2^(n/4-1) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  obtain ⟨m,b,pin,span,margin,num,room,degree,dim⟩ := parameters K n s Q scale large
  let D := (8*K+1)*(Q*m)
  have hq : 16≤Q := by rw [scale,hole_scale]; omega
  have hn : 4≤n := by nlinarith [Nat.zero_le (K*(Q*Q))]
  have sieve := exponentially_few_bad_bases K n D s hn logsize degree
  apply le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) sieve
  intro bases hb
  by_contra good
  have fail := (mem_filter.mp hb).2
  apply fail
  obtain ⟨P,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=8*(Q*m)) (by simpa using pin)
  have free := good_frame_readings good
  have rank : K*P.card+Q*m=D := by dsimp [D]; rw [size]; ring
  obtain ⟨H,hH,avoid⟩ := wide_ball_dimensions bases P Q m b (n/2+n/Q) (by omega) size
    (by omega) span num (by simpa [size] using room) (rank.symm ▸ free)
  exact ⟨H,by simpa only [hH] using dim,avoid⟩

theorem all_large_dimensions (K : ℕ) : ∃ Q : ℕ, 0<Q ∧ ∀ᶠ n : ℕ in Filter.atTop,
    (univ.filter fun bases : Fin K → Frame n => ¬uniform_hole Q bases).card * 2^(n/4-1) ≤
      Fintype.card (Fin K → Frame n) := by
  let s := 4*K+1
  let Q := hole_scale K s
  have big : 4*K≤2^s := by have h := Nat.lt_two_pow_self (n:=s); dsimp [s] at *; omega
  refine ⟨Q,by dsimp [Q,hole_scale]; omega,Filter.eventually_atTop.mpr ⟨2*(K+1)*(Q*Q),?_⟩⟩
  intro n hn
  exact typical_hamming_holes K n s big Q rfl hn

end Green53BasisHoles

#print axioms Green53BasisHoles.uniform_hole
#print axioms Green53BasisHoles.typical_hamming_holes
#print axioms Green53BasisHoles.all_large_dimensions
