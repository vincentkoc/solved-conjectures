import HosoyaIndexMaskPrimeTails
import HosoyaRepresentedProfileLabels

/-! Archimedean nonnegativity does not constrain a reflected residue test.
A natural-valued lift realizes the negative of a form at every divisor of
one prescribed modulus and retains the form's local surjectivity. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Finset NormOrderGaps
variable {ι : Type*} (F : (ι → ℕ) → ℕ)

def reflectedLift (S : ℕ) (x : Option ι → ℕ) :=
  (S-1)*F (fun i => x (some i))+S*x none

theorem reflectedLift_compatible (compat : Compatible F) (S : ℕ) :
    Compatible (reflectedLift F S) :=
  fun xy => ((compat (fun i => xy (some i))).mul_left _).add ((xy none).mul_left _)

theorem reflectedLift_onto {q S : ℕ} (qp : q.Prime) (sp : 0<S)
    (onto : ∀ n,Represents F q n) (n : ℕ) : Represents (reflectedLift F S) q n := by
  let : Fact q.Prime := ⟨qp⟩
  have sub : ((S-1:ℕ):ZMod q)=(S:ZMod q)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  by_cases zero : ((S-1:ℕ):ZMod q)=0
  · refine ⟨fun i => i.elim n (fun _ => 0),?_⟩
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    change (((S-1)*_+S*n:ℕ):ZMod q)=_
    push_cast
    have one : (S:ZMod q)=1 := sub_eq_zero.mp (sub ▸ zero)
    simp [zero,one]
  · let a := (n:ZMod q)/((S-1:ℕ):ZMod q)
    obtain ⟨y,hy⟩ := onto a.val
    refine ⟨fun i => i.elim 0 y,?_⟩
    have fy : (F y:ZMod q)=a := ((ZMod.natCast_eq_natCast_iff ..).mpr hy).trans (ZMod.natCast_zmod_val _)
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    change (((S-1)*F y+S*0:ℕ):ZMod q)=_
    simp only [mul_zero,add_zero,Nat.cast_mul,fy,a]
    field_simp

def reflectedMask (d p : ℕ) := ∃ n,p∣lucasFibonacciSum n ∧
  ∃ x,(F x+n) ≡ 0 [MOD d]

def reflectedOccurs (p : ℕ) : Prop := if h : p=0 then False else
  haveI : NeZero p := ⟨h⟩
  reflectedMask F (fibonacciStepRank p 1) p

theorem lift_congruence {d S n : ℕ} (sp : 0<S) (dv : d∣S) (x : Option ι → ℕ) :
    reflectedLift F S x ≡ n [MOD d] ↔ (F (fun i => x (some i))+n) ≡ 0 [MOD d] := by
  have z := (ZMod.natCast_eq_zero_iff S d).mpr dv
  rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff]
  simp only [reflectedLift,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1≤S),Nat.cast_one,
    z,zero_sub,neg_one_mul,zero_mul,add_zero,Nat.cast_zero]
  constructor <;> intro h <;> linear_combination -h

theorem reflected_mask_lift {d S p : ℕ} (sp : 0<S) (dv : d∣S) :
    Mask (reflectedLift F S) d p ↔ reflectedMask F d p := by
  constructor
  · rintro ⟨n,hn,x,hx⟩
    exact ⟨n,hn,_,(lift_congruence F sp dv x).mp hx⟩
  · rintro ⟨n,hn,y,hy⟩
    let x : Option ι → ℕ := fun i => i.elim 0 y
    exact ⟨n,hn,x,(lift_congruence F sp dv x).mpr hy⟩

theorem mask_at_full_rank (p : ℕ) [NeZero p] :
    Mask F (fibonacciStepRank p 1) p ↔ Occurs F p := by
  refine ⟨?_,occurs_le_mask F _ _⟩
  rintro ⟨n,hit,x,hx⟩
  have h := upper_divisor_parameter_class (r:=0) (d:=1) (s:=n) (by simpa using hit) (F x)
  exact ⟨x,by simpa only [zero_add,one_mul] using h.mpr hx⟩

theorem reflected_agrees (compat : Compatible F) {L R p : ℕ}
    (onto : ∀ q : ℕ,q.Prime → L<q → ∀ n,Represents F q n)
    (pr : p.Prime) (big : 11<p) (clear : ¬(largeSquare L p ∨ smallCells L R p)) :
    reflectedOccurs F p ↔ reflectedMask F (modulus L R) p := by
  let : NeZero p := ⟨pr.ne_zero⟩
  rw [reflectedOccurs,dif_neg pr.ne_zero]
  let D := modulus L R
  let Z := fibonacciStepRank p 1
  have dp : 0<D := pow_pos (Nat.factorial_pos _) _
  have zp : 0<Z := (SquareSumIndices.rank_bound p 1).1
  have pos := Nat.mul_pos dp zp
  exact ((reflected_mask_lift F pos (dvd_mul_left Z D)).symm.trans
    (mask_at_full_rank (reflectedLift F (D*Z)) p)).trans
    ((agrees_outside _ (reflectedLift_compatible F compat _) (fun q qp above =>
      reflectedLift_onto F qp pos (onto q qp above)) pr big clear).trans
      (reflected_mask_lift F pos (dvd_mul_right D Z)))

#print axioms reflectedLift_onto
#print axioms reflected_agrees
end Arxiv.«2211.10788».FormIndexSupport
