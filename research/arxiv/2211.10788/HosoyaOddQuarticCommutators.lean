import HosoyaQuarticCoordinates
import HosoyaOddImaginarySign

/-! Commutators and their odd powers separate the two quartic radical signs. -/
namespace Arxiv.«2211.10788».QuarticTests.Radicals
open Erdos478.FrobeniusCounts OddHosoyaAction
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def comm (g h : Aut K) : Aut K := (h*g)⁻¹*(g*h)

private theorem act_comm (g h : Aut K) (z : K) :
    (h*g) ((comm g h) z)=g (h z) := by
  change ((h*g)*comm g h) z=_
  simp [comm]

private theorem fixes_comm {g h : Aut K} {z : K}
    (hg : g z=z ∨ g z= -z) (hh : h z=z ∨ h z= -z) : comm g h z=z := by
  apply (h*g).injective
  rw [act_comm]
  change g (h z)=h (g z)
  rcases hg with a|a <;> rcases hh with b|b <;> simp [a,b]

private theorem reverses_comm {g h : Aut K} {z s : K} (gs : g s= -s)
    (hg : g z=z ∨ g z= -z) (hh : h z=s/z ∨ h z= -(s/z)) : comm g h z= -z := by
  apply (h*g).injective
  rw [act_comm,map_neg]
  change g (h z)= -h (g z)
  rcases hg with a|a <;> rcases hh with b|b <;> simp [a,b,gs,map_div₀,neg_div,div_neg]

variable (r : Radicals K)
private theorem source_choice (g : Aut K) : g r.a=(if g r.i=r.i then r.a else r.otherA) ∨
    g r.a= -(if g r.i=r.i then r.a else r.otherA) := r.signed_image g 3

private theorem target_choice (g : Aut K) : g r.b=(if g r.v=r.v then r.b else r.otherB) ∨
    g r.b= -(if g r.v=r.v then r.b else r.otherB) := r.signed_image g 4

theorem source_comm {g h : Aut K} (gi : g r.i=r.i) (gu : g r.u= -r.u) (gv : g r.v=r.v)
    (hi : h r.i≠r.i) (hv : h r.v=r.v) :
    comm g h r.a= -r.a ∧ comm g h r.b=r.b := by
  constructor
  · apply reverses_comm gu
    · simpa only [if_pos gi] using r.source_choice g
    · simpa only [if_neg hi,otherA] using r.source_choice h
  · apply fixes_comm
    · simpa only [if_pos gv] using r.target_choice g
    · simpa only [if_pos hv] using r.target_choice h

theorem target_comm {g h : Aut K} (gi : g r.i=r.i) (gu : g r.u= -r.u) (gv : g r.v=r.v)
    (hi : h r.i=r.i) (hv : h r.v≠r.v) :
    comm g h r.a=r.a ∧ comm g h r.b= -r.b := by
  constructor
  · apply fixes_comm
    · simpa only [if_pos gi] using r.source_choice g
    · simpa only [if_pos hi] using r.source_choice h
  · have eq : g r.productB= -r.productB := by simp [productB,gi,gu,gv,_root_.map_ofNat]
    apply reverses_comm eq
    · simpa only [if_pos gv] using r.target_choice g
    · simpa only [if_neg hv,otherB] using r.target_choice h


theorem comm_basics (g h : Aut K) :
    comm g h r.i=r.i ∧ comm g h r.u=r.u ∧ comm g h r.v=r.v :=
  ⟨fixes_comm (r.signed_image g 0) (r.signed_image h 0),
   fixes_comm (r.signed_image g 1) (r.signed_image h 1),
   fixes_comm (r.signed_image g 2) (r.signed_image h 2)⟩

theorem motion_comm_pow {n : ℕ} (f : Aut K →* Motion n) (g h : Aut K) :
    f ((comm g h)^n)=1 := by
  let M := f (comm g h)
  have slope : M.slope=1 := by
    simp [M,comm,mul_comm,mul_assoc]
  have p (k : ℕ) : M^k=⟨1,(k:ZMod n)*M.source,(k:ZMod n)*M.target⟩ := by
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [pow_succ,ih]
      apply Motion.ext <;> simp [slope,add_mul]
  rw [map_pow]
  change M^n=1
  rw [p]
  apply Motion.ext <;> simp

theorem fixed_pow {g : Aut K} {z : K} (fix : g z=z) (k : ℕ) : (g^k) z=z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,AlgEquiv.mul_apply,fix,ih]

theorem negated_odd_pow {g : Aut K} {z : K} (neg : g z= -z) {k : ℕ} (odd : Odd k) :
    (g^k) z= -z := by
  obtain ⟨j,rfl⟩ := odd
  rw [pow_succ,pow_mul,AlgEquiv.mul_apply,neg,map_neg]
  congr 1
  exact fixed_pow (g:=g^2) (by simp [pow_two,AlgEquiv.mul_apply,neg]) j

#print axioms comm_basics
#print axioms motion_comm_pow
#print axioms negated_odd_pow

#print axioms source_comm
#print axioms target_comm
end
end Arxiv.«2211.10788».QuarticTests.Radicals
