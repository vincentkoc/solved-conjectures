import HosoyaReflectedIndexMasks
import LucasFibonacciCongruenceClosure

/-! The reflected modular support is precisely divisibility on the
canonical bilateral recurrence at the negative of each represented index. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open CongruenceClosure
variable {ι : Type*} (F : (ι → ℕ) → ℕ)

theorem negative_representative (p a : ℕ) [NeZero p] :
    ∃ n : ℕ,(a+n) ≡ 0 [MOD fibonacciStepRank p 1] ∧
      (lucasFibonacciSum n : ZMod p)=(signed (-(a:ℤ)):ZMod p) := by
  let Z := fibonacciStepRank p 1
  obtain ⟨T,tp,period⟩ := signed_forward_period p (-(a:ℤ))
  let N := T*Z*a
  have zp : 0<Z := (SquareSumIndices.rank_bound p 1).1
  have le : a≤N := by dsimp [N];nlinarith only [Nat.mul_le_mul_right a (Nat.mul_pos tp zp)]
  let n := N-a
  have add : a+n=N := by dsimp [n];omega
  have md : (a+n) ≡ 0 [MOD Z] := Nat.modEq_zero_iff_dvd.mpr (add ▸ dvd_mul_of_dvd_left (dvd_mul_left Z T) a)
  have dv : (T:ℤ)∣(a:ℤ)+n := by exact_mod_cast (add ▸ dvd_mul_of_dvd_left (dvd_mul_right T Z) a : T∣a+n)
  have cls : (n:ℤ) ≡ -(a:ℤ) [ZMOD T] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    simpa only [sub_neg_eq_add,add_comm] using dv
  have eq := period n (by omega) cls
  rw [signed_nat,Int.cast_natCast] at eq
  exact ⟨n,md,eq⟩

theorem reflected_signed_iff {p : ℕ} [NeZero p] :
    reflectedOccurs F p ↔ ∃ x,(p:ℤ)∣signed (-(F x:ℤ)) := by
  let Z := fibonacciStepRank p 1
  rw [reflectedOccurs,dif_neg (NeZero.ne p)]
  constructor
  · rintro ⟨m,hm,x,hx⟩
    obtain ⟨n,cls,eq⟩ := negative_representative p (F x)
    have nm : n ≡ m [MOD Z] := Nat.ModEq.add_left_cancel' (F x) (cls.trans hx.symm)
    have h := upper_divisor_parameter_class (r:=0) (d:=1) (s:=m) (by simpa using hm) n
    have hn : p∣lucasFibonacciSum n := by simpa only [zero_add,one_mul] using h.mpr nm
    exact ⟨x,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (eq ▸ (ZMod.natCast_eq_zero_iff ..).mpr hn)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨n,cls,eq⟩ := negative_representative p (F x)
    refine ⟨n,(ZMod.natCast_eq_zero_iff ..).mp (eq.trans ?_),x,cls⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hx

def lowerNormDivisor (p : ℕ) := ∃ x y m : ℕ,x^2+y^2=m+2 ∧ p∣lowerNeighborAtAddTwo m

theorem lower_norm_actual {p : ℕ} [NeZero p] (large : 3<p) :
    reflectedOccurs twoSquares p ↔ lowerNormDivisor p := by
  rw [reflected_signed_iff]
  have signed_hit (m : ℕ) : (p:ℤ)∣signed (-((m+2:ℕ):ℤ)) ↔ p∣lowerNeighborAtAddTwo m := by
    rw [signed_lower]
    have unit : IsUnit ((-1:ℤ)^(m+1)) := (show IsUnit (-1:ℤ) by simp).pow _
    exact (unit.dvd_mul_left).trans Int.natCast_dvd_natCast
  constructor
  · rintro ⟨x,hx⟩
    let n := twoSquares x
    change (p:ℤ)∣signed (-(n:ℤ)) at hx
    have small (h : n<2) : False := by
      interval_cases n <;> norm_num [CongruenceClosure.signed,Int.fib_neg_natCast] at hx
      all_goals first
        | omega
        | have := Int.le_of_dvd (by decide) hx;omega
    have ge : 2≤n := Nat.le_of_not_gt small
    have eq : n=n-2+2 := by omega
    refine ⟨x false,x true,n-2,eq,(signed_hit _).mp ?_⟩
    conv_rhs at hx => rw [eq]
    exact hx
  · rintro ⟨a,b,m,eq,hit⟩
    refine ⟨fun i => if i then b else a,?_⟩
    change (p:ℤ)∣signed (-((a^2+b^2:ℕ):ℤ))
    rw [eq]
    exact (signed_hit m).mpr hit

#print axioms lower_norm_actual
#print axioms negative_representative
#print axioms reflected_signed_iff
end Arxiv.«2211.10788».FormIndexSupport
