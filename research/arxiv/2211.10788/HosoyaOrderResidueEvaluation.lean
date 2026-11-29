import HosoyaDivisorOrderCertificate

/-! Evaluating the power and unit conditions of an order witness by repeated squaring. -/
namespace Arxiv.«2211.10788».HalfIndexOrder

def powerResidue (a N e : ℕ) : ℕ :=
  if _h : e=0 then 1 else
    let v := powerResidue a N (e/2)
    (v*v*(if e%2=0 then 1 else a))%N
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

theorem powerResidue_cast (a N e : ℕ) : (powerResidue a N e:ZMod N)=(a:ZMod N)^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powerResidue]
    split
    next zero => simp [zero]
    next zero =>
      have half := ih (e/2) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide))
      have modCast (b : ℕ) : ((b%N:ℕ):ZMod N)=(b:ZMod N) :=
        (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_modEq ..)
      rw [modCast,Nat.cast_mul,Nat.cast_mul,half,←pow_add]
      by_cases even : e%2=0
      · rw [if_pos even,Nat.cast_one,mul_one,show e/2+e/2=e by omega]
      · rw [if_neg even,←pow_succ,show e/2+e/2+1=e by omega]

theorem certificate_of_residues {N J a : ℕ} (np : 0<N) (one : powerResidue a N J=1)
    (cop : ∀ q∈J.primeFactors,(powerResidue a N (J/q)+(N-1)).Coprime N) :
    HasOrderCertificate N J := by
  refine ⟨(a:ZMod N),?_,?_⟩
  · rw [←powerResidue_cast,one,Nat.cast_one]
  · intro q hq
    have u := (ZMod.isUnit_iff_coprime _ _).mpr (cop q hq)
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1≤N),Nat.cast_one,ZMod.natCast_self,
      zero_sub,←sub_eq_add_neg,powerResidue_cast] at u
    exact u

#print axioms powerResidue_cast
#print axioms certificate_of_residues
end Arxiv.«2211.10788».HalfIndexOrder
