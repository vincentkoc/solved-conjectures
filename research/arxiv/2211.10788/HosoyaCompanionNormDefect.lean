import HosoyaEvenDiagonalSeparation

/-! The norm defect of a pair of residues at a common index. -/
namespace Arxiv.«2211.10788».CompanionPrimeTests

def genuine (a b : ℕ) : Prop := ∃ n, lucasFibonacciSum n=a ∧ lucasFibonacciSum (n+1)=b

def hit (p a b : ℕ) : Prop :=
  ∃ n, (lucasFibonacciSum n:ZMod p)=a ∧ (lucasFibonacciSum (n+1):ZMod p)=b

def norm (a b : ℕ) : ℤ := (b:ℤ)^2-a*b-(a:ℤ)^2
def defect (a b : ℕ) : ℕ := ((norm a b)^2-121).natAbs

theorem norm_sequence (s : ℕ→ℕ) (rec : ∀ n, s (n+2)=s (n+1)+s n)
    (start : norm (s 0) (s 1)=11) (n : ℕ) : norm (s n) (s (n+1))=11*(-1)^n := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [show n.succ+1=n+2 by rfl,rec,pow_succ]
    unfold norm at *
    push_cast
    linear_combination -ih

theorem upper_norm (n : ℕ) : norm (lucasFibonacciSum n) (lucasFibonacciSum (n+1))=11*(-1)^n :=
  norm_sequence _ lucas_fibonacci_sum_recurrence (by decide) _

theorem lower_norm (n : ℕ) : norm (lowerNeighborAtAddTwo n) (lowerNeighborAtAddTwo (n+1))=11*(-1)^n := by
  apply norm_sequence
  · intro j
    simp only [lowerNeighborAtAddTwo,Nat.fib_add_two]
    omega
  · decide

theorem zero_defect {a b : ℕ} : defect a b=0 ↔
    b^2=a*b+a^2+11 ∨ b^2+11=a*b+a^2 := by
  simp only [defect,Int.natAbs_eq_zero]
  have e : (norm a b)^2-121=(norm a b-11)*(norm a b+11) := by ring
  rw [e,mul_eq_zero]
  unfold norm
  constructor
  · rintro (h|h)
    · left
      exact_mod_cast (show (b:ℤ)^2=a*b+(a:ℤ)^2+11 by omega)
    · right
      exact_mod_cast (show (b:ℤ)^2+11=a*b+(a:ℤ)^2 by omega)
  · rintro (h|h)
    · left
      have eq : (b:ℤ)^2=a*b+(a:ℤ)^2+11 := by exact_mod_cast h
      omega
    · right
      have eq : (b:ℤ)^2+11=a*b+(a:ℤ)^2 := by exact_mod_cast h
      omega

theorem norm_cast {p n a b : ℕ} (first : (lucasFibonacciSum n:ZMod p)=a)
    (next : (lucasFibonacciSum (n+1):ZMod p)=b) :
    (norm a b:ZMod p)=11*(-1)^n := by
  have h := congrArg (fun x : ℤ => (x:ZMod p)) (upper_norm n)
  simpa [norm,first,next] using h

theorem hit_divides {p a b : ℕ} (h : hit p a b) : p∣defect a b := by
  obtain ⟨n,f,g⟩ := h
  have eq := norm_cast f g
  have z : ((((norm a b)^2-121:ℤ):ZMod p))=0 := by
    push_cast
    rw [eq,mul_pow,←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z
  exact_mod_cast Int.natAbs_dvd_natAbs.mpr dvd

theorem genuine_hits {a b : ℕ} (h : genuine a b) (p : ℕ) : hit p a b := by
  obtain ⟨n,rfl,rfl⟩ := h
  exact ⟨n,rfl,rfl⟩

#print axioms upper_norm
#print axioms lower_norm
#print axioms zero_defect
#print axioms hit_divides
end Arxiv.«2211.10788».CompanionPrimeTests
