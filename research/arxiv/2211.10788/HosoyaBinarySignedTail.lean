import HosoyaBinaryGeometricFactor
import HosoyaBinaryRootPairs
import HosoyaGeometricDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Signed geometric tails for binary factors of the upper Hosoya sequence. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open HosoyaRadicalClasses
noncomputable section

/-- An integer sequence satisfying a homogeneous rational recurrence of order at most two. -/
def Binary (f : ℕ → ℤ) : Prop :=
  ∃ t s : ℚ, ∀ n : ℕ, (f (n+2):ℚ)=t*(f (n+1):ℚ)+s*(f n:ℚ)

/-- A fixed integer times a geometric sequence with ratio (1) or (-1). -/
def SignedGeometric (f : ℕ → ℤ) : Prop :=
  ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧ ∀ n, f n=f 0*ε^n

private abbrev SplitField := AlgebraicClosure Golden
private abbrev goldenSubfield := (algebraMap Golden SplitField).fieldRange

private theorem integer_spectrum {f : ℕ → ℤ} (hf : Binary f) :
    ∃ t s : SplitField, t∈goldenSubfield ∧ s∈goldenSubfield ∧
      (OneFrequency (fun n => (f (n+2):SplitField)) ∨
       TwoFrequencies t s (fun n => (f (n+2):SplitField))) := by
  obtain ⟨t,s,h⟩ := hf
  have recurrence (n : ℕ) : (f (n+2):SplitField)=(t:SplitField)*(f (n+1):SplitField)+(s:SplitField)*(f n:SplitField) := by
    simpa using congrArg (algebraMap ℚ SplitField) (h n)
  have rat (x : ℚ) : (x:SplitField)∈goldenSubfield := ⟨(x:Golden),by simp⟩
  exact ⟨_,_,rat t,rat s,spectrum_of_binary (f:=fun n => (f n:SplitField)) recurrence⟩

theorem binary_signed_tail {f g : ℕ → ℤ} (hf : Binary f) (hg : Binary g) {r d : ℕ}
    (hd : 0<d) (prod : ∀ n : ℕ, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    SignedGeometric (fun n => f (n+2)) ∨ SignedGeometric (fun n => g (n+2)) := by
  let x (n : ℕ) := f (n+2)
  let y (n : ℕ) := g (n+2)
  have p (n : ℕ) : x n*y n=(lucasFibonacciSum (r+2*d+d*n):ℤ) := by
    dsimp [x,y]; rw [prod,show r+d*(n+2)=r+2*d+d*n by ring]
  have collapse (X Y : ℕ → ℤ) {t s : SplitField}
      (one : OneFrequency (fun n => (X n:SplitField)))
      (alt : OneFrequency (fun n => (Y n:SplitField)) ∨ TwoFrequencies t s (fun n => (Y n:SplitField)))
      (eq : ∀ n, X n*Y n=(lucasFibonacciSum (r+2*d+d*n):ℤ)) : SignedGeometric X := by
    obtain ⟨q,hq⟩ := geometric_of_one_frequency (r:=r+2*d) hd one alt (fun n => by exact_mod_cast eq n)
    exact signed_geometric_divisor hq eq
  obtain ⟨t,s,ht,hs,hx⟩ := integer_spectrum hf
  obtain ⟨t',s',_,_,hy⟩ := integer_spectrum hg
  rcases hx with hx|hx
  · exact Or.inl (collapse x y hx hy p)
  rcases hy with hy|hy
  · exact Or.inr (collapse y x hy (.inr hx) (fun n => (mul_comm _ _).trans (p n)))
  obtain ⟨a,b,P,Q,a0,b0,ab,P0,Q0,tr,de,run⟩ := hx
  obtain ⟨c,e,R,S,c0,e0,ce,R0,S0,_,_,run'⟩ := hy
  have mem (z : ℤ) : (z:SplitField)∈goldenSubfield := ⟨(z:Golden),by simp⟩
  have v0 : P+Q∈goldenSubfield := by simpa only [run 0,pow_zero,mul_one] using mem (f (0+2))
  have v2 : P*a^2+Q*b^2∈goldenSubfield := by simpa only [run 2] using mem (f (2+2))
  have tr2 : a^2+b^2∈goldenSubfield := by
    rw [show a^2+b^2=(a+b)^2-2*(a*b) by ring,tr,de]
    exact goldenSubfield.sub_mem (goldenSubfield.pow_mem ht _) (goldenSubfield.mul_mem (by norm_num) (goldenSubfield.neg_mem hs))
  apply False.elim (no_two_root_pairs (r+2*d) d hd ab ce a0 b0 c0 e0 P0 Q0 R0 S0 tr2 v0 v2 ?_)
  intro n
  rw [←run n,←run' n]
  change (x n:SplitField)*(y n:SplitField)=_
  exact_mod_cast p n

#print axioms binary_signed_tail
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
