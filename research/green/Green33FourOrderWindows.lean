import Green33PrimeMixedTrace
import Green33TranslatedPrimeSieve

/-! Order windows for groups mapping onto Z/4Z, with no square condition
on the cardinality of the basis. -/
namespace Green33TraceParity
open Finset
open scoped Pointwise Classical

/-- An order 4n, a basis of size at least r² and a deficit at most 8m+7
in a group that surjects onto Z/4Z. Every positive cyclic group of this
order has such a quotient. -/
def fourWitness (r m n:ℕ):Prop :=
  ∃ (G:Type) (_:AddCommGroup G) (_:Fintype G) (_:DecidableEq G),∃ A:Finset G,
    A+A=univ ∧ Fintype.card G=4*n ∧ r^2 ≤ A.card ∧ A.card^2 ≤ 2*Fintype.card G+(8*m+7) ∧
    ∃ h:G→+ZMod 4,Function.Surjective h

private theorem prime_excludes_four (p:ℕ) (prime:p.Prime) (cls:p%4=3) :
    ∃ c:ℝ,0 < c ∧ ∃ L:ℕ,∀ r m n:ℕ,L  ≤  r → (m:ℝ) ≤ c*r → fourWitness r m n → ¬p∣n := by
  obtain ⟨L,cut⟩:=prime_mixed_order.{0}
  have pp:0<(p:ℝ):=by exact_mod_cast prime.pos
  refine ⟨1/(32*p),by positivity,max (L+1) (64*p^2+1),?_⟩
  intro r m n big small wh div
  obtain ⟨G,g,f,d,A,full,order,size,gap,h,four⟩:=wh
  have one:1 ≤ r:=by omega
  have rr:r ≤ r^2:=by simpa [pow_two] using Nat.mul_le_mul_left r one
  have bound:=cut G A ((le_trans (show L ≤ r by omega) rr).trans size) full h four p prime cls
    (order ▸ dvd_mul_of_dvd_right div 4)
  set s:=Real.sqrt (A.card:ℝ)
  set t:=Real.sqrt s
  have rt:(r:ℝ) ≤ s:=Real.le_sqrt_of_sq_le (by exact_mod_cast size)
  have square:t^2=s:=Real.sq_sqrt (Real.sqrt_nonneg _)
  have cap:64*(p:ℝ)^2+1 ≤ r:=by exact_mod_cast ((le_max_right ..).trans big : 64*p^2+1 ≤ r)
  have high:8*(p:ℝ) ≤ t := Real.le_sqrt_of_sq_le (by nlinarith only [cap,rt])
  have denom:0<(p:ℝ)-1:=by exact_mod_cast (show (0:ℤ)<(p:ℤ)-1 by omega)
  have scale:(m:ℝ)*(32*p) ≤ r := (le_div_iff₀ (by positivity : (0:ℝ) < 32*p)).mp
    (by simpa only [one_div,inv_mul_eq_div] using small)
  have g:(A.card:ℝ)^2 ≤ 2*Fintype.card G+(8*m+7:ℕ) := by exact_mod_cast gap
  push_cast at g
  change s/((p:ℝ)-1)-t/2-6 ≤ _ at bound
  have b:s/((p:ℝ)-1) ≤ 8*m+13+t/2 := by linarith only [bound,g]
  have ub:=(div_le_iff₀ denom).mp b
  have absorb:=mul_le_mul_of_nonneg_right high (Real.sqrt_nonneg s)
  have p1:(1:ℝ) ≤ p:=by exact_mod_cast prime.one_le
  have sqp:p ≤ p^2:=by simpa [pow_two] using Nat.mul_le_mul_left p prime.one_le
  have hr:(p:ℝ) ≤ (p:ℝ)^2:=by exact_mod_cast sqp
  nlinarith only [ub,absorb,square,scale,rt,cap,hr,p1,Nat.cast_nonneg (α:=ℝ) m,Real.sqrt_nonneg s]

/-- Among sufficiently long consecutive multiples of four near the counting
bound, the fraction supporting a full ordinary basis is arbitrarily small.
The estimate is uniform in the interval offset. -/
theorem four_order_windows {ε:ℝ} (ep:0<ε) :
    ∃ c:ℝ,0 < c ∧ ∃ L:ℕ,∀ r m b:ℕ,L  ≤  r → L  ≤  m → (m:ℝ) ≤ c*r →
      ((range m).filter (fun i=>fourWitness r m (b+i))).card ≤ ε*m := by
  exact translated_sieve fourWitness prime_excludes_four ep

#print axioms four_order_windows
end Green33TraceParity
