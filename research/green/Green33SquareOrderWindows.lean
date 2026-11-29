import Green33PrimeSquareDistance
import Green33TranslatedPrimeSieve

/-! Uniform scarcity of near-counting-bound abelian groups in each
growing order window at an exact square size budget. -/
namespace Green33TraceParity
open Finset Green33AbelianDefect
open scoped Classical

private theorem prime_excludes (p:ℕ) (prime:p.Prime) (cls:p%4=3) :
    ∃ c:ℝ,0<c ∧ ∃ L:ℕ,∀ v m q:ℕ,L≤v → (m:ℝ)≤c*v →
      witness (2*m+1) (v^2) q → ¬p∣q := by
  obtain ⟨L,cut⟩:=prime_square_distance.{0}
  have pp:0<(p:ℝ):=by exact_mod_cast prime.pos
  refine ⟨1/(4*p),by positivity,max (L+1) (8*p+1),?_⟩
  intro v m q big small wh div
  obtain ⟨G,g,card,de,A,full,size,order,gap⟩:=wh
  have vp:1≤v := by omega
  have v2:v≤v^2 := by simpa [pow_two] using Nat.mul_le_mul_left v vp
  have large:L≤A.card := by rw [size];omega
  have bound:=cut G A large full p v prime cls (order ▸ div)
  rw [size,order,Nat.cast_pow,sub_self,abs_zero,add_zero] at bound
  have raw:((v:ℝ)^2)^2≤2*q+(2*m+1:ℕ) := by exact_mod_cast gap
  have nn:0≤(p:ℝ)-1:=by exact_mod_cast (show (0:ℤ)≤(p:ℤ)-1 by omega)
  have hi:8*(p:ℝ)+1≤v := by exact_mod_cast ((le_max_right ..).trans big : 8*p+1≤v)
  have mpos:0<4*(p:ℝ):=by positivity
  have csmall:(m:ℝ)*(4*p)≤v := (le_div_iff₀ mpos).mp (by simpa only [one_div,inv_mul_eq_div] using small)
  push_cast at raw
  have budget:=mul_le_mul_of_nonneg_left (show ((v:ℝ)^2)^2-2*q+6≤2*m+7 by linarith only [raw]) nn
  nlinarith only [bound.trans budget,hi,csmall,Nat.cast_nonneg (α:=ℝ) m]

/-- Every sufficiently long window of orders contains an arbitrarily small
fraction of all abelian two-basis witnesses of size v² and deficit at most
2m+1, uniformly in its offset b, provided its length m is small relative to v. -/
theorem square_budget_windows {ε:ℝ} (pos:0<ε) :
    ∃ c:ℝ,0<c ∧ ∃ L:ℕ,∀ v m b:ℕ,L ≤ v → L ≤ m → (m:ℝ)≤c*v →
      ((range m).filter (fun i=>witness (2*m+1) (v^2) (b+i))).card≤ε*m := by
  classical
  exact translated_sieve (fun v m q=>witness (2*m+1) (v^2) q) prime_excludes pos

#print axioms square_budget_windows
end Green33TraceParity
