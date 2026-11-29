import Green33PrimeDensitySieve
import Green33PeriodicCovers

/-! # Finite sets of large prime divisors with a small periodic exceptional set -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green33OrderSieve Green33PeriodicDeficit
open scoped Classical

def Avoid (S : Finset ℕ) (k : ℕ) : Prop := ¬∃ p∈S, p∣k

def Anchors (P : ℕ→Prop) : Prop := ∀ δ : ℝ, 0<δ →
  ∃ S : Finset ℕ, (∀ p∈S, P p) ∧ coverAt (Avoid S) δ

theorem large_prime_cover (L : ℕ) {δ : ℝ} (pos : 0<δ) :
    ∃ S : Finset ℕ, (∀ p∈S, p.Prime ∧ L<p) ∧ coverAt (Avoid S) δ := by
  obtain ⟨S,ok,thin⟩ := sparse_period_above (M:=2) 1 L (by decide) (δ:=δ/2) (by positivity)
  have pp : 0<period S := Finset.prod_pos fun p hp => (ok p hp).1.pos
  have cop (k : ℕ) (h : Avoid S k) : (period S).Coprime (k+0) := by
    rw [add_zero,period,Nat.coprime_prod_left_iff]
    intro p hp
    exact (ok p hp).1.coprime_iff_not_dvd.mpr fun dv => h ⟨p,hp,dv⟩
  obtain ⟨B,cap,cover⟩ := reduced_cover (Avoid S) (period S) 0 pp cop
  refine ⟨S,fun p hp => ⟨(ok p hp).1,(ok p hp).2.2⟩,period S,pp,B,?_,cover⟩
  have c : (B.card:ℝ)≤2*((period S).totient:ℝ) := by exact_mod_cast cap
  linarith

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.Avoid
#print axioms Green51MultiplicativeRootSizes.Anchors
#print axioms Green51MultiplicativeRootSizes.large_prime_cover
