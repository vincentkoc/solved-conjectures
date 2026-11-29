import HosoyaPolynomialDivisorSpacing
import HosoyaPolynomialResidueVariance

/-! Counts of selected polynomial root classes that also hit the Hosoya sequence. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset Polynomial
noncomputable section

def manyMissing (f : ℤ[X]) (r d k n : ℕ) : Prop :=
  ∃ T : Finset ℕ, k≤T.card ∧ ∀ p∈T, p.Prime ∧ (p:ℤ)∣f.eval (n:ℤ) ∧ ¬p∣lucasFibonacciSum (r+d*n)

def exceptional (f : ℤ[X]) (r d k X : ℕ) : Finset ℕ := by
  classical exact (range X).filter fun n => ¬manyMissing f r d k n

def visits (S : Finset ℕ) (a : ℕ→ℕ) (n : ℕ) : ℝ := ∑ p∈S, hit p (a p) n
def shared (S : Finset ℕ) (a : ℕ→ℕ) (r d n : ℕ) : ℝ :=
  ∑ p∈S, if n ≡ a p [MOD p] ∧ p∣lucasFibonacciSum (r+d*n) then 1 else 0

private theorem eval_dvd {f : ℤ[X]} {p a n : ℕ} (mod : n ≡ a [MOD p])
    (root : (p:ℤ)∣f.eval (a:ℤ)) : (p:ℤ)∣f.eval (n:ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  let C := Int.castRingHom (ZMod p)
  have eq : C (n:ℤ)=C (a:ℤ) := by simpa [C] using (ZMod.natCast_eq_natCast_iff ..).mpr mod
  change C (f.eval (n:ℤ))=0
  rw [←eval₂_at_apply,eq,eval₂_at_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr root

theorem count_difference {f : ℤ[X]} {r d k n : ℕ} (S : Finset ℕ) (a : ℕ→ℕ)
    (valid : ∀ p∈S, p.Prime ∧ (p:ℤ)∣f.eval (a p:ℤ)) (few : ¬manyMissing f r d k n) :
    visits S a n - shared S a r d n ≤ k := by
  classical
  let T := S.filter fun p => n ≡ a p [MOD p] ∧ ¬p∣lucasFibonacciSum (r+d*n)
  have small : T.card<k := by
    by_contra! large
    apply few
    refine ⟨T,large,?_⟩
    intro p hp
    obtain ⟨pm,hit,miss⟩ := mem_filter.mp hp
    exact ⟨(valid p pm).1,eval_dvd hit (valid p pm).2,miss⟩
  have eq : visits S a n-shared S a r d n=(T.card:ℝ) := by
    rw [visits,shared,←sum_sub_distrib]
    calc
      _ = ∑ p∈S, if n ≡ a p [MOD p] ∧ ¬p∣lucasFibonacciSum (r+d*n) then (1:ℝ) else 0 := by
        apply sum_congr rfl; intro p _
        dsimp only [hit]; split_ifs <;> simp_all
      _ = _ := by simp [T]
  exact eq ▸ (by exact_mod_cast small.le : (T.card:ℝ)≤k)

theorem mean_shared_le (S : Finset ℕ) (a : ℕ→ℕ) (r d B X : ℕ)
    (dp : 0<d) (bp : 0<B) (xp : 0<X)
    (valid : ∀ p∈S, p.Prime ∧ p≠5 ∧ Nat.fib (d*B)<p) :
    avg X (shared S a r d) ≤ (∑ p∈S,weight p)/B+S.card/X := by
  have xR : (0:ℝ)<X := by exact_mod_cast xp
  have bR : (0:ℝ)<B := by exact_mod_cast bp
  rw [avg,div_le_iff₀ xR]
  simp only [shared,sum_comm (s:=range X) (t:=S)]
  calc
    _ ≤ ∑ p∈S, ((X:ℝ)/B*weight p+1) := by
      apply sum_le_sum;intro p hp
      have h := overlap_card_le r d (a p) p B X dp (valid p hp).1 (valid p hp).2.1 (valid p hp).2.2 bp
      rw [←sum_filter]
      simpa [overlap,weight,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
    _ = _ := by rw [sum_add_distrib,←mul_sum];simp;field_simp

#print axioms count_difference
#print axioms mean_shared_le
end
end Arxiv.«2211.10788».PolynomialEscape
