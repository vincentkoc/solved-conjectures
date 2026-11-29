import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-! Exact first and second moments of selected congruence classes on a complete period. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset
noncomputable section

def avg (N : ℕ) (f : ℕ→ℝ) : ℝ := (∑ n∈range N, f n)/N
def hit (p a n : ℕ) : ℝ := if n ≡ a [MOD p] then 1 else 0
def weight (p : ℕ) : ℝ := 1/p
def centered (p a n : ℕ) : ℝ := hit p a n-weight p

theorem avg_hit {p N : ℕ} (pp : 0<p) (np : 0<N) (div : p∣N) (a : ℕ) :
    avg N (hit p a)=weight p := by
  have count := Nat.count_modEq_card N pp a
  rw [Nat.mod_eq_zero_of_dvd div,if_neg (by omega),add_zero,Nat.count_eq_card_filter_range] at count
  have cast : (((range N).filter (fun n => n ≡ a [MOD p])).card:ℝ)=(N:ℝ)/p := by
    rw [count,Nat.cast_div div (by positivity : (p:ℝ)≠0)]
  simp only [avg,hit]
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  rw [cast,weight]; field_simp

private theorem avg_pair {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (np : 0<N) (pd : p∣N) (qd : q∣N) (a b : ℕ) :
    avg N (fun n => hit p a n * hit q b n)=weight p*weight q := by
  have cop := hp.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
  let z := (Nat.chineseRemainder cop a b).val
  have e (n : ℕ) : n ≡ a [MOD p] ∧ n ≡ b [MOD q] ↔ n ≡ z [MOD p*q] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul cop]
    have h := (Nat.chineseRemainder cop a b).property
    exact ⟨fun ⟨u,v⟩ => ⟨u.trans h.1.symm,v.trans h.2.symm⟩,
      fun ⟨u,v⟩ => ⟨u.trans h.1,v.trans h.2⟩⟩
  have same : (fun n => hit p a n * hit q b n)=hit (p*q) z := by
    funext n
    simp only [hit,←e]
    split_ifs <;> simp_all
  rw [same,avg_hit (Nat.mul_pos hp.pos hq.pos) np (cop.mul_dvd_of_dvd_of_dvd pd qd)]
  simp [weight,mul_comm]

private theorem avg_centered_pair {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (np : 0<N)
    (pd : p∣N) (qd : q∣N) (a : ℕ→ℕ) :
    avg N (fun n => centered p (a p) n*centered q (a q) n) ≤
      if p=q then weight p else 0 := by
  have pHit := avg_hit hp.pos np pd (a p)
  have qHit := avg_hit hq.pos np qd (a q)
  have expr : avg N (fun n => centered p (a p) n*centered q (a q) n) =
      avg N (fun n => hit p (a p) n*hit q (a q) n)-avg N (hit p (a p))*weight q
      -weight p*avg N (hit q (a q))+weight p*weight q := by
    simp only [avg,centered,sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,card_range,nsmul_eq_mul]
    field_simp; ring
  rw [expr,pHit,qHit]
  by_cases eq : p=q
  · subst q
    have id : (fun n => hit p (a p) n * hit p (a p) n)=hit p (a p) := by
      funext n;unfold hit;split <;> norm_num
    rw [if_pos rfl,id,pHit]
    nlinarith [sq_nonneg (weight p)]
  · rw [if_neg eq,avg_pair hp hq eq np pd qd]; ring_nf; rfl

theorem residue_variance (S : Finset ℕ) (a : ℕ→ℕ) {N : ℕ} (np : 0<N)
    (valid : ∀ p∈S, Nat.Prime p ∧ p∣N) :
    avg N (fun n => (∑ p∈S,centered p (a p) n)^2) ≤ ∑ p∈S,weight p := by
  classical
  calc
    _ = ∑ p∈S, ∑ q∈S, avg N (fun n => centered p (a p) n*centered q (a q) n) := by
      simp only [avg,sq,sum_mul,mul_sum,sum_div]
      rw [sum_comm (s:=range N)]
      apply sum_congr rfl;intro p _
      rw [sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ p∈S, ∑ q∈S, if p=q then weight p else 0 := by
      apply sum_le_sum; intro p hp;apply sum_le_sum;intro q hq
      exact avg_centered_pair (valid p hp).1 (valid q hq).1 np (valid p hp).2 (valid q hq).2 a
    _ = _ := by simp

#print axioms residue_variance
end
end Arxiv.«2211.10788».PolynomialEscape
