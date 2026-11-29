import HosoyaSplitPointwiseInversion
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-! Products and local divisibility in a finite box of split conductors. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset
open scoped Classical
noncomputable section

variable (S : Finset Nat.Primes)

abbrev prime (l : S) : ℕ := l.val.val

def encoded (e : S → ℕ) := ∏ l : S, prime S l ^ e l

theorem encoded_pos (e : S → ℕ) : 0<encoded S e :=
  prod_pos (fun l _ => pow_pos l.val.property.pos _)

private theorem local_coprime (e : S → ℕ) {l m : S} (h : l≠m) :
    (prime S l^e l).Coprime (prime S m^e m) :=
  Nat.coprime_pow_primes _ _ l.val.property m.val.property
    (fun eq => h (Subtype.ext (Subtype.ext eq)))

theorem encoded_dvd_iff (e : S → ℕ) (U : ℕ) :
    encoded S e∣U ↔ ∀ l, prime S l^e l∣U := by
  constructor
  · intro d l
    exact dvd_trans (dvd_prod_of_mem (fun l => prime S l^e l) (mem_univ l)) d
  · intro each
    have all (T : Finset S) : (∏ l∈T,prime S l^e l)∣U := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert l T hl ih =>
        rw [prod_insert hl]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (each l) ih
        exact Nat.coprime_prod_right_iff.mpr fun m hm => local_coprime S e (fun eq => hl (eq ▸ hm))
    exact all univ

theorem encoded_totient (e : S → ℕ) :
    (encoded S e).totient=∏ l : S,(prime S l^e l).totient := by
  have all (T : Finset S) : (∏ l∈T,prime S l^e l).totient=∏ l∈T,(prime S l^e l).totient := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert l T hl ih =>
      rw [prod_insert hl,prod_insert hl,Nat.totient_mul,ih]
      exact Nat.coprime_prod_right_iff.mpr fun m hm => local_coprime S e (fun eq => hl (eq ▸ hm))
  exact all univ

theorem factorization_at (e : S → ℕ) (l : S) : (encoded S e).factorization (prime S l)=e l := by
  rw [encoded,Nat.factorization_prod_apply (fun m _ => pow_ne_zero _ m.val.property.ne_zero)]
  rw [sum_eq_single l]
  · exact Nat.factorization_pow_self l.val.property
  · intro m _ ne
    rw [Nat.factorization_pow,m.val.property.factorization]
    simp [prime,show m.val.val≠l.val.val from fun eq => ne (Subtype.ext (Subtype.ext eq))]
  · simp

theorem long_short {k : ℕ} (f : S → State k) :
    encoded S (fun l => shortExp (f l))*encoded S (fun l => longExp (f l)-shortExp (f l)) =
      encoded S (fun l => longExp (f l)) := by
  rw [encoded,encoded,encoded,←prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  rw [←pow_add]
  congr 1
  have le : shortExp (f l)≤longExp (f l) := by
    rcases f l with _|⟨t,b⟩
    · rfl
    · cases b <;> simp [shortExp,longExp]
  omega

#print axioms encoded_dvd_iff
#print axioms encoded_totient
#print axioms factorization_at
#print axioms long_short
end
end Arxiv.«2211.10788».HosoyaSplitDensity
