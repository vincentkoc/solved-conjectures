import PersistenceSixPowerWindows
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Counting ordinary decimal words by their digit product. -/
namespace Arxiv.«2110.04263».WordSieve
open Finset

def alphabet : Finset ℕ := {1,2,3,4,6,7,8,9}
abbrev Digit := ↥alphabet
abbrev Word (k : ℕ) := Fin k → Digit

def value {k : ℕ} (w : Word k) := ∏ i, (w i : ℕ)

theorem words_card (k : ℕ) : Fintype.card (Word k) = 8^k := by
  have h : Fintype.card Digit = 8 := by decide
  simp [Word,h]

theorem value_coprime {k : ℕ} (w : Word k) : Nat.Coprime 5 (value w) := by
  apply Nat.Coprime.prod_right
  intro i _
  have h := (w i).property
  simp [alphabet] at h
  rcases h with e|e|e|e|e|e|e|e <;> rw [e] <;> decide

theorem value_pos {k : ℕ} (w : Word k) : 0<value w := by
  apply Finset.prod_pos
  intro i _
  have h := (w i).property
  simp [alphabet] at h
  omega

theorem value_append {m n : ℕ} (w : Word m) (v : Word n) :
    value (Fin.append w v) = value w * value v := by
  unfold value
  rw [Fin.prod_univ_add]
  simp

/-- The number of words whose product, multiplied by a given seed, has no zero digit. -/
def countWords (k a : ℕ) : ℕ := ∑ w : Word k, if digitProduct (a*value w)≠0 then 1 else 0

theorem countWords_le (k a : ℕ) : countWords k a ≤ 8^k := by
  calc _ ≤ ∑ _w : Word k,(1:ℕ) := Finset.sum_le_sum fun _ _ => by split <;> omega
       _ = _ := by simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,words_card]

theorem countWords_add (m k a : ℕ) :
    countWords (m+k) a = ∑ w : Word m, countWords k (a*value w) := by
  classical
  unfold countWords
  rw [←(Fin.appendEquiv (α:=Digit) m k).sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  change (if digitProduct (a*value (Fin.append v w))≠0 then 1 else 0) = _
  rw [value_append,Nat.mul_assoc]

def initialSixes (L b : ℕ) : Word L :=
  fun i => if i.val<b then ⟨6,by decide⟩ else ⟨1,by decide⟩

theorem initialSixes_value (L b : ℕ) (h : b≤L) : value (initialSixes L b)=6^b := by
  have convertProd : value (initialSixes L b) = ∏ i ∈ range L, if i<b then 6 else 1 := by
    unfold value initialSixes
    simpa only [apply_ite,Subtype.coe_mk] using Fin.prod_univ_eq_prod_range (fun i => if i<b then 6 else 1) L
  rw [convertProd,←Finset.prod_filter]
  have f : (range L).filter (· < b)=range b := by ext x;simp;omega
  rw [f]
  simp

#print axioms Arxiv.«2110.04263».WordSieve.words_card
#print axioms Arxiv.«2110.04263».WordSieve.value_coprime
#print axioms Arxiv.«2110.04263».WordSieve.value_pos
#print axioms Arxiv.«2110.04263».WordSieve.value_append
#print axioms Arxiv.«2110.04263».WordSieve.countWords_le
#print axioms Arxiv.«2110.04263».WordSieve.countWords_add
#print axioms Arxiv.«2110.04263».WordSieve.initialSixes_value
end Arxiv.«2110.04263».WordSieve

/-! A block of original digits realizes the complete orbit of powers of six. -/
namespace Arxiv.«2110.04263».WordSieve
open Finset

def sixCount (m : ℕ) := 2*(2*m+1)
def period (m : ℕ) := 5^(2*m)
def width (m : ℕ) := sixCount m + period m
def badBound (m : ℕ) := 9^m*(10^(m+1)/2^(2*m+1)+2)

def marker (m : ℕ) (j : Fin (period m)) : Word (width m) :=
  initialSixes _ (sixCount m+j.val)

theorem marker_value (m : ℕ) (j : Fin (period m)) :
    value (marker m j)=6^(sixCount m+j.val) :=
  initialSixes_value _ _ (Nat.add_le_add_left j.isLt.le _)

theorem marker_injective (m : ℕ) : Function.Injective (marker m) := by
  intro i j eq
  have h := congrArg value eq
  rw [marker_value,marker_value,Nat.pow_right_inj (by decide : 1<6)] at h
  exact Fin.ext (Nat.add_left_cancel h)

def marked (m : ℕ) : Finset (Word (width m)) := univ.image (marker m)

theorem marked_card (m : ℕ) : (marked m).card=period m := by
  rw [marked,card_image_of_injective _ (marker_injective m)]
  simp

/-- For every other product coprime to five, at most the orbit exception bound of the
special blocks give a product with no zero digit. -/
theorem marked_sum (m a : ℕ) (ha : Nat.Coprime 5 a) :
    (∑ w ∈ marked m, if digitProduct (a*value w)≠0 then 1 else 0) ≤ badBound m := by
  let b := a*6^(sixCount m)
  have ap : 0<a := Nat.pos_of_ne_zero (by intro h;simp [h] at ha)
  have cop : Nat.Coprime 5 b := ha.mul_right ((show Nat.Coprime 5 6 by decide).pow_right _)
  have two : 2^(2*m+1) ∣ b := dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd_of_le (by decide : (2:ℕ) ∣ 6) (by unfold sixCount;omega)) _
  have large : 10^(2*m+1) ≤ b := by
    calc 10^(2*m+1) ≤ (6^2)^(2*m+1) := Nat.pow_le_pow_left (by decide) _
         _ = 6^(sixCount m) := (pow_mul ..).symm
         _ ≤ b := Nat.le_mul_of_pos_left _ ap
  have h := orbit_exception_bound m b cop two large
  rw [marked,Finset.sum_image (marker_injective m).injOn]
  simp only [marker_value,pow_add,←Nat.mul_assoc]
  change (∑ j : Fin (5^(2*m)),if digitProduct (b*6^(j:ℕ))≠0 then 1 else 0) ≤ _
  simpa only [badBound,orbitExceptions,Finset.card_eq_sum_ones,Finset.sum_filter] using h

theorem marked_tail (m k a : ℕ) (ha : Nat.Coprime 5 a) :
    (∑ w ∈ marked m,countWords k (a*value w)) ≤ 8^k*badBound m := by
  unfold countWords
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _v : Word k, badBound m := by
         apply sum_le_sum
         intro v _
         have h := marked_sum m (a*value v) (ha.mul_right (value_coprime v))
         simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
       _ = _ := by simp only [sum_const,card_univ,words_card,smul_eq_mul]

#print axioms Arxiv.«2110.04263».WordSieve.marker_value
#print axioms Arxiv.«2110.04263».WordSieve.marker_injective
#print axioms Arxiv.«2110.04263».WordSieve.marked_card
#print axioms Arxiv.«2110.04263».WordSieve.marked_sum
#print axioms Arxiv.«2110.04263».WordSieve.marked_tail
end Arxiv.«2110.04263».WordSieve
