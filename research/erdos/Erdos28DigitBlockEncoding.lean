import Erdos28PaddedDigitRectangles
import Mathlib.Data.Nat.Digits.Defs

/-! Convert positional words to padded digit lists. Cutting a digit list
into fixed-length blocks preserves both its length and its integer value. -/

open Finset Erdos28PaddedDigitRectangles

namespace Erdos28DigitBlockEncoding

def decode {b : ℕ} (u : List (Fin b)) : ℕ := Nat.ofDigits b (u.map Fin.val)

theorem number_head {b t : ℕ} (x : Fin (t+1) → Fin b) :
    number x=(x 0).val+b*number (fun i : Fin t => x i.succ) := by
  simp only [number_eq,Erdos28ComplementaryDigitSwitches.value,weight]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem decode_ofFn {b t : ℕ} (x : Fin t → Fin b) : decode (List.ofFn x)=number x := by
  induction t with
  | zero => simp [decode,number_eq,Erdos28ComplementaryDigitSwitches.value]
  | succ t ih =>
    rw [List.ofFn_succ,number_head]
    change (x 0).val+b*decode (List.ofFn (fun i => x i.succ))=_
    rw [ih]

def digits {b l : ℕ} (a : Fin (b^l)) : List (Fin b) :=
  List.ofFn (finFunctionFinEquiv.symm a)

theorem digits_length {b l : ℕ} (a : Fin (b^l)) : (digits a).length=l := List.length_ofFn

theorem digits_decode {b l : ℕ} (a : Fin (b^l)) : decode (digits a)=a.val := by
  simp [digits,decode_ofFn,number]

def flatten {b l t : ℕ} (x : Fin t → Fin (b^l)) : List (Fin b) := (List.ofFn (fun i => digits (x i))).flatten

theorem flatten_cons {b l t : ℕ} (x : Fin (t+1) → Fin (b^l)) :
    flatten x=digits (x 0)++flatten (fun i : Fin t => x i.succ) := by
  simp [flatten,List.ofFn_succ]

theorem flatten_length {b l t : ℕ} (x : Fin t → Fin (b^l)) : (flatten x).length=t*l := by
  induction t with
  | zero => simp [flatten]
  | succ t ih => rw [flatten_cons,List.length_append,digits_length,ih,Nat.succ_mul,Nat.add_comm]

theorem decode_append {b : ℕ} (u v : List (Fin b)) :
    decode (u++v)=decode u+b^u.length*decode v := by
  simp [decode,Nat.ofDigits_append]

theorem flatten_decode {b l t : ℕ} (x : Fin t → Fin (b^l)) : decode (flatten x)=number x := by
  induction t with
  | zero => simp [flatten,decode,number_eq,Erdos28ComplementaryDigitSwitches.value]
  | succ t ih => rw [flatten_cons,decode_append,digits_decode,digits_length,ih,number_head]

end Erdos28DigitBlockEncoding
