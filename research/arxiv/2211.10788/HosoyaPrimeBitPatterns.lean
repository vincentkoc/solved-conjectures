import HosoyaTrianglePrimeWords

/-! Binary Zeckendorf words, read from the largest digit down to index two. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

def bitValue : List Bool → ℕ
  | [] => 0
  | b::s => (if b then fib (s.length+2) else 0)+bitValue s

def zeros (n : ℕ) := List.replicate n false
def block : List Bool := [true,false,false,false]

@[simp] theorem value_zeros (n : ℕ) : bitValue (zeros n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [zeros,List.replicate_succ,bitValue] using ih

@[simp] theorem value_replicate_false (n : ℕ) : bitValue (List.replicate n false)=0 := value_zeros n

inductive TailBits : List Bool → Prop
  | near (n : ℕ) : TailBits ([true,false,true]++zeros n)
  | far (n : ℕ) : TailBits ([true,false,false,false,false,true]++zeros n)
  | five : TailBits [true,false,false,false]
  | six : TailBits [true,false,false,false,true]
  | seven : TailBits [true,false,false,true,false,false]

inductive InteriorBits : List Bool → Prop
  | tail {s} : TailBits s → InteriorBits s
  | step {s} : InteriorBits s → InteriorBits (block++s)

theorem regex_form {s : List Bool} : InteriorBits s ↔
    ∃ n : ℕ,∃ t,TailBits t ∧ s=(List.replicate n block).flatten++t := by
  constructor
  · intro h
    induction h with
    | tail ht => exact ⟨0,_,ht,rfl⟩
    | step _ ih =>
      obtain ⟨n,t,ht,rfl⟩:=ih
      exact ⟨n+1,t,ht,by simp [List.replicate_succ,List.append_assoc]⟩
  · rintro ⟨n,t,ht,rfl⟩
    induction n with
    | zero => exact .tail ht
    | succ n ih => simpa [List.replicate_succ,List.append_assoc] using InteriorBits.step ih

theorem value_block (s : List Bool) : bitValue (block++s)=fib (s.length+5)+bitValue s := by
  simp [block,bitValue,List.length_cons,Nat.add_assoc]

theorem word_to_bits {r : ℕ} {w : List ℕ} (word : RowWord r w) :
    ∃ s,InteriorBits s ∧ s.length+1=r ∧ bitValue s=(w.map fib).sum := by
  induction word with
  | gapTwo b hb =>
    refine ⟨_,.tail (.near (b-2)),?_,?_⟩
    · simp [zeros];omega
    · simp [bitValue,zeros,List.length_cons,Nat.add_assoc,show b-2+2=b by omega,show b-2+4=b+2 by omega]
  | gapFive b hb =>
    refine ⟨_,.tail (.far (b-2)),?_,?_⟩
    · simp [zeros];omega
    · simp [bitValue,zeros,List.length_cons,Nat.add_assoc,show b-2+2=b by omega,show b-2+7=b+5 by omega]
  | five => exact ⟨_,.tail .five,rfl,by decide⟩
  | six => exact ⟨_,.tail .six,rfl,by decide⟩
  | seven => exact ⟨_,.tail .seven,rfl,by decide⟩
  | @extendFour r w _ ih =>
    obtain ⟨s,h,l,v⟩:=ih
    refine ⟨_,.step h,by simp [block];omega,?_⟩
    rw [value_block,v,show s.length+5=r+4 by omega]
    rfl

theorem bits_to_word {s : List Bool} (h : InteriorBits s) :
    ∃ w,RowWord (s.length+1) w ∧ (w.map fib).sum=bitValue s := by
  induction h with
  | @tail s ht =>
    cases ht with
    | near n =>
      refine ⟨[n+4,n+2],?_,?_⟩
      · convert RowWord.gapTwo (n+2) (by omega) using 1 <;> simp [zeros] <;> omega
      · simp [bitValue,zeros,List.length_cons,Nat.add_assoc]
    | far n =>
      refine ⟨[n+7,n+2],?_,?_⟩
      · convert RowWord.gapFive (n+2) (by omega) using 1 <;> simp [zeros] <;> omega
      · simp [bitValue,zeros,List.length_cons,Nat.add_assoc]
    | five => exact ⟨_,.five,by decide⟩
    | six => exact ⟨_,.six,by decide⟩
    | seven => exact ⟨_,.seven,by decide⟩
  | @step s _ ih =>
    obtain ⟨w,hw,v⟩:=ih
    have ww:=RowWord.extendFour hw
    refine ⟨(s.length+5)::w,?_,?_⟩
    · convert ww using 1 <;> simp [block] <;> omega
    · rw [List.map_cons,List.sum_cons,v,value_block]

#print axioms regex_form
#print axioms bits_to_word
end Arxiv.«2211.10788».DeterminantRows
