import Green51ColumnMaskSelection

/-! # Parity and multiplicity in a selected row -/

namespace Green51BooleanTable

theorem read_every (bits:ℕ → Bool) (l:List Gate) :
    read bits (every l)=true ↔ ∀ f∈l,read bits f=true := by
  induction l with
  | nil => simp [every,read]
  | cons a l ih =>
    change (read bits a && read bits (every l))=true ↔ _
    rw [Bool.and_eq_true,ih]
    simp

def bit (b:Bool) : ZMod 2 := if b then 1 else 0


theorem bit_xor (a b:Bool) : bit (xor a b)=bit a+bit b := by revert a b;decide +kernel

theorem read_parity (bits:ℕ → Bool) (idx:List ℕ) :
    bit (read bits (sumBits (inputFrom idx)))=(idx.map (fun i => bit (bits i))).sum := by
  induction idx with
  | nil => rfl
  | cons i l ih =>
    change bit (xor (bits i) (read bits (sumBits (inputFrom l))))=bit (bits i)+_
    rw [bit_xor,ih]
    rfl

theorem read_inputs (bits:ℕ → Bool) (idx:List ℕ) :
    read bits (any (inputFrom idx))=true ↔ ∃ i∈idx,bits i=true := by simp [read_any,inputFrom,read]

theorem read_two (bits:ℕ → Bool) (idx:List ℕ) :
    read bits (pairs (inputFrom idx))=true ↔ 2≤(idx.filter bits).length := by
  induction idx with
  | nil => simp [inputFrom,pairs,read]
  | cons i l ih =>
    change ((bits i && read bits (any (inputFrom l))) || read bits (pairs (inputFrom l)))=true ↔ _
    simp only [Bool.or_eq_true,Bool.and_eq_true,read_inputs,ih]
    have pos : 0<(l.filter bits).length ↔ ∃ j∈l,bits j=true := by
      rw [List.length_pos_iff]
      simp [List.filter_eq_nil_iff]
    rw [←pos]
    cases e:bits i <;> simp only [e, List.filter_cons, Bool.false_eq_true, eq_self, if_false, if_true, false_and, true_and, false_or, List.length_cons] <;> omega

end Green51BooleanTable

#print axioms Green51BooleanTable.read_every
#print axioms Green51BooleanTable.bit
#print axioms Green51BooleanTable.bit_xor
#print axioms Green51BooleanTable.read_parity
#print axioms Green51BooleanTable.read_inputs
#print axioms Green51BooleanTable.read_two
