import Green51ColumnMaskGates

/-! # Selecting a pair of masks from the certificate -/

namespace Green51BooleanTable
def decBounded : (f:Gate) → Decidable (Bounded f)
  | .input i => inferInstanceAs (Decidable (i<16))
  | .top | .bot => isTrue trivial
  | .both a b | .either a b | .parity a b =>
    @instDecidableAnd _ _ (decBounded a) (decBounded b)

instance instBounded (f:Gate) : Decidable (Bounded f) := decBounded f

theorem lower_bound_index : Bounded lower := by decide +kernel
theorem covered_bound_index : Bounded covered := by decide +kernel

theorem read_any (bits:ℕ → Bool) (l:List Gate) :
    read bits (any l)=true ↔ ∃ f∈l,read bits f=true := by
  induction l with
  | nil => simp [any,read]
  | cons a l ih => simpa [any,read] using (show
      (read bits a=true ∨ read bits (any l)=true) ↔ _ from by rw [ih] <;> simp)

theorem find_pattern (bits:ℕ → Bool) (enough:read bits lower=true) :
    ∃ p∈masks,read bits (onePattern p.1 p.2)=true := by
  obtain ⟨r,hr,matchBit⟩ := complete 16 bits
  have eq := congrArg (fun z:ℕ => z.testBit r) exhaustive
  change (table lower &&& table covered).testBit r=(table lower).testBit r at eq
  rw [Nat.testBit_and,table_read hr matchBit lower lower_bound_index,table_read hr matchBit covered covered_bound_index,enough] at eq
  have win : read bits covered=true := by simpa using eq
  obtain ⟨f,mem,correct⟩ := (read_any bits _).mp win
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact ⟨p,hp,correct⟩
end Green51BooleanTable

#print axioms Green51BooleanTable.decBounded
#print axioms Green51BooleanTable.instBounded
#print axioms Green51BooleanTable.lower_bound_index
#print axioms Green51BooleanTable.covered_bound_index
#print axioms Green51BooleanTable.read_any
#print axioms Green51BooleanTable.find_pattern
