import Green51BinaryRelationCertificates

/-! # Index pairs and forbidden relations in a binary fibre -/

open scoped Pointwise

namespace Green51PossibleRootFibres

def pairIndices (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    ((List.range k).filter (fun j => i < j)).map (fun j => (i,j))

def pairMask (e : ℕ × ℕ) : ℕ := 2 ^ e.1 ^^^ 2 ^ e.2

def disjointPairs (e f : ℕ × ℕ) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

def candidates (k : ℕ) (e : ℕ × ℕ) : List ℕ :=
  ((pairIndices k).filter (disjointPairs e)).map (fun f => 2 ^ k ^^^ pairMask e ^^^ pairMask f)

def edges (k : ℕ) : List (List ℕ) := (pairIndices k).map (candidates k)

def banned (k : ℕ) : List ℕ :=
  2 ^ k :: ((pairIndices k).map pairMask ++ (pairIndices k).map (fun e => 2 ^ k ^^^ pairMask e))

def bitSet : List ℕ → ℕ
  | [] => 0
  | z::zs => 2 ^ z ||| bitSet zs

def forbidden (k z : ℕ) : Bool := (bitSet (banned k)).testBit z

theorem mem_pairIndices {k i j : ℕ} : (i,j) ∈ pairIndices k ↔ i < j ∧ j < k := by
  simp only [pairIndices, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨hab,hb⟩
  · rintro ⟨hij,hjk⟩
    exact ⟨i,by omega,j,⟨hjk,hij⟩,rfl,rfl⟩

theorem testBit_bitSet (xs : List ℕ) (z : ℕ) : (bitSet xs).testBit z = true ↔ z ∈ xs := by
  induction xs with
  | nil => simp [bitSet]
  | cons a as ih =>
    simp only [bitSet, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem is_forbidden (k z : ℕ) : forbidden k z = true ↔ z ∈ banned k :=
  testBit_bitSet _ _

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.pairIndices
#print axioms Green51PossibleRootFibres.pairMask
#print axioms Green51PossibleRootFibres.disjointPairs
#print axioms Green51PossibleRootFibres.candidates
#print axioms Green51PossibleRootFibres.edges
#print axioms Green51PossibleRootFibres.banned
#print axioms Green51PossibleRootFibres.bitSet
#print axioms Green51PossibleRootFibres.forbidden
#print axioms Green51PossibleRootFibres.mem_pairIndices
#print axioms Green51PossibleRootFibres.testBit_bitSet
#print axioms Green51PossibleRootFibres.is_forbidden
