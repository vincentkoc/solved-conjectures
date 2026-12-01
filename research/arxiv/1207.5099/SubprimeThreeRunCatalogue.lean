import SubprimeThreeRunClassification

/-! Use a finite table of cyclic representatives without evaluating a proved search again. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

structure CheckedShape where
  a : ℕ
  b : ℕ
  c : ℕ
  checked : SoundShape a b c

def CheckedShape.triple (s : CheckedShape) : ℕ × ℕ × ℕ := (s.a,s.b,s.c)

theorem checked_of_mem {rows : List CheckedShape} {a b c : ℕ}
    (h : (a,b,c) ∈ rows.map CheckedShape.triple) : SoundShape a b c := by
  obtain ⟨s,_,hs⟩ := List.mem_map.mp h
  obtain ⟨a',b',c',hc⟩ := s
  change (a',b',c') = (a,b,c) at hs
  cases hs
  exact hc

def ContainsRotation (rows : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Prop :=
  (a,b,c) ∈ rows ∨ (b,c,a) ∈ rows ∨ (c,a,b) ∈ rows

instance (r : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Decidable (ContainsRotation r a b c) := by
  unfold ContainsRotation
  infer_instance

theorem covered_of_mem {rows : List CheckedShape} {a b c : ℕ}
    (h : ContainsRotation (rows.map CheckedShape.triple) a b c) : Covered a b c := by
  rcases h with h | h | h
  · exact Or.inl (checked_of_mem h)
  · exact Or.inr (Or.inl (checked_of_mem h))
  · exact Or.inr (Or.inr (checked_of_mem h))

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.covered_of_mem
