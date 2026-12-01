import SubprimeTwoRunSignatures

/-! Lifting interval labels back to the actual integer run lengths and node divisors. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

deriving instance ReflBEq, LawfulBEq for Tags

def six {α : Type} (t s p q u v : α) : Axis → α
  | .t => t | .s => s | .p => p | .q => q | .u => u | .v => v

def Tags.get (a : Tags) : Axis → ℕ := six a.t a.s a.p a.q a.u a.v

def values (a : Tags) : Axis → ℚ :=
  six ((-1/2)^a.t) ((-1/2)^a.s) (1/(a.p:ℚ)) (1/(a.q:ℚ)) (1/(a.u:ℚ)) (1/(a.v:ℚ))

def nodeDivisor (p : ℕ) : Prop := p=1 ∨ p.Prime ∧ p≠2

def feasible (a : Tags) : Prop :=
  1 ≤ a.t ∧ 1 ≤ a.s ∧ nodeDivisor a.p ∧ nodeDivisor a.q ∧ nodeDivisor a.u ∧ nodeDivisor a.v

def cutoff : Axis → ℕ := six 10 10 128 128 128 128

def Refines (b a : Tags) : Prop := ∀ i, b.get i = a.get i ∨ b.get i = 0 ∧ 10 ≤ a.get i

theorem represented (a : Tags) (h : feasible a) :
    ∃ j, Within j rootBox ∧ Fits j (values a) ∧ Refines (indexTags j) a := by
  classical
  obtain ⟨ht,hs,hp,hq,hu,hv⟩ := h
  have hc (i : Axis) : ∃ k : Fin (grid i).size,
      Represents ((grid i)[k]) (a.get i) (cutoff i) (values a i) := by
    cases i
    · exact run_covered _ ht
    · exact run_covered _ hs
    · exact divisor_covered _ hp
    · exact divisor_covered _ hq
    · exact divisor_covered _ hu
    · exact divisor_covered _ hv
  choose idx hh using hc
  let j : Axis → ℕ := fun i => (idx i).val
  have hj (i : Axis) : j i < (grid i).size := (idx i).isLt
  have hr (i : Axis) : Represents (atomAt i (j i)) (a.get i) (cutoff i) (values a i) := by
    simpa [atomAt,hj,j] using hh i
  refine ⟨j,root_contains j hj,fun i => (hr i).2,?_⟩
  intro i
  have he : (indexTags j).get i = (atomAt i (j i)).tag := by cases i <;> rfl
  rw [he]
  rcases (hr i).1 with h | h
  · have hl : 10 ≤ cutoff i := by cases i <;> decide
    exact Or.inr ⟨h.1,hl.trans h.2⟩
  · exact Or.inl h

theorem finite_refines {a b : Tags} (h : Refines b a) (hb : b ∈ finiteSignatures) : a=b := by
  have ha : finiteSignatures.all (fun d => axes.all (fun i => d.get i != 0)) = true := by decide +kernel
  have hn (i : Axis) : b.get i ≠ 0 := by
    simpa using (List.all_eq_true.mp (List.all_eq_true.mp ha b hb)) i (mem_axes i)
  have he (i : Axis) : a.get i = b.get i := ((h i).resolve_right (fun v => hn i v.1)).symm
  have ht := he .t; have hs := he .s
  have hp := he .p; have hq := he .q; have hu := he .u; have hv := he .v
  cases a; cases b
  simp only [Tags.get,six] at *
  congr

theorem cross_refines {x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ : ℕ}
    (rel : ∀ x y, (x=y ∨ x=0 ∧ 10≤y) → (x=1 → y=1) ∧ (x=3 → y=3) ∧ (x≠1 → y≠1))
    (h₁ : x₁=y₁ ∨ x₁=0 ∧ 10≤y₁) (h₂ : x₂=y₂ ∨ x₂=0 ∧ 10≤y₂)
    (h₃ : x₃=y₃ ∨ x₃=0 ∧ 10≤y₃) (h₄ : x₄=y₄ ∨ x₄=0 ∧ 10≤y₄)
    (h₅ : x₅=y₅ ∨ x₅=0 ∧ 10≤y₅) (h : cross x₁ x₂ x₃ x₄ x₅ = true) :
    cross y₁ y₂ y₃ y₄ y₅ = true := by
  simp [cross,and_assoc] at h ⊢
  obtain ⟨e₁,e₃,e₄,he⟩ := h
  refine ⟨(rel _ _ h₁).1 e₁,(rel _ _ h₃).1 e₃,(rel _ _ h₄).1 e₄,?_⟩
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨(rel _ _ h₅).2.1 ha,(rel _ _ h₂).2.2 hb⟩
  · exact Or.inr ⟨(rel _ _ h₂).2.1 ha,(rel _ _ h₅).2.2 hb⟩

theorem allowed_refines {a b : Tags} (h : Refines b a) (hb : allowedTags b = true) :
    allowedTags a = true := by
  have rel (x y : ℕ) (hxy : x=y ∨ x=0 ∧ 10≤y) :
      (x=1 → y=1) ∧ (x=3 → y=3) ∧ (x≠1 → y≠1) := by omega
  simp only [allowedTags,Bool.or_eq_true] at hb ⊢
  rcases hb with ((hf | hx) | hx)
  · have hm : b ∈ finiteSignatures := List.contains_iff_mem.mp hf
    exact Or.inl (Or.inl (finite_refines h hm ▸ hf))
  · exact Or.inl (Or.inr (cross_refines rel (h .s) (h .p) (h .q) (h .u) (h .v) hx))
  · exact Or.inr (cross_refines rel (h .t) (h .u) (h .v) (h .p) (h .q) hx)

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.represented
#print axioms Arxiv.«1207.5099».TwoRun.allowed_refines
