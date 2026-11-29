import ThetaHyperbolaLogMass

/-! Abel summation for primitive odd lattice points ordered by their product. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaPrimitiveLayerMass
open ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection ThetaHyperbolaLogMass

def number (f : ℕ × ℕ → ℝ) (n : ℕ) := ∑ z∈labels n,f z
def mass (f : ℕ × ℕ → ℝ) (n : ℕ) := ∑ z∈labels n,f z/(z.1*z.2:ℕ)

lemma mem {n : ℕ} {z : ℕ × ℕ} : z∈labels n ↔
    z.1%2=1 ∧ z.2%2=1 ∧ z.1.Coprime z.2 ∧ z.1*z.2≤n := by
  obtain ⟨u,b⟩ := z
  rw [spec]
  constructor
  · tauto
  · rintro ⟨ou,ob,c,p⟩
    exact ⟨⟨by omega,(Nat.le_mul_of_pos_right _ (by omega : 0<b)).trans p⟩,
      ⟨by omega,(Nat.le_mul_of_pos_left _ (by omega : 0<u)).trans p⟩,ou,ob,c,p⟩

lemma nested {a b : ℕ} (h : a≤b) : labels a⊆labels b := by
  intro z hz
  obtain ⟨u,v,c,t⟩ := mem.mp hz
  exact mem.mpr ⟨u,v,c,t.trans h⟩

lemma increment (f : ℕ × ℕ → ℝ) (n : ℕ) :
    mass f (n+1)-mass f n=(number f (n+1)-number f n)/(n+1:ℕ) := by
  have ext := nested (Nat.le_succ n)
  unfold mass number
  rw [←sum_sdiff ext,←sum_sdiff ext,add_sub_cancel_right,add_sub_cancel_right,sum_div]
  apply sum_congr rfl
  intro z hz
  obtain ⟨m,no⟩ := mem_sdiff.mp hz
  obtain ⟨u,v,c,t⟩ := mem.mp m
  have h : z.1*z.2=n+1 := by
    by_contra ne
    exact no (mem.mpr ⟨u,v,c,by omega⟩)
  rw [h]

theorem abel (f : ℕ × ℕ → ℝ) (n : ℕ) :
    mass f n=number f n/n+∑ k∈range n,cell (number f) k := by
  induction n with
  | zero => simp [mass,labels]
  | succ n ih =>
    have e := increment f n
    rw [ih] at e
    rw [sum_range_succ,cell]
    by_cases h : n=0
    · subst n
      simpa [mass,number,labels] using e
    push_cast at *
    have pos : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr h
    field_simp at e ⊢
    linarith only [e]

#print axioms increment
#print axioms abel
end Arxiv.«2501.03234».ThetaPrimitiveLayerMass
