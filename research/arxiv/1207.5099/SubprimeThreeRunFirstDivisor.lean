import SubprimeThreeRunSearchSound
import SubprimeThreeRunTerminal

/-! A return needs a unit divisor when the all-three upper bound is negative. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

def childTest (t : Template) (i : Slot) : Bool :=
  verify t (terminal t) 5 ((List.finRange 6).filter (· ≠ i))
    (Function.update (fun _ => 0) i 1) (key i 1)

def rootTest (t : Template) : Bool :=
  decide (evalScore t (fun _ => 3) < 0) && (List.finRange 6).all (childTest t)

theorem root_sound {t : Template} (ht : 2 ≤ t.length) (seen : ∀ i : Slot, some i ∈ t)
    {d : Divisors} (pos : ∀ i, 0 < d i) (ad : ∀ i, allowed (d i) = true)
    (z : evalScore t d = 0) (test : rootTest t = true) : terminal t d = true := by
  obtain ⟨hh,kids⟩ := Bool.and_eq_true_iff.mp test
  have upper : evalScore t (fun _ => 3) < 0 := of_decide_eq_true hh
  obtain ⟨i,_,hmin⟩ := (Finset.univ : Finset Slot).exists_min_image (fun v => key v (d v))
    ⟨0,Finset.mem_univ _⟩
  have m (j : Slot) : key i (d i) ≤ key j (d j) := hmin j (Finset.mem_univ _)
  have eq : d i = 1 := by
    by_contra ne
    have min (j : Slot) : d i ≤ d j := by
      have h := m j
      have := i.isLt
      have := j.isLt
      unfold key at h
      omega
    have alt := of_decide_eq_true (ad i)
    change d i=1 ∨ (d i).Prime ∧ d i≠2 at alt
    have bound : 3 ≤ d i := by have := pos i; omega
    exact (not_le.mpr upper) (score_upper z (fun j => Or.inr ⟨by decide,le_trans bound (min j)⟩))
  have kid := List.all_eq_true.mp kids i (List.mem_finRange i)
  apply verify_sound t (terminal t) d ht seen pos ad z _ _ _ _ _ _ kid
  · intro j hj
    have ji : j=i := by
      by_contra ne
      exact hj (List.mem_filter.mpr ⟨List.mem_finRange j,by simp [ne]⟩)
    subst j
    simp [eq]
  · intro j _
    simpa [eq] using m j

theorem root_of_children {t : Template} (upper : evalScore t (fun _ => 3) < 0)
    (kids : ∀ i, childTest t i = true) : rootTest t = true := by
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true upper,List.all_eq_true.mpr (fun i _ => kids i)⟩

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.root_sound
