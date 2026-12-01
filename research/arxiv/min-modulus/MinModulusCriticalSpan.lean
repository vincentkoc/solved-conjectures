import MinModulusCriticalRigidity

/-! A finite family of column patterns isolates every admissible row in a linear span. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

def GoodColumns {r n p : ℕ} (v : Fin r → Fin n → ZMod p) : Prop :=
  (∀ j, ∀ a ∈ ({1,-1,2} : Finset (ZMod p)), ∃ k, ∀ i, v i k = if i = j then a else 0) ∧
  ∃ k, ∀ i, v i k = -1

theorem span_rigidity {p n r : ℕ} (hp : 2*n+r+4 < p) (v : Fin r → Fin n → ZMod p)
    (pattern : GoodColumns v) (c : Fin r → ZMod p)
    (ok : ∀ k, Admissible p n (∑ i, c i * v i k)) :
    (∀ i, c i = 0) ∨ ∃ j, ∀ i, c i = if i = j then 1 else 0 := by
  have test (j : Fin r) (a : ZMod p) (ha : a ∈ ({1,-1,2} : Finset (ZMod p))) :
      Admissible p n (c j * a) := by
    obtain ⟨k, hk⟩ := pattern.1 j a ha
    simpa [hk, mul_ite] using ok k
  apply at_most_one c hp
  · intro j; simpa using test j 1 (by simp)
  · intro j; simpa using test j (-1) (by simp)
  · intro j; simpa [mul_two] using test j 2 (by simp)
  · obtain ⟨k, hk⟩ := pattern.2
    simpa [hk, Finset.sum_neg_distrib] using ok k

theorem no_extra_row {p n r : ℕ} (hp : 2*n+r+4 < p) (v : Fin r → Fin n → ZMod p)
    (pattern : GoodColumns v) (w : Fin n → ZMod p) (hw : ∀ k, Admissible p n (w k))
    (c : Fin r → ZMod p) (hc : ∀ k, w k = ∑ i, c i * v i k) :
    w = 0 ∨ ∃ j, w = v j := by
  obtain all | ⟨j,hj⟩ := span_rigidity hp v pattern c (fun k => hc k ▸ hw k)
  · left; ext k; simp [hc, all]
  · right; refine ⟨j, ?_⟩; ext k
    simp [hc, hj, ite_mul]

#print axioms Arxiv.«2607.08366».CriticalProfiles.span_rigidity
#print axioms Arxiv.«2607.08366».CriticalProfiles.no_extra_row

end Arxiv.«2607.08366».CriticalProfiles
