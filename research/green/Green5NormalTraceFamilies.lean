import Green5NegativeOrbitCardinality
import Green5UnipotentExclusions

/-! # Invariant product-free sets lie in the negative trace fibre -/

open scoped MatrixGroups
open Matrix Green5RegularTraceClasses Green5UnipotentOrbits Green5UnipotentExclusions
open Green5NegativeOrbitProduct Green5NegativeOrbitCardinality

namespace Green5NormalTraceFamilies

variable {K : Type*} [Field K]

def minusId (K : Type*) [Field K] : SL(2, K) := centerPoint (-1) (by ring)

theorem central_eq (x y : K) : point (-1:K) 0 (by ring) x y = minusId K := by
  apply Subtype.ext
  simp [point, minusId, centerPoint, entry]

theorem zero_vector (t : K) : negPoint t 0 0 = minusId K := by
  apply Subtype.ext
  simp [negPoint, point, minusId, centerPoint, entry]

theorem conj_central (g : SL(2, K)) : IsConj (minusId K) g ↔ g = minusId K := by
  constructor
  · intro h
    obtain ⟨x, y, _, rfl⟩ := (conj_base_iff (-1) 0 (by ring) g).mp h
    exact central_eq _ _
  · rintro rfl
    exact IsConj.refl _

theorem mem_family (t : K) (g : SL(2, K)) : g ∈ family t ↔
    g = minusId K ∨ IsConj (base (-1) t (by ring)) g := by
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    by_cases h : x ≠ 0 ∨ y ≠ 0
    · exact Or.inr ((conj_base_iff ..).2 ⟨x, y, h, rfl⟩)
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    exact Or.inl (zero_vector t)
  · rintro (rfl|hc)
    · exact ⟨(0, 0), zero_vector t⟩
    obtain ⟨x, y, _, rfl⟩ := (conj_base_iff ..).mp hc
    exact ⟨(x, y), rfl⟩

theorem invariant_family (t : K) : Invariant (family t) := by
  intro g h hc hg
  apply (mem_family t h).2
  rcases (mem_family t g).1 hg with rfl|h'
  · exact Or.inl ((conj_central h).mp hc)
  · exact Or.inr (h'.trans hc)

theorem central_free (h₂ : (2:K) ≠ 0) : IsProductFree ({minusId K} : Set SL(2, K)) := by
  apply isProductFree_iff.mpr
  simp only [Set.mem_singleton_iff, forall_eq]
  intro h
  have hh := congrArg tr h
  rw [← zero_vector (1:K), trace_mul, Green5NegativeOrbitProduct.trace_neg] at hh
  have hz : (2:K) * 2 = 0 := by linear_combination hh
  exact (mul_ne_zero h₂ h₂) hz

theorem central_invariant : Invariant ({minusId K} : Set SL(2, K)) := by
  rintro g h hh rfl
  exact (conj_central h).mp hh

variable {p : ℕ} [Fact p.Prime]

theorem small_nonzero {a : ℕ} (ha : 0<a) (hb : a<p) : (a : ZMod p) ≠ 0 := by
  intro h
  exact (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp h)).not_gt hb

theorem negative_trace (hp : 7 ≤ p) (S : Set SL(2, ZMod p)) (hs : Invariant S)
    (hf : IsProductFree S) {g} (hg : g ∈ S) :
    g = minusId (ZMod p) ∨ ∃ t : ZMod p, t ≠ 0 ∧ IsConj (base (-1) t (by ring)) g := by
  have hr := no_regular (by omega) S hs hf g hg
  have ht : tr g = 2 ∨ tr g = -2 := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hr]; norm_num)
  rcases ht with h|h
  · obtain h|⟨t, _, hc⟩ := trace_fibre 1 (by ring) g (by simpa using h)
    · exact False.elim ((one_forbidden S hf) (by simpa [h, center_one] using hg))
    · apply False.elim
      exact positive_forbidden (small_nonzero (a := 3) (by decide) (by omega))
        (small_nonzero (a := 4) (by decide) (by omega))
        (small_nonzero (a := 5) (by decide) (by omega)) S hs hf t (hs hc.symm hg)
  · exact trace_fibre (-1) (by ring) g (by simpa using h)

end Green5NormalTraceFamilies
