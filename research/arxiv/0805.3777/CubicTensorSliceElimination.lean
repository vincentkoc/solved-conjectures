import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! Coordinate presentations of three-tensors and elimination of a nonzero slice. -/

set_option pp.fullNames true

namespace Arxiv.«0805.3777».ExteriorRank

def Presented {I J K : Type*} (T : I → J → K → ℂ) (r : ℕ) : Prop :=
  ∃ (a : Fin r → I → ℂ) (b : Fin r → J → ℂ) (c : Fin r → K → ℂ),
    ∀ i j k, T i j k = ∑ t, a t i * b t j * c t k

theorem rotate {I J K : Type*} {T : I → J → K → ℂ} {r : ℕ} (h : Presented T r) :
    Presented (fun j k i => T i j k) r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨b,c,a,fun j k i => ?_⟩
  dsimp only
  rw [h]
  exact Finset.sum_congr rfl (fun t _ => by ring)

theorem positive_size {I J K : Type*} {T : I → J → K → ℂ} {r : ℕ}
    (h : Presented T r) {u : I} {v : J} {w : K} (hn : T u v w ≠ 0) : 0 < r := by
  by_contra! hr
  obtain rfl : r=0 := by omega
  obtain ⟨a,b,c,h⟩ := h
  exact hn (by simpa using h u v w)

theorem substitute {I J K L : Type*} {T : I → J → K → ℂ} {r : ℕ}
    (h : Presented T (r+1)) (s : L → I) {u : I} {v : J} {w : K}
    (hn : T u v w ≠ 0) :
    ∃ d : L → ℂ, Presented (fun i j k => T (s i) j k - d i * T u j k) r := by
  classical
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨p,hp⟩ : ∃ p, a p u ≠ 0 := by
    by_contra! ha
    exact hn (by simp [h,ha])
  let d (i : L) := a p (s i) / a p u
  refine ⟨d,fun t i => a (p.succAbove t) (s i) - d i * a (p.succAbove t) u,
    fun t => b (p.succAbove t),fun t => c (p.succAbove t),fun i j k => ?_⟩
  dsimp only
  rw [h (s i) j k,h u j k,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succAbove _ p]
  have hz : a p (s i) - d i * a p u = 0 := by simp [d,hp]
  have he : a p (s i) * b p j * c p k - d i * (a p u * b p j * c p k) = 0 := by
    linear_combination (b p j * c p k) * hz
  rw [he,zero_add]
  exact Finset.sum_congr rfl (fun t _ => by ring)

#print axioms Arxiv.«0805.3777».ExteriorRank.rotate
#print axioms Arxiv.«0805.3777».ExteriorRank.positive_size
#print axioms Arxiv.«0805.3777».ExteriorRank.substitute

end Arxiv.«0805.3777».ExteriorRank
