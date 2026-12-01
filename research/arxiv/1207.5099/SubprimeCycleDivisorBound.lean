import SubprimeCycleTrace
import SubprimeReciprocalProductHeight

/-! Effective product bound for the divisors in a fixed returning transfer word. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

theorem transfer_product_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (hd : ∀ i, 0 < d i) {s : List ι} (hs : s.Nodup) (len : 2 ≤ s.length)
    (all : ∀ i, i ∈ s) {z : ℚ × ℚ} (hx : z.1 ≠ 0) (hz : (matrixOf d s).act z=z) :
    (∏ i, d i) ≤ (2^(s.length+1)+2)^(2^Fintype.card ι) := by
  classical
  let l := closedPaths s
  let U (t : Fin l.length) := l[t.val]
  have cover (i : ι) : ∃ t, i ∈ U t := by
    obtain ⟨v,hv,hi⟩ := closedPaths_cover len (all i)
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hv
    exact ⟨⟨j,hj⟩, by simpa [U,l,eq] using hi⟩
  have total : ∑ t, (1 : ℚ) / (∏ j ∈ U t, d j : ℕ) = 1 := by
    change ∑ t : Fin l.length, weight d l[t.val] = 1
    rw [← Fin.sum_ofFn, List.ofFn_getElem_eq_map]
    exact closedPaths_mass d hs hx hz
  have bound := product_height d U hd cover total
  simp only [Fintype.card_fin] at bound
  have positive : 0 < l.length := by
    by_contra! hn
    have hem : l = [] := List.length_eq_zero_iff.mp (by omega)
    have h := closedPaths_mass d hs hx hz
    change mass d l = 1 at h
    simp [hem,mass] at h
  exact (Nat.le_mul_of_pos_left _ positive).trans (bound.trans
    (Nat.pow_le_pow_left (closedPaths_length s) _))

#print axioms Arxiv.«1207.5099».CycleHeight.transfer_product_bound

end Arxiv.«1207.5099».CycleHeight
