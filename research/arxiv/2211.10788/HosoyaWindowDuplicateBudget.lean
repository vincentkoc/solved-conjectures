import HosoyaWindowAnchorProduct
import HosoyaExceptionalValuationMass

/-! A quadratic-in-width logarithmic budget for all duplicate valuations
in any translate of a two-diagonal window. -/
namespace Arxiv.«2211.10788».WindowRank
open Finset WindowValuations HosoyaNeighbor
noncomputable section
open scoped Classical

theorem positive_value (u : Site) : 0 < WindowValuations.val u := by
  have h := u.1.supportBounds.lower u.2
  by_contra! le;change u.1.value u.2≤0 at le
  simp [Nat.eq_zero_of_le_zero le] at h

theorem window_remaining {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) :
    RemainingBound T WindowValuations.val (shiftDetProduct H^2) := by
  intro ne p _
  obtain ⟨u,hu,largest⟩ := T.exists_max_image (fun v => (WindowValuations.val v).factorization p) ne
  let g (v : Site) := (WindowValuations.val u).gcd (WindowValuations.val v)
  have nz (v : Site) (_ : v∈T.erase u) : g v≠0 := (Nat.gcd_pos_of_pos_left _ (positive_value u)).ne'
  have limit := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr nz)
    (pow_ne_zero _ (shiftDetProduct_pos H).ne')).mpr (anchor_gcd_product T sub u hu) p
  rw [Nat.factorization_prod_apply nz] at limit
  refine ⟨u,hu,le_trans (le_of_eq ?_) limit⟩
  apply sum_congr rfl
  intro v hv
  change _=((WindowValuations.val u).gcd (WindowValuations.val v)).factorization p
  rw [Nat.factorization_gcd (positive_value u).ne' (positive_value v).ne']
  change _=min _ _
  rw [min_eq_right (largest v (mem_erase.mp hv).2)]

theorem window_lcm {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) :
    (∏ u∈T,WindowValuations.val u)∣T.lcm WindowValuations.val*shiftDetProduct H^2 :=
  product_dvd_lcm_mul T _ _ (pow_ne_zero _ (shiftDetProduct_pos H).ne')
    (fun u _ => (positive_value u).ne') (window_remaining T sub)

theorem exceptional_budget {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) :
    n*(exceptional T WindowValuations.val).card ≤ 32*(H+1)*(H+10) := by
  let E := exceptional T WindowValuations.val
  have subE : E⊆T := filter_subset ..
  have lower (u : Site) (h : u∈E) : 2^n≤WindowValuations.val u^2 :=
    (Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp (mem_product.mp (sub (subE h))).2).1).trans
      (u.1.supportBounds.lower u.2)
  have a := prod_le_prod' lower
  rw [prod_const,←pow_mul,prod_pow] at a
  have div := exceptional_product_dvd T WindowValuations.val _ (pow_ne_zero 2 (shiftDetProduct_pos H).ne')
    (fun u _ => (positive_value u).ne') (window_remaining T sub)
  have le := Nat.le_of_dvd (pow_pos (pow_pos (shiftDetProduct_pos H) 2) 2) div
  have high := (Nat.pow_le_pow_left le 2).trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (shiftDetProduct_le H) 2) 2) 2)
  simp only [←pow_mul] at high
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  exact (a.trans high).trans_eq (by congr 1;ring)

#print axioms window_lcm
#print axioms exceptional_budget
end
end Arxiv.«2211.10788».WindowRank
