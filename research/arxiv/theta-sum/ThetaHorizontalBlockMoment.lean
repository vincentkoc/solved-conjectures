import ThetaHorizontalUnitWave
import ThetaPointwiseOrders

/-! Fourth moments on reduced classes, retaining a lower cutoff on the denominators. -/
namespace Arxiv.«2501.03234».ThetaHorizontalBlockMoment
open Finset ThetaHorizontalCollisions ThetaHorizontalFourthMoment ThetaHorizontalUnitWave
noncomputable section

def divisorMax (N : ℕ) := (range (N^4+1)).sup (fun t => t.divisors.card)

theorem divisor_max_le {ε : ℝ} (hε : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ N : ℕ,0<N →
    (divisorMax N:ℝ)≤C*(N:ℝ)^ε := by
  obtain ⟨C,hC,H⟩ := ThetaPointwiseOrders.divisor_bound (show 0<ε/4 by linarith)
  refine ⟨C,hC,?_⟩
  intro N hN
  have h : ∀ t∈range (N^4+1),(t.divisors.card:ℝ)≤C*(N:ℝ)^ε := by
    intro t ht
    by_cases hz : t=0
    · subst t;simp
      positivity
    · apply (H t (Nat.pos_of_ne_zero hz)).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      calc
        (t:ℝ)^(ε/4) ≤ ((N:ℝ)^4)^(ε/4) := by
          apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by linarith)
          exact_mod_cast (show t≤N^4 by simpa only [mem_range,Nat.lt_succ_iff] using ht)
        _ = _ := by rw [←Real.rpow_natCast (N:ℝ) 4,←Real.rpow_mul (Nat.cast_nonneg _)];congr 1;ring
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup (s:=range (N^4+1)) (f:=fun t => t.divisors.card)
    (nonempty_range_iff.mpr (by omega))
  exact (show (divisorMax N:ℝ)=(t.divisors.card:ℝ) by exact_mod_cast he).le.trans (h t ht)

theorem lift_bound {L j D : ℕ} (hL : 0<L) (hD : 0<D) {x y : ℕ}
    (hx : D<x) (hy : D<y) (hdx : 4*x∣L) (hdy : 4*y∣L) :
    total L j (x,y)/L<2*j/D+1 := by
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le hD).mpr
  apply Nat.le_of_mul_le_mul_right (c:=L) _ hL
  have Hx := (Nat.mul_le_mul_left (freq L j x) (show D≤4*x by omega)).trans_eq (clear hdx)
  have Hy := (Nat.mul_le_mul_left (freq L j y) (show D≤4*y by omega)).trans_eq (clear hdy)
  have H := Nat.mul_le_mul_right D (Nat.div_mul_le_self (total L j (x,y)) L)
  change (total L j (x,y)/L*D)*L≤2*j*L
  calc
    _ = (total L j (x,y)/L*L)*D := by ring
    _ ≤ total L j (x,y)*D := H
    _ = freq L j x*D+freq L j y*D := by simp [total,add_mul]
    _ ≤ j*L+j*L := Nat.add_le_add Hx Hy
    _ = _ := by ring

theorem unit_moment {L : ℕ} [NeZero L] {j D N : ℕ} (hj : 0<j) (hD : 0<D)
    (s : Finset ℕ) (hs : s⊆Ioc D N) (hd : ∀ d∈s,4*d∣L) :
    (∑ u : (ZMod L)ˣ,‖wave s j (parameter u)‖^4)≤
      (L:ℝ)*(N:ℝ)^2*(divisorMax N)*(2*j/D+1:ℕ) := by
  have H (z : ZMod L) : count s j z≤divisorMax N*(2*j/D+1) := by
    rw [count_eq]
    apply cyclic_bound (NeZero.pos _) hj (fun d h => hD.trans (mem_Ioc.mp (hs h)).1) hd
    · rintro ⟨x,y⟩ hv
      obtain ⟨hx,hy⟩ := mem_product.mp hv
      exact lift_bound (NeZero.pos _) hD (mem_Ioc.mp (hs hx)).1 (mem_Ioc.mp (hs hy)).1 (hd _ hx) (hd _ hy)
    · intro x hx y hy
      unfold divisorMax
      apply le_sup (f:=fun t : ℕ => t.divisors.card) (b:=(x*y)^2)
      apply mem_range.mpr
      have hv := Nat.mul_le_mul (mem_Ioc.mp (hs hx)).2 (mem_Ioc.mp (hs hy)).2
      have HH := Nat.pow_le_pow_left hv 2
      rw [show N^4=(N*N)^2 by ring]
      omega
  have hcard : s.card≤N := (card_le_card hs).trans (by simp)
  have hsub : (∑ u : (ZMod L)ˣ,‖wave s j (parameter u)‖^4)≤∑ t : ZMod L,‖wave s j t‖^4 := by
    rw [←sum_image (f:=fun t : ZMod L => ‖wave s j t‖^4) (g:=parameter) injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
  apply hsub.trans ((bound H).trans ?_)
  push_cast
  rw [mul_assoc ((L:ℝ)*(N:ℝ)^2)]
  gcongr

#print axioms divisor_max_le
#print axioms unit_moment
end
end Arxiv.«2501.03234».ThetaHorizontalBlockMoment
