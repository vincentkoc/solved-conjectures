import Green33DistinctSecantBudget
import Green33EvenSpaceParabola

/-! # Sharp direction-set sizes uniformly in even affine dimension -/

open Finset Filter Topology Green33AllOddBinaryBases Green33EvenSpaceParabola
  Green33DistinctSecantBudget
open scoped Classical

namespace Green33EvenSpaceDirectionLimit

theorem lower (s : ℕ) (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (P : Finset (Space F (Fin s → F))) (h : AllLines P) :
    2*(Fintype.card F)^(2*s+1) ≤ P.card^2 := by
  have H := all_directions_bound P h
  let q:=Fintype.card F
  have hv : Nat.card (Space F (Fin s → F))=q^(2*s+1)*q := by
    simp [Space,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_pi,q,←pow_add,←pow_succ]
    ring
  rw [hv,Nat.card_eq_fintype_card] at H
  have qq : 1 < q := Fintype.one_lt_card
  have hl : q^(2*s+1) ≤ P.card.choose 2 := by
    by_contra! hi
    have leq := Nat.mul_le_mul_left (P.card.choose 2) (Nat.sub_le q 1)
    change q^(2*s+1)*q ≤ P.card.choose 2*(q-1)+1 at H
    nlinarith [Nat.mul_le_mul_right q (show P.card.choose 2+1≤q^(2*s+1) from hi)]
  apply (Nat.mul_le_mul_left 2 hl).trans
  rw [Nat.choose_two_right]
  nlinarith [Nat.mul_div_le (P.card*(P.card-1)) 2,Nat.mul_le_mul_left P.card (Nat.sub_le P.card 1)]

private lemma scale (m s : ℕ) :
    ((2:ℕ)^(index m s+1))^2=2*((2:ℕ)^(2*m+1))^(2*s+1) := by
  rw [←pow_mul,←pow_mul,←pow_succ']
  congr 1
  unfold index
  ring

/-- Uniformly in all even dimensions 2s+2, the counting normalization
is attained asymptotically as the odd degree of the binary field grows. -/
theorem uniform_optimum (ε : ℝ) (he : 0<ε) : ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
    ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F=2^(2*m+1) →
      (∀ P : Finset (Space F (Fin s → F)), AllLines P → 2^(index m s+1) ≤ P.card) ∧
      ∃ P : Finset (Space F (Fin s → F)), AllLines P ∧
        (P.card:ℝ) ≤ (1+ε)*2^(index m s+1) := by
  have half : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (odd_minimum_limit.eventually_lt_const (show 1<1+ε/2 by linarith))
  have tiny : Tendsto (fun m : ℕ => (4:ℝ)/2^(m+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
      (tendsto_add_atTop_nat 1))
  filter_upwards [eventually_ge_atTop N,tiny.eventually_lt_const half] with m hm hsmall
  intro s F _ _ _ ord
  constructor
  · intro P hP
    have lb := lower s F P hP
    rw [ord,←scale] at lb
    exact Nat.pow_le_pow_iff_left (by decide : 2≠0) |>.mp lb
  · obtain ⟨P,hP,hcard⟩ := binary_field_upper m s F ord
    refine ⟨P,hP,?_⟩
    have hmin := hN (index m s) (hm.trans (Nat.le_add_right ..))
    have hmin' := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(index m s+1))).mp hmin
    have ht := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(m+1))).mp hsmall
    rw [ord] at hcard
    have hb : (P.card:ℝ) ≤ oddMinimum (index m s)+4*((2:ℝ)^(2*m+1))^s := by exact_mod_cast hcard
    have hs : (2:ℝ)^(index m s+1) = 2^(m+1)*((2:ℝ)^(2*m+1))^s := by
      rw [←pow_mul,←pow_add]; congr 1; unfold index; omega
    have hr := mul_le_mul_of_nonneg_right ht.le (show 0≤((2:ℝ)^(2*m+1))^s by positivity)
    rw [hs] at hmin' ⊢
    linarith

#print axioms lower
#print axioms uniform_optimum
end Green33EvenSpaceDirectionLimit
