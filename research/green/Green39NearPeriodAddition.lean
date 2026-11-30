import Green39TemplateBudgetScale
import Green39CyclicBoundaryCode
import Green39PrimeCompositeSeparation
import Green39EffectiveTemplatePeriods

/-! # Effective almost periods form a set of bounded doubling at the prime window -/

open Finset Real Filter Topology Green39TemplateLossProfile Green39IndependentSliceProbability
open Green39EffectiveTemplatePeriods Green39CouponWindowScale
open scoped Classical Pointwise

namespace Green39NearPeriodAddition

private theorem loss {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) :
    defect T d=(T \ (d +ᵥ T)).card := by
  have h := card_sdiff_add_card_inter T (d +ᵥ T)
  rw [card_inter_vadd] at h
  unfold defect;omega

theorem triangle {p : ℕ} (T : Finset (ZMod p)) (d e : ZMod p) :
    defect T (d+e) ≤ defect T d+defect T e := by
  simp only [loss]
  let U := d +ᵥ T
  let V := (d+e) +ᵥ T
  have incl : T \ V ⊆ (T \ U) ∪ (U \ V) := by
    intro x hx
    have a := mem_sdiff.mp hx
    by_cases h : x∈U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,a.2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨a.1,h⟩)
  have eq : U \ V = d +ᵥ (T \ (e +ᵥ T)) := by
    ext x
    obtain ⟨y,rfl⟩ : ∃ y : ZMod p, d +ᵥ y = x := ⟨x-d,by change d+(x-d)=x;abel⟩
    simp [U,V,add_vadd]
  calc
    _ ≤ _ := (card_le_card incl).trans (card_union_le ..)
    _ = _ := by rw [eq,card_vadd_finset]

theorem volume {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (L : ℕ)
    (room : 2*L≤T.card) (fit : 2*T.card≤p) :
    (near T L).card*(L+1)≤(2*L)^2 := by
  let t := T.card-2*L
  let f := fun d : ZMod p => T.addConvolution (-T) d-t
  have big (d) (hd : d∈near T L) : L+1≤f d := by
    have h := (mem_filter.mp hd).2
    change T.card-T.addConvolution (-T) d<L at h
    dsimp [f,t];omega
  have sub := sum_le_univ_sum_of_nonneg (s:=near T L) (f:=f) fun _ => Nat.zero_le _
  have bd := Green39PrimeOverlapProfile.excess hp T fit t
  have eq : T.card-t=2*L := by dsimp [t];omega
  rw [eq] at bd
  calc
    _ = ∑ _d∈near T L, (L+1) := by simp
    _ ≤ _ := sum_le_sum big
    _ ≤ _ := sub.trans bd

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

theorem sum_subset {p : ℕ} [NeZero p] (T : Finset (ZMod p)) (L : ℕ) :
    near T L+near T L ⊆ near T (2*L) := by
  intro z hz
  obtain ⟨d,hd,e,he,rfl⟩ := mem_add.mp hz
  have a := (mem_filter.mp hd).2
  have b := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,by have := triangle T d e; omega⟩

theorem small_sum {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (L : ℕ)
    (room : 4*L≤T.card) (fit : 2*T.card≤p) : (near T L+near T L).card ≤ 8*L := by
  have v := volume hp T (2*L) (by omega) fit
  have u := card_le_card (sum_subset T L)
  by_contra! bad
  have bad' : 8*L+1≤(near T (2*L)).card := by omega
  have h := Nat.mul_le_mul_right (2*L+1) bad'
  nlinarith only [h,v]

/-- Both size estimates hold for the same set of effective periods. In particular
the doubling constant depends only on the window offset and the required confidence. -/
theorem many_with_small_sum (c ρ : ℝ) (rp : 0<ρ) : ∃ D : ℕ, 0<D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (p : ℕ) [NeZero p], p.Prime → p.sqrt=k → ∀ T : Finset (ZMod p),
    (T.card:ℝ) ≤ k*(log k+c) → ρ≤chance (fun A => A+T=univ) k →
      let H := near T (D*k)
      (ρ*exp (-c)/4)*k ≤ H.card ∧ (H+H).card ≤ 8*D*k := by
  obtain ⟨D,pos,manyD⟩ := many c ρ rp
  let b := fun k : ℕ => (4*(D:ℝ))*(k:ℝ)
  have below : Tendsto (fun k : ℕ => b k/(k:ℝ)-log k) atTop atBot := by
    have h := (tendsto_neg_atTop_atBot.comp log_top).atBot_add (tendsto_const_nhds (x:=4*(D:ℝ)))
    apply (show Tendsto (fun k : ℕ => -log k+4*(D:ℝ)) atTop atBot from h).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k kpos
    have nonzero : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
    simp [b,nonzero];ring
  have short := Green39PrimeCompositeSeparation.vanishing below rp
  refine ⟨D,pos,?_⟩
  filter_upwards [manyD,short,Green39TemplateBudgetScale.range_budget c] with k manyK shortK ⟨_,_,half⟩
  intro p inst hp root T size win
  have room : 4*(D*k)≤T.card := by
    by_contra! tiny
    have sm : (T.card:ℝ)≤b k := by dsimp [b];exact_mod_cast (show T.card≤4*D*k by simpa [Nat.mul_assoc] using tiny.le)
    exact (shortK p hp root T sm).not_ge win
  have limit : T.card ≤ Green39TemplateBudgetScale.budget c k := Nat.le_floor size
  have sq : k^2≤p := root ▸ Nat.sqrt_le' p
  have sum := small_sum hp T (D*k) room (by omega)
  exact ⟨manyK p hp root T size win,by simpa [Nat.mul_assoc] using sum⟩

#print axioms many_with_small_sum
#print axioms triangle
#print axioms small_sum

end Green39NearPeriodAddition
