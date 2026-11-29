import Green33HyperbolaDirectionCriterion

/-! Unconditional size estimates for every finite field, using its cyclic unit group. -/

open Finset Filter Green33StrictReduction
open scoped Topology Classical

namespace Green33Hyperbola

universe u

/-- Every finite field of size N+1 admits the same transfer from a strict cyclic seed. -/
theorem field_plane {N : ℕ+} {A : Finset (ZMod N)} (full : StrictCover A)
    (F : Type u) [Field F] [Fintype F] (q : Fintype.card F=N.val+1) :
    ∃ P : Finset (F × F), AllDirections P ∧ (outliers P).card ≤ 1 ∧
      A.card ≤ P.card ∧ P.card ≤ A.card+1 := by
  classical
  let e : ZMod N ≃+ Additive Fˣ := addEquivOfAddCyclicCardEq (by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,
      Fintype.card_congr (Additive.toMul : Additive Fˣ ≃ Fˣ),Fintype.card_units,q]
    omega)
  let u := e.toEquiv.trans Additive.toMul
  let S := A.map u.toEmbedding
  have H (t : Fˣ) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x*y=t := by
    obtain ⟨a,ha,b,hb,hn,hs⟩ := full (u.symm t)
    refine ⟨_,mem_map.mpr ⟨a,ha,rfl⟩,_,mem_map.mpr ⟨b,hb,rfl⟩,fun eq => hn (u.injective eq),?_⟩
    change u a*u b=t
    have sum : u (a+b)=u a*u b := e.map_add a b
    rw [← sum,hs,Equiv.apply_symm_apply]
  obtain ⟨P,hP,sub,sz,off⟩ := one_corner S H
  have lower := card_le_card sub
  rw [card_image_of_injective _ point_injective] at lower
  exact ⟨P,hP,off,by simpa [S] using lower,by simpa [S] using sz⟩

/-- Normalize the size against the field’s multiplicative period. -/
def AllFieldSizes (N : ℕ+) (r ε : ℝ) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F=N.val+1 →
    ∃ P : Finset (F × F), AllDirections P ∧ (outliers P).card ≤ 1 ∧
      |(P.card:ℝ)/Real.sqrt N-r| < ε

private theorem transfer_eventually {r : ℝ} {D : ℕ+ → Prop}
    (seeds : ∀ η : ℝ, 0<η → ∀ᶠ N : ℕ+ in atTop, D N →
      ∃ A : Finset (ZMod N), StrictCover A ∧ |(A.card:ℝ)/Real.sqrt N-r|<η)
    (ε : ℝ) (hε : 0<ε) : ∀ᶠ N : ℕ+ in atTop, D N → AllFieldSizes.{u} N r ε := by
  have grow := Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp tendsto_PNat_val_atTop_atTop)
  filter_upwards [seeds _ (half_pos hε),
    (grow.const_div_atTop (1:ℝ)).eventually_lt_const (half_pos hε)] with N hN small
  intro hD F _ _ q
  obtain ⟨A,hA,near⟩ := hN hD
  obtain ⟨P,hP,off,lo,hi⟩ := field_plane hA F q
  have hn : 0 ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
  have low := div_le_div_of_nonneg_right (show (A.card:ℝ)≤P.card by exact_mod_cast lo) hn
  have high := div_le_div_of_nonneg_right (show (P.card:ℝ)≤A.card+1 by exact_mod_cast hi) hn
  rw [add_div] at high
  obtain ⟨l,h⟩ := abs_lt.mp near
  change 1/Real.sqrt (N:ℝ)<ε/2 at small
  exact ⟨P,hP,off,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

/-- A given finite strict seed works on all large finite-field orders q congruent to 1 modulo M. -/
theorem seed_field_planes {M : ℕ+} {A : Finset (ZMod M)} (full : StrictCover A)
    (ε : ℝ) (hε : 0<ε) : ∀ᶠ N : ℕ+ in atTop, M.val ∣ N.val →
      AllFieldSizes.{u} N ((A.card:ℝ)/Real.sqrt M) ε :=
  transfer_eventually (Green33SeedMultiples.seed_ratio full) ε hε

theorem lewis_field_planes (ε : ℝ) (hε : 0<ε) : ∀ᶠ N : ℕ+ in atTop, 130 ∣ N.val →
    AllFieldSizes.{u} N (18/Real.sqrt 130) ε :=
  transfer_eventually Green33SeedMultiples.quartic_multiples ε hε

/-- At every sufficiently large prime power q, coefficient √3 suffices. -/
theorem all_field_planes (ε : ℝ) (hε : 0<ε) : ∀ᶠ N : ℕ+ in atTop,
    AllFieldSizes.{u} N (Real.sqrt 3) ε := by
  apply (transfer_eventually (D:=fun _ => True) (r:=Real.sqrt 3) ?_ ε hε).mono
    (fun N H => H trivial)
  intro η hη
  filter_upwards [Green33AllModulusHexagon.all_moduli η hη] with N hN
  intro _
  obtain ⟨p,R,full,_,sz⟩ := hN
  exact ⟨_,full,sz⟩

end Green33Hyperbola

#print axioms Green33Hyperbola.field_plane
#print axioms Green33Hyperbola.seed_field_planes
#print axioms Green33Hyperbola.lewis_field_planes
#print axioms Green33Hyperbola.all_field_planes
