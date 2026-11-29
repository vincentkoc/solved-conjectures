import Green33ExactEllipseCriterion
import Green33FiniteFieldDirectionCovers
import Green33CyclicSeedFibers

/-! Opposite signs in the two torus orders q−1 and q+1 give a single
unconditional coefficient for every field order relatively prime to six. -/

open Finset Filter Green33Hyperbola
open scoped Topology Classical

namespace Green33AffineSecants

universe u

private theorem signs {q : ℕ} (h : q.Coprime 6) : q%6=1 ∨ q%6=5 := by
  have a : ¬ 2 ∣ q := fun d => by
    have := Nat.dvd_gcd d (by decide : 2 ∣ 6)
    rw [h.gcd_eq_one] at this
    omega
  have b : ¬ 3 ∣ q := fun d => by
    have := Nat.dvd_gcd d (by decide : 3 ∣ 6)
    rw [h.gcd_eq_one] at this
    omega
  omega

/-- In every sufficiently large field of order relatively prime to six, at most
(4/√6 + ε)√q points suffice for all q+1 projective directions. -/
theorem coprime_six_field_planes (ε : ℝ) (he : 0<ε) : ∀ᶠ q : ℕ+ in atTop, q.val.Coprime 6 →
    ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F=q.val →
      ∃ P : Finset (F×F), directions P=univ ∧ (P.card:ℝ)/Real.sqrt q<4/Real.sqrt 6+ε := by
  classical
  obtain ⟨A,sz,hA⟩ := Green33CyclicSeedFibers.sharp_six
  let c : ℝ := 4/Real.sqrt 6
  have coef : (A.card:ℝ)/Real.sqrt (6:ℕ+)=c := by rw [sz];rfl
  obtain ⟨L,split⟩ := eventually_atTop.mp (seed_field_planes.{u} (M:=(6:ℕ+)) hA (ε/2) (half_pos he))
  obtain ⟨K,ell⟩ := eventually_atTop.mp (seed_field_ellipses.{u} (M:=(6:ℕ+)) hA (ε/2) (half_pos he))
  change ∀ s : ℕ+, L ≤ s → 6 ∣ s.val → AllFieldSizes.{u} s ((A.card:ℝ)/Real.sqrt (6:ℕ+)) (ε/2) at split
  change ∀ s : ℕ+, K ≤ s → 6 ∣ s.val → EllipseSize.{u} s ((A.card:ℝ)/Real.sqrt (6:ℕ+)) (ε/2) at ell
  rw [coef] at split ell
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp tendsto_PNat_val_atTop_atTop
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).add (grow.const_div_atTop (1:ℝ))).sqrt.const_mul (c+ε/2)
  simp only [add_zero,Real.sqrt_one,mul_one] at lim
  filter_upwards [eventually_ge_atTop (max L K+1),
    lim.eventually_lt_const (show c+ε/2<c+ε by linarith)] with q big margin
  intro cp F _ _ size
  have lq : L.val+1≤q.val := by exact le_trans (Nat.add_le_add_right (le_max_left L K : L.val≤(max L K).val) 1) big
  have kq : K.val≤q.val+1 := by have : K.val≤(max L K).val := le_max_right ..;change (max L K).val+1≤q.val at big;omega
  have qpos : 0<(q:ℝ) := by positivity
  have upper {P : Finset (F×F)} {s : ℕ+} (ds : s.val ≤ q.val+1)
      (near : |(P.card:ℝ)/Real.sqrt s-c|<ε/2) : (P.card:ℝ)/Real.sqrt q<c+ε := by
    have hs : 0<Real.sqrt (s:ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hi := (div_lt_iff₀ hs).mp (show (P.card:ℝ)/Real.sqrt s<c+ε/2 by linarith [(abs_lt.mp near).2])
    have rat : Real.sqrt ((q:ℝ)+1)/Real.sqrt q=Real.sqrt (1+1/(q:ℝ)) := by
      rw [← Real.sqrt_div (by positivity),add_div,div_self qpos.ne']
    have bound : Real.sqrt (s:ℝ)≤Real.sqrt ((q:ℝ)+1) := Real.sqrt_le_sqrt (by exact_mod_cast ds)
    have pos : 0≤c+ε/2 := by dsimp [c];positivity
    have cmp := hi.trans_le (mul_le_mul_of_nonneg_left bound pos)
    have div := div_lt_div_of_pos_right cmp (Real.sqrt_pos.mpr qpos)
    rw [mul_div_assoc,rat] at div
    exact div.trans margin
  have cases := signs cp
  rcases cases with pos|neg
  · let s : ℕ+ := ⟨q.val-1,by have := L.pos;omega⟩
    have ss : s.val+1=q.val := by dsimp [s];omega
    obtain ⟨P,full,_,near⟩ := split s (show L.val≤q.val-1 by omega)
      (show 6 ∣ q.val-1 by omega) F (size.trans ss.symm)
    exact ⟨P,directions_full full,upper (s:=s) (by dsimp [s];omega) near⟩
  · let s : ℕ+ := ⟨q.val+1,by omega⟩
    have char : ringChar F≠2 := fun h => by
      have even := (FiniteField.even_card_iff_char_two.mp h)
      rw [size] at even
      omega
    obtain ⟨_,_,P,full,_,near⟩ := ell s kq (show 6 ∣ q.val+1 by omega) F char (by rw [size];rfl)
    exact ⟨P,full,upper (s:=s) le_rfl near⟩

/-- In particular the same bound holds along all primes. -/
theorem prime_planes (ε : ℝ) (he : 0<ε) : ∀ᶠ q : ℕ+ in atTop, ∀ h : q.val.Prime,
    letI : Fact q.val.Prime := ⟨h⟩
    ∃ P : Finset (ZMod q×ZMod q), directions P=univ ∧ (P.card:ℝ)/Real.sqrt q<4/Real.sqrt 6+ε := by
  filter_upwards [coprime_six_field_planes.{0} ε he,eventually_ge_atTop (7:ℕ+)] with q cov big
  intro prime
  let _ : Fact q.val.Prime := ⟨prime⟩
  have cp : q.val.Coprime 6 := prime.coprime_iff_not_dvd.mpr (fun d =>
    (show ¬ q.val≤6 by change 7≤q.val at big;omega) (Nat.le_of_dvd (by decide) d))
  exact cov cp (ZMod q) (ZMod.card _)

end Green33AffineSecants

#print axioms Green33AffineSecants.coprime_six_field_planes
#print axioms Green33AffineSecants.prime_planes
