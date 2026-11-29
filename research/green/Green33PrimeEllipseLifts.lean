import Green33PrimeHyperbolaCovers
import Green33EllipseOutlierBudget
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Lift a strict seed of order M to exact direction sets on nonsplit conics
in prime planes with p congruent to −1 modulo M. -/

open Finset Filter Green33StrictReduction Green33Hyperbola Green33NormOne
open scoped Topology Classical

namespace Green33AffineSecants

/-- Choose p>2 with M dividing the full order p+1 of the nonsplit torus. -/
theorem prime_ellipse_multiple (M L : ℕ+) :
    ∃ Q : PrimePeriod, L≤Q.period ∧ 2<Q.period.val+1 ∧ M.val ∣ Q.period.val+2 := by
  obtain ⟨p,big,prime,res⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_neg_one : IsUnit (-1:ZMod M)) (L.val+2)
  have eq : p-1+1=p := by omega
  let Q : PrimePeriod := ⟨⟨p-1,by omega⟩,eq ▸ prime⟩
  have dvd := (ZMod.natCast_eq_zero_iff (p+1) M.val).mp (by push_cast;rw [res];simp)
  exact ⟨Q,show L.val≤p-1 by omega,show 2<p-1+1 by omega,show M.val ∣ p-1+2 by rwa [show p-1+2=p+1 by omega]⟩

universe u

/-- N is the size q+1 of the norm-one group. -/
def EllipseSize (N : ℕ+) (r ε : ℝ) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F], ringChar F≠2 → N.val=Fintype.card F+1 →
    ∃ D : F, (∀ t, t^2≠D) ∧ ∃ P : Finset (F×F), directions P=univ ∧
      (∀ z∈P, z.1^2-D*z.2^2=1) ∧ |(P.card:ℝ)/Real.sqrt N-r|<ε

/-- All odd finite fields in the negative-one congruence class work. -/
theorem seed_field_ellipses {M : ℕ+} {A : Finset (ZMod M)} (hA : StrictCover A)
    (ε : ℝ) (he : 0<ε) : ∀ᶠ N : ℕ+ in atTop, M.val ∣ N.val →
      EllipseSize.{u} N ((A.card:ℝ)/Real.sqrt M) ε := by
  filter_upwards [Green33SeedMultiples.seed_ratio hA ε he] with N seeds
  intro dvd F _ _ char ord
  obtain ⟨T,cov,near⟩ := seeds dvd
  obtain ⟨D,ns⟩ := FiniteField.exists_nonsquare char
  have ns' : ∀ t : F,t^2≠D := fun t ht => ns ⟨t,by simpa [sq] using ht.symm⟩
  let _ : Fact (∀ t : F, t^2≠D+0*t) := ⟨by simpa using ns'⟩
  obtain ⟨P,sz,allD,on⟩ := ellipse_cover D (Ring.two_ne_zero char) ord cov
  exact ⟨D,ns',P,allD,on,sz ▸ near⟩

theorem lewis_field_ellipses (ε : ℝ) (he : 0<ε) : ∀ᶠ N : ℕ+ in atTop, 130 ∣ N.val →
    EllipseSize.{u} N (18/Real.sqrt 130) ε := by
  simpa [Green33QuarticSeed.seed_card] using
    seed_field_ellipses.{u} (M:=(130:ℕ+)) Green33QuarticSeed.seed_strict ε he

/-- Every strict cyclic seed gives exact covers on ellipses in every sufficiently
large odd prime plane in its negative-one residue class. -/
theorem seed_prime_ellipses {M : ℕ+} {A : Finset (ZMod M)} (full : StrictCover A)
    (ε : ℝ) (he : 0<ε) : ∀ᶠ N : ℕ+ in atTop, M.val ∣ N.val+2 →
      ∀ h : (N.val+1).Prime, letI : Fact (N.val+1).Prime := ⟨h⟩
      ∃ D : PrimeField N, (∀ t, t^2≠D) ∧ ∃ P : Finset (PrimeField N × PrimeField N),
        directions P=univ ∧ (∀ z∈P,z.1^2-D*z.2^2=1) ∧
        |(P.card:ℝ)/Real.sqrt ((N:ℝ)+2)-(A.card:ℝ)/Real.sqrt M|<ε := by
  classical
  obtain ⟨L,large⟩ := eventually_atTop.mp (seed_field_ellipses.{0} full ε he)
  filter_upwards [eventually_ge_atTop (max L (2:ℕ+))] with N big
  intro dvd prime
  let _ : Fact (N.val+1).Prime := ⟨prime⟩
  let B : ℕ+ := ⟨N.val+2,by omega⟩
  have n2 : 2≤N.val := le_trans (le_max_right L (2:ℕ+)) big
  have size : L≤B := (le_trans (le_max_left L (2:ℕ+)) big).trans (show N.val≤N.val+2 by omega)
  have char : ringChar (PrimeField N)≠2 := by rw [ZMod.ringChar_zmod_n];omega
  have h := large B size dvd (PrimeField N) char (by rw [ZMod.card];rfl)
  simpa [B] using h

end Green33AffineSecants

#print axioms Green33AffineSecants.prime_ellipse_multiple
#print axioms Green33AffineSecants.seed_field_ellipses
#print axioms Green33AffineSecants.lewis_field_ellipses
#print axioms Green33AffineSecants.seed_prime_ellipses
