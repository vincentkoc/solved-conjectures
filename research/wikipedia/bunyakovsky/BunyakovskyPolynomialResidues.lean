import FormalConjectures.Wikipedia.Bunyakovsky

/-! # Forbidden residues for polynomial values on a progression -/

open Finset Polynomial

namespace Bunyakovsky.AlmostPrimeValues

/-- The residue classes of the parameter that give a zero of f(b+Wt). -/
noncomputable def forbidden (f : ℤ[X]) (b W p : ℕ) : Finset (ZMod p) :=
  if h : p.Prime then
    let _ : Fact p.Prime := ⟨h⟩
    ((f.map (Int.castRingHom (ZMod p))).roots.toFinset).image
      (fun r ↦ (r-(b:ZMod p))/(W:ZMod p))
  else ∅

theorem forbidden_count (f : ℤ[X]) (b W p : ℕ) (hp : p.Prime) :
    (forbidden f b W p).card ≤ f.natDegree := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  rw [forbidden,dif_pos hp]
  exact card_image_le.trans ((Multiset.toFinset_card_le _).trans f.card_roots_map_le_natDegree)

theorem reduced_nonzero {f : ℤ[X]} (hs : SchinzelCondition {f}) {p : ℕ} (hp : p.Prime) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  obtain ⟨n,hn⟩ := hs p hp
  intro h
  apply hn f (mem_singleton_self f)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  change (Int.castRingHom (ZMod p)) (f.eval (n:ℤ)) = 0
  rw [← Polynomial.eval_map_apply,h]; simp

theorem hit_iff {f : ℤ[X]} (hs : SchinzelCondition {f}) {b W p n : ℕ}
    (hp : p.Prime) (hW : ¬ p ∣ W) :
    (n : ZMod p) ∈ forbidden f b W p ↔ (p : ℤ) ∣ f.eval (b+W*(n:ℤ)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hw : (W:ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hW
  let g := f.map (Int.castRingHom (ZMod p))
  have hg : g ≠ 0 := reduced_nonzero hs hp
  have ev : g.eval ((b:ZMod p)+W*n) = ((f.eval (b+W*(n:ℤ)) : ℤ) : ZMod p) := by
    simpa [g] using Polynomial.eval_map_apply (p:=f) (Int.castRingHom (ZMod p)) (b+W*(n:ℤ))
  rw [forbidden,dif_pos hp,mem_image,← ZMod.intCast_zmod_eq_zero_iff_dvd,←ev]
  constructor
  · rintro ⟨r,hr,eq⟩
    have hval : g.eval r = 0 := (Polynomial.mem_roots hg).mp (Multiset.mem_toFinset.mp hr)
    have he : r=(b:ZMod p)+W*n := by
      have := (div_eq_iff hw).mp eq
      linear_combination this
    simpa [he] using hval
  · intro h
    refine ⟨(b:ZMod p)+W*n, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr h),?_⟩
    field_simp
    ring

/-- The target used for comparison is the upstream prime-value infinitude. -/
theorem original_type : (type_of% Bunyakovsky.bunyakovsky_conjecture) ↔
    (∀ f : ℤ[X], BunyakovskyCondition f ∧ SchinzelCondition {f} →
      Infinite {n : ℕ | (f.eval (n:ℤ)).natAbs.Prime}) := Iff.rfl

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.forbidden_count
#print axioms Bunyakovsky.AlmostPrimeValues.reduced_nonzero
#print axioms Bunyakovsky.AlmostPrimeValues.hit_iff
#print axioms Bunyakovsky.AlmostPrimeValues.original_type
