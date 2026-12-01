import Green23PrimitiveChartCriterion

/-! Which fixed unit classes contain both legs of a primitive Pythagorean triple? -/

namespace Green23FixedLegResidue

open Green23ResidueCharts Green23PrimitiveChartCriterion Green23CoprimeParameterLifts

def RootClass {R : Type*} [CommRing R] (r : R) : Prop :=
  ∃ a : R, a^2 = 2 ∧ ∃ u : Rˣ, r = 2*(1+a)*(u:R)^2

theorem root_class_of_chart {R : Type*} [CommRing R] {r a b : R} (hr : IsUnit r)
    (ex : a^2-b^2=r) (ey : 2*a*b=r) : RootClass r := by
  have hb : IsUnit b := isUnit_of_mul_isUnit_right (ey.symm ▸ hr)
  obtain ⟨u, rfl⟩ := hb
  let t := a*(↑(u⁻¹):R)
  have cancel : t*(u:R) = a := by simp [t, mul_assoc]
  have diff : t^2-2*t-1=0 := by
    apply (u.isUnit.pow 2).mul_left_cancel
    rw [mul_zero]
    calc
      _ = (t*(u:R))^2-(u:R)^2-2*(t*(u:R))*(u:R) := by ring
      _ = 0 := by rw [cancel]; linear_combination ex-ey
  exact ⟨t-1,by linear_combination diff,u,by rw [← ey, ← cancel]; ring⟩

theorem parity_representative {q : ℕ} (hq : 0 < q) (ho : (2:ℕ).Coprime q)
    (x : ZMod q) (e : ℕ) : ∃ u : Fin (2*q), u.val ≡ e [MOD 2] ∧ (u.val : ZMod q) = x := by
  have : NeZero q := ⟨hq.ne'⟩
  let w := Nat.chineseRemainder ho e x.val
  refine ⟨⟨w.val, Nat.chineseRemainder_lt_mul ho _ _ (by decide) hq.ne'⟩, w.property.1, ?_⟩
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr w.property.2

theorem chart_of_root_class {q : ℕ} (hq : 0 < q) (ho : (2:ℕ).Coprime q) {r : ZMod q}
    (h : RootClass r) : Tested (fun x y ↦ x = r ∧ y = r) := by
  obtain ⟨a,ha,b,hr⟩ := h
  obtain ⟨u,hu,eu⟩ := parity_representative hq ho ((1+a)*(b : ZMod q)) 0
  obtain ⟨v,hv,ev⟩ := parity_representative hq ho (b : ZMod q) 1
  have vg : v.val.Coprime q := (ZMod.isUnit_iff_coprime ..).mp (ev.symm ▸ b.isUnit)
  refine ⟨u,v,⟨?_,?_⟩,Or.inl ⟨?_,?_⟩⟩
  · intro p hp hd _ hvp
    rcases hp.dvd_mul.mp hd with d|d
    · have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d
      subst p
      exact Nat.prime_two.not_dvd_one ((hv.dvd_iff (dvd_refl 2)).mp hvp)
    · exact hp.not_dvd_one (vg.gcd_eq_one ▸ Nat.dvd_gcd hvp d)
  · change u.val % 2 = 0 % 2 at hu
    change v.val % 2 = 1 % 2 at hv
    omega
  · rw [eu,ev,hr]; linear_combination (b:ZMod q)^2 * ha
  · rw [eu,ev,hr]; ring

theorem fixed_unit_class {q : ℕ} (hq : 0 < q) (ho : (2:ℕ).Coprime q) {r : ZMod q}
    (hr : IsUnit r) : Occurs (fun x y ↦ x = r ∧ y = r) 0 ↔ RootClass r := by
  constructor
  · intro h
    obtain ⟨u,v,_,he|he⟩ := reduce_pair hq h
    · exact root_class_of_chart hr he.1 he.2
    · exact root_class_of_chart hr he.2 he.1
  · intro h
    exact realize_chart hq (chart_of_root_class hq ho h) 0

theorem fixed_unit_arbitrarily_large {q : ℕ} (hq : 0 < q) (ho : (2:ℕ).Coprime q)
    {r : ZMod q} (hr : IsUnit r) : RootClass r ↔ ∀ B, Occurs (fun x y ↦ x = r ∧ y = r) B :=
  ⟨fun h ↦ realize_chart hq (chart_of_root_class hq ho h),fun h ↦ (fixed_unit_class hq ho hr).mp (h 0)⟩

end Green23FixedLegResidue
