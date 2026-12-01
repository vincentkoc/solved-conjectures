import Green23CoprimeParameterLifts

/-! Finite Euclidean parameter classes for prescribed residues of primitive legs. -/

namespace Green23ResidueCharts

open Green23CoprimeParameterLifts

def Valid {m : ℕ} (u v : Fin (2*m)) : Prop :=
  LocallyCoprime (2*m) u.val v.val ∧ u.val % 2 ≠ v.val % 2

def Tested {m : ℕ} (P : ZMod m → ZMod m → Prop) : Prop :=
  ∃ u v : Fin (2*m), Valid u v ∧
    (P ((u.val : ZMod m)^2-v.val^2) (2*u.val*v.val) ∨
     P (2*u.val*v.val) ((u.val : ZMod m)^2-v.val^2))

def Occurs {m : ℕ} (P : ZMod m → ZMod m → Prop) (B : ℕ) : Prop :=
  ∃ x y : ℕ, B < x ∧ B < y ∧ x.Coprime y ∧ IsSquare (x^2+y^2) ∧ P x y

theorem reduce_integer {L : ℕ} (hL : 0 < L) (a : ℤ) :
    ∃ u : Fin L, (u.val : ℤ) ≡ a [ZMOD (L : ℤ)] := by
  have : NeZero L := ⟨hL.ne'⟩
  refine ⟨⟨(a : ZMod L).val, ZMod.val_lt _⟩, (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem valid_reduction {m : ℕ} {a b : ℤ} {u v : Fin (2*m)}
    (hu : (u.val : ℤ) ≡ a [ZMOD ((2*m : ℕ) : ℤ)])
    (hv : (v.val : ℤ) ≡ b [ZMOD ((2*m : ℕ) : ℤ)])
    (hg : a.gcd b = 1) (he : a % 2 ≠ b % 2) : Valid u v := by
  constructor
  · intro p hp hd hpu hpv
    have hdi : (p : ℤ) ∣ ((2*m : ℕ) : ℤ) := by exact_mod_cast hd
    have ha := (hu.of_dvd hdi).dvd_iff.mp (by exact_mod_cast hpu)
    have hb := (hv.of_dvd hdi).dvd_iff.mp (by exact_mod_cast hpv)
    have e := Int.dvd_gcd ha hb
    rw [hg] at e
    exact hp.not_dvd_one (by exact_mod_cast e)
  · have hdi : (2 : ℤ) ∣ ((2*m : ℕ) : ℤ) := by exact_mod_cast dvd_mul_right 2 m
    have eu := hu.of_dvd hdi
    have ev := hv.of_dvd hdi
    change (u.val : ℤ) % 2 = _ at eu
    change (v.val : ℤ) % 2 = _ at ev
    intro h
    apply he
    rw [← eu, ← ev]
    exact_mod_cast h

theorem reduce_pair {m : ℕ} (hm : 0 < m) {P : ZMod m → ZMod m → Prop}
    (h : Occurs P 0) : Tested P := by
  obtain ⟨x, y, _, _, hg, ⟨z, hz⟩, hP⟩ := h
  have ht : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show x*x+y*y=z*z by simpa only [pow_two] using hz)
  obtain ⟨a,b,hab,_,hg',he⟩ := PythagoreanTriple.coprime_classification.mp
    ⟨ht, by simpa only [Int.gcd_natCast_natCast] using hg.gcd_eq_one⟩
  obtain ⟨u, hu⟩ := reduce_integer (show 0 < 2*m by omega) a
  obtain ⟨v, hv⟩ := reduce_integer (show 0 < 2*m by omega) b
  refine ⟨u,v,valid_reduction hu hv hg' (by rcases he with h|h <;> omega), ?_⟩
  have hdm : (m : ℤ) ∣ ((2*m : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left m 2
  have eu : (u.val : ZMod m) = (a : ZMod m) := by
    simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hu.of_dvd hdm)
  have ev : (v.val : ZMod m) = (b : ZMod m) := by
    simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hv.of_dvd hdm)
  rw [eu, ev]
  rcases hab with ⟨hx, hy⟩|⟨hx, hy⟩
  · left
    have ex := congrArg (fun t : ℤ ↦ (t : ZMod m)) hx
    have ey := congrArg (fun t : ℤ ↦ (t : ZMod m)) hy
    push_cast at ex ey
    rwa [← ex, ← ey]
  · right
    have ex := congrArg (fun t : ℤ ↦ (t : ZMod m)) hx
    have ey := congrArg (fun t : ℤ ↦ (t : ZMod m)) hy
    push_cast at ex ey
    rwa [← ex, ← ey]

end Green23ResidueCharts
