import Green33CompanionTrajectories
import Mathlib.Data.Nat.Factorial.Basic

/-! # Pairwise complementary graphs on powers of finite abelian groups -/

namespace Green33PowerSlopes

open Green33CompanionTrajectories Filter

/-- A family of additive slopes whose graphs meet pairwise only in zero. -/
def Slopes (k : ℕ) (V : Type*) [AddCommGroup V] : Prop :=
  ∃ a : Fin k → V →+ V, ∀ i j, i ≠ j → ∀ x, a i x = a j x → x = 0

lemma Slopes.transport {V W : Type*} [AddCommGroup V] [AddCommGroup W] {k : ℕ}
    (h : Slopes k V) (e : V ≃+ W) : Slopes k W := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun i => e.toAddMonoidHom.comp ((a i).comp e.symm.toAddMonoidHom), ?_⟩
  intro i j hij x hx
  apply e.symm.injective
  rw [map_zero]
  exact ha i j hij _ (e.injective hx)

lemma Slopes.prod {V W : Type*} [AddCommGroup V] [AddCommGroup W] {k : ℕ}
    (h : Slopes k V) (g : Slopes k W) : Slopes k (V × W) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨fun i => (a i).prodMap (b i), ?_⟩
  intro i j hij x hx
  exact Prod.ext (ha i j hij x.1 (congrArg Prod.fst hx))
    (hb i j hij x.2 (congrArg Prod.snd hx))

variable (G : Type*) [AddCommGroup G]

/-- Split a Cartesian power at the indicated coordinate. -/
def splitPower (m n : ℕ) : (Fin (m+n) → G) ≃+ ((Fin m → G) × (Fin n → G)) where
  toEquiv := ((finSumFinEquiv.symm).arrowCongr (Equiv.refl G)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  map_add' _ _ := rfl

private lemma block {k L b : ℕ} (hb : 2 ≤ b) (hh : b = L ∨ b = L+1)
    (hd : ∀ d, 0 < d → d ≤ k → d ∣ L) : Slopes k (Fin b → G) := by
  apply Slopes.transport (V := trajectories G b) _ (window hb)
  refine ⟨fun i => shift b i, ?_⟩
  intro i j hij x hx
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact no_collision hb hh hij (hd _ (by omega) (by have := j.isLt; omega)) x hx
  · exact no_collision hb hh hij (hd _ (by omega) (by have := i.isLt; omega)) x hx.symm

private lemma append {k m n : ℕ} (hm : Slopes k (Fin m → G)) (hn : Slopes k (Fin n → G)) :
    Slopes k (Fin (m+n) → G) :=
  (hm.prod hn).transport (splitPower G m n).symm

private lemma copies {k m : ℕ} (h : Slopes k (Fin m → G)) (n : ℕ) :
    Slopes k (Fin (n*m) → G) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨fun _ => 0, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    exact append G ih h

/-- For any fixed number of slopes and every sufficiently large power, there
are that many endomorphisms with pairwise trivial difference kernels. -/
theorem eventually_slopes (k : ℕ) : ∀ᶠ m in atTop, Slopes k (Fin m → G) := by
  let L := 2 * k.factorial
  have hL : 2 ≤ L := by have := Nat.factorial_pos k; dsimp [L]; omega
  have hd (d : ℕ) (hpos : 0 < d) (hle : d ≤ k) : d ∣ L :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hpos hle) _
  have h₀ := block G hL (Or.inl rfl : L = L ∨ L = L+1) hd
  have h₁ := block G (show 2 ≤ L+1 by omega) (Or.inr rfl : L+1 = L ∨ L+1 = L+1) hd
  filter_upwards [eventually_ge_atTop (L*L)] with m hm
  have hrem := Nat.mod_lt m (by omega : 0 < L)
  have hquo : L ≤ m/L := (Nat.le_div_iff_mul_le (by omega)).2 hm
  have hsum : (m/L-m%L) * L + m%L * (L+1) = m := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one]
    have hprod := Nat.mul_le_mul_right L (show m%L ≤ m/L by omega)
    have hdecomp := Nat.mod_add_div m L
    rw [Nat.mul_comm L (m/L)] at hdecomp
    omega
  rw [← hsum]
  exact append G (copies G h₀ _) (copies G h₁ _)

/-- On finite powers, each difference map is bijective. -/
theorem eventually_bijective_differences [Finite G] (k : ℕ) :
    ∀ᶠ m in atTop, ∃ a : Fin k → (Fin m → G) →+ (Fin m → G),
      ∀ i j, i ≠ j → Function.Bijective (a i - a j) := by
  filter_upwards [eventually_slopes G k] with m hm
  obtain ⟨a,ha⟩ := hm
  refine ⟨a, fun i j hij => ?_⟩
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply ha i j hij
  apply sub_eq_zero.mp
  change (a i - a j) (x-y) = 0
  rw [map_sub, hxy, sub_self]

#print axioms Green33PowerSlopes.Slopes
#print axioms Green33PowerSlopes.Slopes.transport
#print axioms Green33PowerSlopes.Slopes.prod
#print axioms Green33PowerSlopes.splitPower
#print axioms Green33PowerSlopes.eventually_slopes
#print axioms Green33PowerSlopes.eventually_bijective_differences

end Green33PowerSlopes
