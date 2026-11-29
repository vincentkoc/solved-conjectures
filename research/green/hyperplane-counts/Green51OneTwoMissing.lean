import Green51MissingSubspaceCounts

/-! # Counting subsets whose sums miss one or two specified directions -/

open scoped Pointwise

namespace Green51DirectionCounts
open Finset
open scoped Pointwise Classical
variable {I G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G] [Fintype I]

def family (a : I → G) : Finset (Finset G) := univ.filter fun B => ∀ i, a i ∉ B+B

theorem family_count (a : I → G) : (family a).card = Fintype.card (Masks a) := by
  classical
  let e : (family a) ≃ {B : Finset G // ∀ i, a i ∉ B+B} :=
    { toFun := fun B => ⟨B.1, (mem_filter.mp B.property).2⟩
      invFun := fun B => ⟨B.1, mem_filter.mpr ⟨mem_univ _,B.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr (e.trans (setMaskEquiv a)))

def line (u : G) : F →ₗ[F] G := (LinearMap.id : F →ₗ[F] F).smulRight u
def plane (u v : G) : (F × F) →ₗ[F] G :=
  (LinearMap.fst F F F).smulRight u + (LinearMap.snd F F F).smulRight v

theorem line_inj {u : G} (hu : u ≠ 0) : Function.Injective (line u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) x with rfl|rfl
  · rfl
  · exact False.elim (hu (by simpa [line] using hx))

theorem plane_inj {u v : G} (hu : u≠0) (hv : v≠0) (uv : u≠v) :
    Function.Injective (plane u v) := by
  have both : u+v≠0 := fun eq => uv (add_right_cancel (eq.trans (ZModModule.add_self v).symm))
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,y⟩ h
  have bit : ∀ z : F, z=0 ∨ z=1 := by decide
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> simp_all [plane]

theorem one_missing {u : G} (hu : u ≠ 0) :
    ∃ w : ℕ, Fintype.card G = 2*w ∧ (univ.filter fun B : Finset G => u ∉ B+B).card = 3^w := by
  obtain ⟨w, eq, count⟩ := embedded_count (line u) (line_inj hu) one
  have cardF : Fintype.card F = 2 := by decide
  refine ⟨w, by simpa only [cardF, Nat.mul_comm w] using eq, ?_⟩
  rw [small_counts.1] at count
  rw [← family_count] at count
  simpa [family, one, line] using count

theorem two_missing {u v : G} (hu : u≠0) (hv : v≠0) (uv : u≠v) :
    ∃ w : ℕ, Fintype.card G = 4*w ∧
      (univ.filter fun B : Finset G => u ∉ B+B ∧ v ∉ B+B).card = 7^w := by
  obtain ⟨w,eq,count⟩ := embedded_count (plane u v) (plane_inj hu hv uv) two
  refine ⟨w, by simpa only [show Fintype.card (F×F) = 4 by decide, Nat.mul_comm w] using eq, ?_⟩
  rw [small_counts.2.1, ← family_count] at count
  simpa [family, two, Fin.forall_fin_succ, plane] using count

end Green51DirectionCounts

#print axioms Green51DirectionCounts.family
#print axioms Green51DirectionCounts.family_count
#print axioms Green51DirectionCounts.line
#print axioms Green51DirectionCounts.plane
#print axioms Green51DirectionCounts.line_inj
#print axioms Green51DirectionCounts.plane_inj
#print axioms Green51DirectionCounts.one_missing
#print axioms Green51DirectionCounts.two_missing
