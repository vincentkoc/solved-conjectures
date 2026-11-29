import Green51OneTwoMissing

/-! # Counting the four-cycle, triangle, and cube intersections -/

open scoped Pointwise

namespace Green51DirectionCounts
open Finset
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

def space (u v w : G) : (F × F × F) →ₗ[F] G :=
  (LinearMap.fst F F (F×F)).smulRight u +
  ((LinearMap.fst F F F).comp (LinearMap.snd F F (F×F))).smulRight v +
  ((LinearMap.snd F F F).comp (LinearMap.snd F F (F×F))).smulRight w

theorem space_inj {u v w : G} (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (uv : u≠v) (uw : u≠w) (vw : v≠w) (last : u+v≠w) :
    Function.Injective (space u v w) := by
  have neq {a b : G} (h : a≠b) : a+b≠0 :=
    fun eq => h (add_right_cancel (eq.trans (ZModModule.add_self b).symm))
  have h₁ := neq uv
  have h₂ := neq uw
  have h₃ := neq vw
  have h₄ := neq last
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,y,z⟩ h
  have bit : ∀ t : F, t=0 ∨ t=1 := by decide
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> rcases bit z with rfl|rfl <;>
    simp_all [space]

theorem three_missing {u v z : G} (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (uv : u≠v) (uz : u≠z) (vz : v≠z) (q : ℕ) (size : Fintype.card G = 8*q) :
    (univ.filter fun B : Finset G => u ∉ B+B ∧ v ∉ B+B ∧ z ∉ B+B).card ≤ 35^q := by
  by_cases combo : u+v=z
  · subst z
    obtain ⟨w,eq,count⟩ := embedded_count (plane u v) (plane_inj hu hv uv) triangle
    have fw : Fintype.card (F×F) = 4 := by decide
    rw [fw,size] at eq
    have ww : w=2*q := by omega
    rw [small_counts.2.2.2, ← family_count, ww, pow_mul] at count
    have ub := Nat.pow_le_pow_left (show 5^2 ≤ 35 by decide) q
    apply le_trans _ ub
    apply le_of_eq
    simpa [family, triangle, Fin.forall_fin_succ, plane] using count
  · obtain ⟨w,eq,count⟩ := embedded_count (space u v z) (space_inj hu hv hz uv uz vz combo) three
    rw [show Fintype.card (F×F×F)=8 by decide,size] at eq
    have ww : w=q := by omega
    rw [small_counts.2.2.1, ← family_count,ww] at count
    apply le_of_eq
    simpa [family, three, Fin.forall_fin_succ, space] using count

end Green51DirectionCounts

#print axioms Green51DirectionCounts.space
#print axioms Green51DirectionCounts.space_inj
#print axioms Green51DirectionCounts.three_missing
