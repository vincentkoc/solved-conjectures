import Erdos424AdmissibleResidueGraph

/-! The four admissible classes modulo six form one directed component. -/

namespace Erdos424ResidueSixQuotient

open Erdos424UnitCommutatorOrbits Erdos424AdmissibleResidueGraph

def good (r : ZMod 6) : Prop := r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 5

theorem good_cast (x : ℕ) (hx : x % 3 ≠ 1) : good x := by
  have dis : x%6=0 ∨ x%6=2 ∨ x%6=3 ∨ x%6=5 := by omega
  rw [← ZMod.natCast_mod x 6]
  rcases dis with h|h|h|h <;> rw [h] <;> unfold good <;> decide

theorem connected {s : Set (ZMod 6)} (two : Set.MapsTo (affine 2) s s)
    (five : Set.MapsTo (affine 5) s s) {r q : ZMod 6}
    (hr : good r) (hq : good q) (h : r ∈ s) : q ∈ s := by
  have e05 (h : (0:ZMod 6) ∈ s) : (5:ZMod 6) ∈ s := five h
  have e53 (h : (5:ZMod 6) ∈ s) : (3:ZMod 6) ∈ s := two h
  have e23 (h : (2:ZMod 6) ∈ s) : (3:ZMod 6) ∈ s := two h
  have e35 (h : (3:ZMod 6) ∈ s) : (5:ZMod 6) ∈ s := two h
  have e32 (h : (3:ZMod 6) ∈ s) : (2:ZMod 6) ∈ s := five h
  have e50 (h : (5:ZMod 6) ∈ s) : (0:ZMod 6) ∈ s := five h
  have at3 : (3:ZMod 6) ∈ s := by
    rcases hr with rfl|rfl|rfl|rfl
    · exact e53 (e05 h)
    · exact e23 h
    · exact h
    · exact e53 h
  rcases hq with rfl|rfl|rfl|rfl
  · exact e50 (e35 at3)
  · exact e32 at3
  · exact at3
  · exact e35 at3

def projected {m : ℕ} (s : Set (ZMod m)) : Set (ZMod 6) :=
  {q | ∃ z : ℤ, (z : ZMod 6) = q ∧ (z : ZMod m) ∈ s}

theorem projected_map {m : ℕ} (a : ℕ) {s : Set (ZMod m)}
    (h : Set.MapsTo (affine (a : ZMod m)) s s) :
    Set.MapsTo (affine (a : ZMod 6)) (projected s) (projected s) := by
  rintro _ ⟨z,rfl,hz⟩
  refine ⟨(a:ℤ)*z-1,by simp [affine],?_⟩
  simpa [affine] using h hz

theorem period_lift {m : ℕ} [NeZero m] {s : Set (ZMod m)}
    (hs : Set.MapsTo (fun x => x+6) s s) (y : ℤ) (h : (y : ZMod 6) ∈ projected s) :
    (y : ZMod m) ∈ s := by
  obtain ⟨z,he,hz⟩ := h
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z y 6).mp he
  have eq : y = z+k*6 := by omega
  have cy := congrArg (fun v : ℤ => (v : ZMod m)) eq
  push_cast at cy
  rw [cy]
  simpa [zsmul_eq_mul] using multiple hs k hz

theorem saturate {m : ℕ} [NeZero m] {s : Set (ZMod m)} {u : ℕ} (hu : u%6=5)
    (hu_map : Set.MapsTo (affine (u : ZMod m)) s s)
    (two : Set.MapsTo (affine 2) s s) (hs : Set.MapsTo (fun x => x+6) s s)
    {x y : ℕ} (hx : x%3 ≠ 1) (hy : y%3 ≠ 1) (h : (x : ZMod m) ∈ s) : (y : ZMod m) ∈ s := by
  have u5 : (u:ZMod 6) = 5 := by rw [← ZMod.natCast_mod u 6,hu]; rfl
  have umap := projected_map u hu_map
  rw [u5] at umap
  have xp : (x:ZMod 6) ∈ projected s := ⟨(x:ℤ),by simp,by simpa using h⟩
  have yp := connected (projected_map 2 two) umap (good_cast x hx) (good_cast y hy) xp
  simpa only [Int.cast_natCast] using period_lift hs y (by simpa using yp)

end Erdos424ResidueSixQuotient

#print axioms Erdos424ResidueSixQuotient.good
#print axioms Erdos424ResidueSixQuotient.good_cast
#print axioms Erdos424ResidueSixQuotient.connected
#print axioms Erdos424ResidueSixQuotient.projected
#print axioms Erdos424ResidueSixQuotient.projected_map
#print axioms Erdos424ResidueSixQuotient.period_lift
#print axioms Erdos424ResidueSixQuotient.saturate
