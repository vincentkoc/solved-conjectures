import Erdos722MaximalMotionFactorization

/-! # Uniqueness of the fibre coordinates after fixing the origin -/
namespace Erdos722.MaximalMotions
open Finset FourPoint
open scoped Classical
noncomputable section
variable {d : ℕ}

def Gauged (g : Cube d → (Fibre ≃+ Fibre)) (t : Cube d → Fibre) :=
  ∃ u, Offset (cubeRule d) u ∧ ∀ x, t x=g x (u x)

private theorem bit_offset (i : Option (Fin d)) (a : Fibre) :
    Offset (cubeRule d) (fun x => bit i x • a) := by
  intro x y z
  change bit i (x+y+z) • a=_
  rw [bit_triple,add_smul,add_smul]

private theorem direction_at {g h : Cube d → (Fibre ≃+ Fibre)}
    (inc : ∀ t, Gauged g t → Gauged h t) (i : Option (Fin d)) (a : Fibre) {x : Cube d} (on : bit i x=1) :
    (h x).symm (g x a)=(h (mark i)).symm (g (mark i) a) := by
  let f (y : Cube d) := bit i y • a
  obtain ⟨u,hu,eq⟩ := inc (fun y => g y (f y)) ⟨f,bit_offset i a,fun _ => rfl⟩
  let b := (h (mark i)).symm (g (mark i) a)
  have eqAt (y) : u y=(h y).symm (g y (f y)) := ((h y).symm_apply_eq.mpr (eq y)).symm
  have markVal (j : Option (Fin d)) : u (mark j)=bit i (mark j) • b := by
    rw [eqAt]
    by_cases same : i=j
    · subst j; simp [f,b,bit_mark]
    · simp [f,bit_mark,same]
  have same := extend_marks (C:=fun y => u y=bit i y • b) (fun p q r hp hq hr => by
    change u (p+q+r)=bit i (p+q+r) • b
    exact (hu p q r).trans ((congrArg₂ (·+·) (congrArg₂ (·+·) hp hq) hr).trans (bit_offset i b p q r).symm))
    markVal
  simpa only [f,on,one_smul] using (eqAt x).symm.trans (same x)

/-- Inclusion already forces two fibre gauges to differ by one constant input automorphism. -/
theorem gauge_constant (hd : 2≤d) {g h : Cube d → (Fibre ≃+ Fibre)}
    (inc : ∀ t, Gauged g t → Gauged h t) (x : Cube d) (a : Fibre) :
    (h x).symm (g x a)=(h 0).symm (g 0 a) := by
  obtain ⟨i,hi⟩ := some_active x
  obtain ⟨y,oi,ii⟩ := common_pair hd none i
  exact (direction_at inc i a hi).trans ((direction_at inc i a ii).symm.trans (direction_at inc none a oi))

theorem normalized_gauges_unique (hd : 2≤d) {g h : Cube d → (Fibre ≃+ Fibre)}
    (g0 : ∀ a, g 0 a=a) (h0 : ∀ a,h 0 a=a) (inc : ∀ t, Gauged g t → Gauged h t) : g=h := by
  funext x
  apply AddEquiv.ext
  intro a
  have hz : (h 0).symm (g 0 a)=a := (h 0).symm_apply_eq.mpr ((g0 a).trans (h0 a).symm)
  exact (h x).symm_apply_eq.mp ((gauge_constant hd inc x a).trans hz)

#print axioms Gauged
#print axioms gauge_constant
#print axioms normalized_gauges_unique
end
end Erdos722.MaximalMotions
