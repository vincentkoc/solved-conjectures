import Green51BilinearGraph

/-! # Surjective binary derivatives and extra coordinates -/

namespace Green51FibreGraphs
open Finset
open scoped Pointwise Classical
variable {W V G : Type*} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup G] [Module (ZMod 2) G]
def Complete (f : W → G) : Prop :=
  Function.Surjective f ∧ ∀ h : W, h ≠ 0 → ∀ v : G, ∃ x, f x+f (x+h) = v

theorem mul_complete {K : Type*} [Field K] [Module (ZMod 2) K] :
    Complete (fun z : K×K => z.1*z.2) := by
  refine ⟨fun v => ⟨(1, v), one_mul _⟩, ?_⟩
  rintro ⟨a, b⟩ h v
  by_cases e : a = 0
  · subst a
    have ne : b ≠ 0 := fun hb => h (Prod.ext rfl hb)
    refine ⟨(v/b, 0), ?_⟩
    change v/b*0+(v/b+0)*(0+b) = v
    simp [ne]
  · refine ⟨(0, v/a-b), ?_⟩
    change 0*(v/a-b)+(0+a)*(v/a-b+b) = v
    simp [e, mul_comm a (v / a)]

def pad [AddCommGroup V] [DecidableEq V] (f : W → G) (z : W×V) : G :=
  if z.2 = 0 then f z.1 else 0

theorem pad_complete [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] {f : W → G}
    (good : Complete f) : Complete (pad (V := V) f) := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := good.1 v
    exact ⟨(x, 0), by simp [pad]⟩
  · rintro ⟨a, b⟩ hn v
    by_cases e : b = 0
    · subst b
      have ne : a ≠ 0 := fun ha => hn (Prod.ext ha rfl)
      obtain ⟨x, hx⟩ := good.2 a ne v
      exact ⟨(x, 0), by simpa [pad] using hx⟩
    · obtain ⟨x, hx⟩ := good.1 v
      exact ⟨(x, 0), by simpa [pad, e] using hx⟩
end Green51FibreGraphs

#print axioms Green51FibreGraphs.Complete
#print axioms Green51FibreGraphs.mul_complete
#print axioms Green51FibreGraphs.pad
#print axioms Green51FibreGraphs.pad_complete
