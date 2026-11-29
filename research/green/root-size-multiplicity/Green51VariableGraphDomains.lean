import Green51CommonGraphStep

/-! # Complete graph extensions to any sufficiently large binary dimension -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green50Downsets Green51FibreGraphs
open scoped Classical Pointwise

theorem pointed_extra {n k : ℕ} (large : 2≤n) (space : n+2≤k) :
    ∃ f : Cube k→Cube n, Complete f ∧ f 0=0 := by
  let h := k-(n+2)
  have dim : n+h+2=k := by dsimp [h]; omega
  obtain ⟨g,good,g0⟩ := pointed_complete (n:=n+h) (by omega)
  let e := (LinearEquiv.ofFinrankEq (R:=ZMod 2) (Cube (n+h)) (Cube n×Cube h)
    (by simp [Cube,Module.finrank_prod])).toAddEquiv
  suffices ∃ f : Cube (n+h+2)→Cube n, Complete f ∧ f 0=0 by
    exact (congrArg (fun r : ℕ => ∃ f : Cube r→Cube n, Complete f ∧ f 0=0) dim).mp this
  let f := fun x => (e (g x)).1
  refine ⟨f,⟨?_,?_⟩,by simp [f,g0]⟩
  · intro b
    obtain ⟨x,hx⟩ := good.1 (e.symm (b,0))
    exact ⟨x,by simp [f,hx]⟩
  · intro w nw b
    obtain ⟨x,hx⟩ := good.2 w nw (e.symm (b,0))
    refine ⟨x,?_⟩
    have eq := congrArg (fun v => (e v).1) hx
    simpa [f] using eq

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.pointed_extra
