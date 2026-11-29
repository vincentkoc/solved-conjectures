import Green51BinaryRootLadders
import Green51RootSizeReadouts

/-! # Root cardinalities throughout a dyadic interval in one fixed square -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green50Downsets Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs
open scoped Classical Pointwise

theorem exponent_ceiling {m r : ℕ} (pos : 0 < m) (top : r≤5*m-3) :
    ∃ t < m, ∃ z e : ℕ, r≤z ∧ z≤r+2 ∧ z+e=5*m-3 ∧
      ((z=5*t ∧ e=5*(m-1-t)+2) ∨ (e=5*t ∧ z=5*(m-1-t)+2)) := by
  by_cases b : r%5=0 ∨ 3≤r%5
  · let t := (r+2)/5
    exact ⟨t,by dsimp [t]; omega,5*t,5*(m-1-t)+2,by dsimp [t]; omega,
      by dsimp [t]; omega,by dsimp [t]; omega,Or.inl ⟨rfl,rfl⟩⟩
  · let t := m-1-r/5
    exact ⟨t,by dsimp [t]; omega,5*(m-1-t)+2,5*t,by dsimp [t]; omega,
      by dsimp [t]; omega,by dsimp [t]; omega,Or.inr ⟨rfl,rfl⟩⟩

theorem size_window {m n : ℕ} {B : Finset (Cube n)} {u : Cube n} (nu : u≠0)
    (sq : B+B=univ.erase u) (pos : 0 < m)
    (all : ∀ t < m, Split B u (2^(5*t)) (2^(5*(m-1-t)+2)))
    {r : ℕ} (bottom : 5*m-3≤2*r) (top : r≤5*m-3) :
    ∃ A : Finset (ZMod 2×Cube n), A+A=modified B ∧ 2^r≤A.card ∧ A.card≤5*2^r := by
  obtain ⟨t,lt,z,e,rz,zr,ze,h⟩ := exponent_ceiling pos top
  obtain ⟨A,root,size,_,_⟩ := split_root nu sq (all t lt)
  have sum : A.card=2^z+2^e := by
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · simpa [a,b] using size
    · simpa [a,b,add_comm] using size
  have z0 := Nat.pow_le_pow_right (by decide : 0<2) rz
  have z1 := Nat.pow_le_pow_right (by decide : 0<2) zr
  have e1 := Nat.pow_le_pow_right (by decide : 0<2) (show e≤r by omega)
  rw [pow_add] at z1
  refine ⟨A,root,?_,?_⟩
  · rw [sum]; exact z0.trans (Nat.le_add_right _ _)
  · rw [sum]; exact (Nat.add_le_add z1 e1).trans_eq (by ring)

theorem dyadic_windows (j : ℕ) :
    let m := 2^j
    let N := 5*m-2
    ∃ (B : Finset (Cube N)) (u : Cube N), u≠0 ∧ B+B=univ.erase u ∧ B.card=2^(N-1) ∧
      m≤(rootSizes B).card ∧
      ∀ r : ℕ, N-1≤2*r → r≤N-1 → ∃ A : Finset (ZMod 2×Cube N),
        A+A=modified B ∧ 2^r≤A.card ∧ A.card≤5*2^r := by
  dsimp only
  obtain ⟨B,u,_,nu,sq,card,all⟩ := dyadic_ladder j
  refine ⟨B,u,nu,sq,card,?_,?_⟩
  · let c := fun t : Fin (2^j) => 2^(5*t.val)
    let d := fun t : Fin (2^j) => 2^(5*(2^j-1-t.val)+2)
    have h := size_count nu sq c d (fun t => all t.val t.isLt) (fun t v eq => by
      rcases eq with ⟨x,_⟩|⟨x,_⟩ <;> have a := Nat.pow_right_injective (by decide : 2≤2) x
      · exact Fin.ext (by omega)
      · omega)
    simpa using h
  · intro r bot top
    have eq : 5*2^j-2-1=5*2^j-3 := by omega
    rw [eq] at bot top
    exact size_window nu sq (by positivity) all bot top

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.exponent_ceiling
#print axioms Green51NestedRootSizes.size_window
#print axioms Green51NestedRootSizes.dyadic_windows
