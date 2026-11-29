import Green51RootExponentWindows

/-! # Linearly many different root cardinalities in one common binary square -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green50Downsets Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs
open scoped Classical Pointwise

theorem many_at_step {m n h : ℕ} (pos : 0 < m) (dim : n+2=5*m) (room : n+2≤h) (old : Ladder m n) :
    ∃ (B : Finset (Cube (h+n))) (u : Cube (h+n)), 0∈B ∧ u≠0 ∧ B+B=univ.erase u ∧
      B.card=2^(h+n-1) ∧ 2*m≤(rootSizes B).card := by
  obtain ⟨C,v,z,nz,hole,size,all⟩ := old
  obtain ⟨f,good,f0⟩ := pointed_extra (show 2≤n by omega) room
  obtain ⟨B,u,zero,nu,square,card,steps⟩ := step_with good f0 z nz hole size
  refine ⟨B,u,zero,nu,square,?_,?_⟩
  · rw [card,←pow_add]
    congr 1; omega
  · let c := fun i : Fin m × Bool => 2^(exponent i)
    let d := fun i : Fin m × Bool => 2^(exponent (i.1,!i.2))*2^h
    have seen (i : Fin m × Bool) : Split B u (c i) (d i) := by
      obtain ⟨t,b⟩ := i
      obtain ⟨a,e⟩ := steps _ _ (all t.val t.isLt)
      cases b
      · exact a
      · exact swap_split e
    have inject (i j : Fin m × Bool) (eq : c i=c j) : i=j :=
      exponent_injective m (Nat.pow_right_injective (by decide : 2≤2) eq)
    have high (i j : Fin m × Bool) : c i<d j := by
      have ex := exponent_lt i
      have a := Nat.pow_lt_pow_right (by decide : 1<2) (show exponent i<h by omega)
      have p : 0<2^(exponent (j.1,!j.2)) := by positivity
      exact a.trans_le (Nat.le_mul_of_pos_left _ p)
    have res := size_count nu square c d seen (fun i j eq => by
      rcases eq with ⟨a,_⟩|⟨a,_⟩
      · exact inject i j a
      · exact False.elim ((high i j).ne a))
    simpa [Fintype.card_prod,mul_comm] using res

theorem all_dimensions {N : ℕ} (large : 8≤N) :
    ∃ (B : Finset (Cube N)) (u : Cube N), 0∈B ∧ u≠0 ∧ B+B=univ.erase u ∧ B.card=2^(N-1) ∧
      N+3≤10*(rootSizes B).card ∧ (rootSizes B).card≤(N-1)/2+1 := by
  let t := (N+2)/10
  let m := 2^t.log2
  have z : t≠0 := by dsimp [t]; omega
  have ml : m≤t := Nat.log2_self_le z
  have mh := Nat.lt_log2_self (n:=t)
  change t<2^(t.log2+1) at mh
  rw [pow_succ] at mh
  change t < m*2 at mh
  have mp : 0 < m := by dsimp [m]; positivity
  let n := 5*m-2
  have dim : n+2=5*m := by dsimp [n]; omega
  have low : 10*m≤N+2 := by dsimp [t] at ml; omega
  have hi : N+3≤20*m := by dsimp [t] at mh; omega
  have room : n+2≤N-n := by omega
  have pi := many_at_step mp dim room (dyadic_ladder (j:=t.log2))
  rw [show N-n+n=N by omega] at pi
  obtain ⟨B,u,zero,nu,sq,size,lower⟩ := pi
  exact ⟨B,u,zero,nu,sq,size,by omega,power_budget nu sq size⟩

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.many_at_step
#print axioms Green51NestedRootSizes.all_dimensions
