import Erdos722PathTransportParity

/-! # Recovering the root from pair transports without choosing fibre coordinates -/
namespace Erdos722.PathTransport
open Equiv Finset FourPoint
open scoped Classical

private theorem isolated_iff {n : ℕ} (hn : 4≤n) (i : Fin n) :
    (∀ j : Fin n, oddColour (pathColour i.val j.val)=false) ↔ i.val≤1 := by
  constructor
  · intro all
    by_contra! large
    let j : Fin n := if i.val=2 then ⟨3,by omega⟩ else ⟨i.val-1,by omega⟩
    have adj : oddColour (pathColour i.val j.val)=true := by
      rw [odd_path]
      dsimp [j]
      split_ifs <;> dsimp only <;> omega
    rw [all] at adj
    contradiction
  · intro small j
    cases eq : oddColour (pathColour i.val j.val) with
    | false => rfl
    | true => have := ((odd_path ..).mp eq).1; omega

private theorem one_tag {i j : ℕ} (h : pathColour i j=1) : pathTag i j=1 := by
  have vals : pathSwap≠1 ∧ threeCycle≠1 ∧ threeCycle⁻¹≠1 := by decide +kernel
  by_contra! ne
  unfold pathColour at h
  split_ifs at h <;> tauto

/-- A coordinate change preserving all pair transports carries flat triangles to flat triangles. -/
theorem pull_flat {I : Type*} (P : I → I → Colour) (b : Perm I) (s : I → Colour)
    (law : ∀ i j, s j*P i j=P (b i) (b j)*s i) {i j k : I}
    (flat : P (b j) (b k)*P (b i) (b j)=P (b i) (b k)) : P j k*P i j=P i k := by
  apply mul_left_cancel (a:=s k)
  rw [← mul_assoc,law,mul_assoc,law,← mul_assoc,flat,← law]

/-- Of the two points isolated in the odd-edge graph, only zero lies in a single flat triangle. -/
theorem fixed_root {n : ℕ} (hn : 7≤n) (b : Perm (Fin n)) (s : Fin n → Colour)
    (law : ∀ i j, s j*pathColour i.val j.val=pathColour (b i).val (b j).val*s i) :
    b ⟨0,by omega⟩=⟨0,by omega⟩ := by
  let z : Fin n := ⟨0,by omega⟩
  let a : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let f : Fin n := ⟨4,by omega⟩
  change b z=z
  have forward (i : Fin n) (lo : i.val≤1) : (b i).val≤1 := by
    apply (isolated_iff (by omega) (b i)).mp
    intro j
    have e := edge_parity (Equiv.refl (Fin n)) hn b s law i (b.symm j)
    simp only [Equiv.refl_apply,Equiv.apply_symm_apply] at e
    exact e.symm.trans ((isolated_iff (by omega) i).mpr lo _)
  have bz := forward z (show 0≤1 by decide)
  by_contra bad
  have one : b z=a := by
    apply Fin.ext
    have nonzero : (b z).val≠0 := fun h => bad (Fin.ext h)
    change (b z).val=1; omega
  let j := b.symm c
  let k := b.symm f
  have flat := pull_flat (fun i j : Fin n => pathColour i.val j.val) b s law
    (i:=z) (j:=j) (k:=k) (by
      dsimp only [j,k]
      rw [one,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact (show pathColour 2 4*pathColour 1 2=pathColour 1 4 by decide +kernel))
  have star (i : Fin n) : pathColour z.val i.val=1 := by simp [z,pathColour,pathTag]
  change pathColour j.val k.val*pathColour z.val j.val=pathColour z.val k.val at flat
  rw [star,star,mul_one] at flat
  have tag := (pathTag_one ..).mp (one_tag flat)
  have high (x : Fin n) (hx : 2 ≤ x.val) : 2 ≤ (b.symm x).val := by
    by_contra! low
    have e := forward (b.symm x) (by omega)
    rw [Equiv.apply_symm_apply] at e
    omega
  have hj := high c (show 2≤2 by decide)
  have hk := high f (show 2≤4 by decide)
  have distinct : j.val≠k.val := by
    intro e
    have h := congrArg Fin.val (b.symm.injective (Fin.ext e : j=k))
    change 2=4 at h
    omega
  change 2 ≤ j.val at hj
  change 2 ≤ k.val at hk
  omega

#print axioms pull_flat
#print axioms fixed_root
end Erdos722.PathTransport
