import Erdos722MaximumFaceOrbits
import Erdos722ProjectiveSublines

/-! Exactly v−7 disjoint labelled copies fixing a seven-point block face,
at every sufficiently large power-of-seven subline order. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
noncomputable section

theorem eight_point_face_spectrum {v : ℕ} {D : DesignFamily v} (design : D.IsBlockDesign 3 8)
    (large : 2029372047360<v) (coprime : (v-7).Coprime 168)
    {A : Finset (Fin v)} (inD : A∈D) {x : Fin v} (inA : x∈A) :
    MaximumFaceOrbit D (A.erase x) 3 8 := by
  apply maximum_face_orbit design (by decide) (by omega) (by exact large) _ inD inA
  intro n greater dv
  have exclude (h : n∣168) : False := greater.ne' (Nat.eq_one_of_dvd_coprimes coprime dv h)
  refine ⟨?_,?_⟩
  · change 2<n
    by_contra! low
    have eq : n=2 := by omega
    exact exclude (eq ▸ (by decide : 2∣168))
  · intro l lower upper divides
    change 6≤l at lower
    have q : l=6 ∨ l=7 ∨ l=8 := by omega
    rcases q with rfl|rfl|rfl <;> exact exclude (divides.trans (by decide))

private theorem seven_residue (a : ℕ) :
    7^(a+1) ≡ 7 [MOD 168] ∨ 7^(a+1) ≡ 49 [MOD 168] := by
  induction a with
  | zero => exact Or.inl (by decide)
  | succ a ih =>
    rw [pow_succ (7:ℕ) (a+1)]
    rcases ih with h|h
    · exact Or.inr (h.mul_right 7)
    · exact Or.inl ((h.mul_right 7).trans (by decide))

theorem free_subline_coprime (a : ℕ) : (7^(a+1)+1-7).Coprime 168 := by
  let N := 7^(a+1)+1-7
  have hp : 7≤7^(a+1) := Nat.le_self_pow (by omega) 7
  have eq : N+6=7^(a+1) := by dsimp [N];omega
  have shift {c : ℕ} (h : 7^(a+1)≡c+6 [MOD 168]) : N≡c [MOD 168] :=
    Nat.ModEq.add_right_cancel' 6 (eq ▸ h)
  have common (n : ℕ) (nv : n∣N) (d : n∣168) : n=1 := by
    rcases seven_residue a with h|h
    · exact Nat.dvd_one.mp (((shift (c:=1) h).dvd_iff d).mp nv)
    · exact Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 43 168)
        (((shift (c:=43) h).dvd_iff d).mp nv) d
  exact common _ (Nat.gcd_dvd_left N 168) (Nat.gcd_dvd_right N 168)

theorem seven_fixed_subline_orbits (d : ℕ) :
    let v := 7^(d+15)+1
    (∃ D : DesignFamily v,D.IsBlockDesign 3 8) ∧
    ∀ D : DesignFamily v,D.IsBlockDesign 3 8 → ∀ A∈D,∀ x∈A,MaximumFaceOrbit D (A.erase x) 3 8 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · simpa using Sublines.exists_prime_power_subline_design 7 1 (d+15) (by decide) (by omega)
  · intro D design A hA x hx
    have lower := Nat.pow_le_pow_right (n:=7) (by decide) (show 15≤d+15 by omega)
    apply eight_point_face_spectrum design (by omega) (free_subline_coprime (d+14)) hA hx

theorem generator_transitive_free {v N : ℕ} [NeZero N] (U : Finset (Fin v))
    (e : FreePoints U ≃ ZMod N) (y z : FreePoints U) :
    ∃ i<N,((pointTurn U e 1)^i) y.val=z.val := by
  let d := e z-e y
  refine ⟨d.val,d.val_lt,?_⟩
  rw [pointTurn_power,ZMod.natCast_zmod_val,pointTurn,Equiv.Perm.ofSubtype_apply_coe,turn_apply]
  simp [d]

theorem seven_fixed_subline_example (d : ℕ) :
    let v := 7^(d+15)+1
    ∃ (D : DesignFamily v) (A : Finset (Fin v)) (x : Fin v),
      D.IsBlockDesign 3 8 ∧ A∈D ∧ x∈A ∧ MaximumFaceOrbit D (A.erase x) 3 8 := by
  obtain ⟨⟨D,design⟩,allFaces⟩ := seven_fixed_subline_orbits d
  have lo := Nat.pow_le_pow_right (n:=7) (by decide) (show 1≤d+15 by omega)
  have room : 3≤(univ : Finset (Fin (7^(d+15)+1))).card := by simp;omega
  obtain ⟨T,_,three⟩ := exists_subset_card_eq room
  obtain ⟨A,⟨hA,_⟩,_⟩ := design.2 T three
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by rw [design.1 A hA];decide)
  exact ⟨D,A,x,design,hA,hx,allFaces _ design _ hA _ hx⟩

#print axioms generator_transitive_free
#print axioms seven_fixed_subline_example
#print axioms eight_point_face_spectrum
#print axioms free_subline_coprime
#print axioms seven_fixed_subline_orbits
end
end Erdos722.CyclicPacking
