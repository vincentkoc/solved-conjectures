import Green53ShiftedRowAgreements

/-! # A common positive fraction of the pinned fibre survives all the ordinary rows -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

local notation "F" => ZMod 2

theorem joint_survivors {K n : ℕ} {I : Type*} [DecidableEq I] (b : Fin K → Frame n)
    (C P : Finset (Fin K × Fin n)) (u : Fin K × Fin n → F) (I₀ : Finset I) (idx : I → Fin K)
    (c : I → Fin K × Fin n → F) (D l R t : ℕ) (free : relative_independence (readings b) C D)
    (size : (P \ C).card+t ≤ D) (len : ∀ j∈I₀, (free_row P (idx j)).card ≤ l)
    (opp : ∀ j∈I₀, ∀ v, (idx j,v)∈P → u (idx j,v) ≠ c j (idx j,v))
    (budget : 2*I₀.card*l.choose t < (n-R).choose t*2^t) :
    (cylinder (readings b) P u).card ≤ 2*((cylinder (readings b) P u).filter fun x =>
      ∀ j∈I₀, R < hammingDist (b (idx j) x) (fun v => c j (idx j,v))).card := by
  classical
  let a := readings b
  let F₀ := cylinder a P u
  let good := F₀.filter fun x => ∀ j ∈ I₀, R < hammingDist (b (idx j) x) (fun v => c j (idx j,v))
  let B (j : I) := F₀.filter fun x => n-R ≤ (agreeing_bits a (free_row P (idx j)) (c j) x).card
  let den := (n-R).choose t*2^t
  have cap (j) (hj : j∈I₀) : (B j).card*den ≤ F₀.card*l.choose t := by
    have dis : Disjoint P (free_row P (idx j)) := by
      rw [Finset.disjoint_left]
      intro z hz ht
      exact (mem_sdiff.mp ht).2 hz
    have count := relative_row a C P (free_row P (idx j)) u (c j) D (n-R) t free dis size
    have left : (B j).card*den ≤ F₀.card*(free_row P (idx j)).card.choose t := by
      simpa only [B,F₀,den,Nat.mul_assoc] using count
    exact left.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (len j hj)))
  have inc : F₀ \ good ⊆ I₀.biUnion B := by
    intro x hx
    obtain ⟨inF,notgood⟩ := mem_sdiff.mp hx
    have fail : ¬∀ j∈I₀, R < hammingDist (b (idx j) x) (fun v => c j (idx j,v)) :=
      fun all => notgood (mem_filter.mpr ⟨inF,all⟩)
    push_neg at fail
    obtain ⟨j,hj,far⟩ := fail
    have eqn := row_agreements b P u (c j) (idx j) (opp j hj) x inF
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨inF,by dsimp [a]; omega⟩⟩
  have sumcap : (F₀ \ good).card*den ≤ I₀.card*(F₀.card*l.choose t) := by
    calc
      _ ≤ (∑ j∈I₀,(B j).card)*den := Nat.mul_le_mul_right _ ((card_le_card inc).trans card_biUnion_le)
      _ = _ := sum_mul ..
      _ ≤ ∑ _j∈I₀,F₀.card*l.choose t := sum_le_sum cap
      _ = _ := by simp
  have positive : 0<F₀.card := by
    rw [show F₀.card=2^(n-P.card) from cylinder_count a P (relative_onto a C P D free (by omega)) u]
    positivity
  have twice : 2*(F₀ \ good).card < F₀.card := by
    apply Nat.lt_of_mul_lt_mul_right (a:=den)
    calc
      _ ≤ 2*(I₀.card*(F₀.card*l.choose t)) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 sumcap
      _ < _ := by simpa only [den,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left budget positive
  rw [card_sdiff_of_subset (show good ⊆ F₀ from filter_subset _ _)] at twice
  change F₀.card ≤ 2*good.card
  omega

end Green53PairedComplements

#print axioms Green53PairedComplements.joint_survivors
