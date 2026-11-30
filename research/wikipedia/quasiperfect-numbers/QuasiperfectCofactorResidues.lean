import QuasiperfectSquareRootCount

/-! # Counting the allowed cofactor residues up to a finite cutoff -/

namespace QuasiperfectNumbers.DivisorSpacing

theorem quadratic_class_count {m : ℕ} (hm : Odd m) (a : ZMod m) :
    Nat.card {z : ZMod m // a*z^2 = -1} ≤ m.divisors.card := by
  classical
  let R := {z : ZMod m // a*z^2 = -1}
  by_cases ne : Nonempty R
  · let u : R := Classical.choice ne
    let _ : NeZero m := ⟨fun h ↦ by simp [h] at hm⟩
    let F (v : R) : {z : ZMod m // z*z=1} :=
      ⟨-a*u.1*v.1, by
        calc
          _ = (a*u.1^2)*(a*v.1^2) := by ring
          _ = 1 := by rw [u.2,v.2]; ring⟩
    have recover (v : R) : u.1*(F v).1 = v.1 := by
      calc
        _ = -(a*u.1^2)*v.1 := by dsimp [F]; ring
        _ = _ := by rw [u.2]; ring
    apply (Nat.card_le_card_of_injective F ?_).trans (square_roots_one_count m hm)
    intro v w h
    exact Subtype.ext ((recover v).symm.trans ((congrArg (fun z ↦ u.1*z.1) h).trans (recover w)))
  · let _ : IsEmpty R := not_nonempty_iff.mp ne
    change Nat.card R ≤ _
    simp

/-- In each complete block of residues there are at most τ(m) possibilities;
the same estimate includes the final incomplete block. -/
theorem quadratic_interval_count (m a N : ℕ) (hm : Odd m) :
    ((Finset.range (N+1)).filter (fun f ↦ m ∣ a*f^2+1)).card ≤
      (N/m+1)*m.divisors.card := by
  classical
  let _ : NeZero m := ⟨fun h ↦ by simp [h] at hm⟩
  let S := (Finset.range (N+1)).filter (fun f ↦ m ∣ a*f^2+1)
  let R := {z : ZMod m // (a : ZMod m)*z^2 = -1}
  let F (v : S) : Fin (N/m+1) × R := by
    have hv := Finset.mem_filter.mp v.2
    refine (⟨v.1/m, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (Finset.mem_range.mp hv.1)))⟩,
      ⟨(v.1 : ZMod m),?_⟩)
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hv.2
    push_cast at h
    linear_combination h
  have hinj : Function.Injective F := by
    intro v w h
    have q := congrArg (fun x : Fin (N/m+1) × R ↦ x.1.val) h
    have r := congrArg (fun x : Fin (N/m+1) × R ↦ x.2.val.val) h
    change v.1/m = w.1/m at q
    change (v.1 : ZMod m).val = (w.1 : ZMod m).val at r
    simp only [ZMod.val_natCast] at r
    apply Subtype.ext
    calc
      v.1 = v.1 % m + m*(v.1/m) := (Nat.mod_add_div ..).symm
      _ = w.1 := by rw [q,r,Nat.mod_add_div]
  have hcard := Nat.card_le_card_of_injective F hinj
  rw [Nat.card_prod, Nat.card_fin] at hcard
  change S.card ≤ _
  simpa using hcard.trans (Nat.mul_le_mul_left _ (quadratic_class_count hm (a : ZMod m)))

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.quadratic_class_count
#print axioms QuasiperfectNumbers.DivisorSpacing.quadratic_interval_count
