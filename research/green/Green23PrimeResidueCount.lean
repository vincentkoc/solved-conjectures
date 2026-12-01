import Green23PrimeLegClasses
import Green23PositiveLegPairs

/-! Exact number of common primitive leg residues at each prime. -/

namespace Green23PrimeResidueCount

open Green23ResidueCharts Green23PrimeLegClasses Green23PositiveLegPairs

noncomputable def commonUnits (p : ℕ) [Fact p.Prime] : Finset (ZMod p)ˣ := by
  classical
  exact Finset.univ.filter (fun r ↦ Occurs (fun x y ↦ x = (r:ZMod p) ∧ y = r) 0)

theorem mem_common {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) :
    r ∈ commonUnits p ↔ Occurs (fun x y ↦ x = (r:ZMod p) ∧ y = r) 0 := by
  classical
  simp [commonUnits]

theorem split_of_common {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (h : Occurs (fun x y ↦ x = r ∧ y = r) 0) : p%8=1 ∨ p%8=7 := by
  obtain ⟨x,y,hx,hy,hg,hs,ex,ey⟩ := h
  have hw : Witness p 1 x y :=
    ⟨hx,hy,(ZMod.natCast_eq_natCast_iff ..).mp (ex.trans ey.symm),hg.gcd_eq_one,hs⟩
  have hp : p.Prime := Fact.out
  have hh := admissible_of_witness hp.pos hw
  simp only [Nat.gcd_one_right, Nat.div_one] at hh
  exact hh p hp (dvd_refl p)

theorem no_zero_class {p : ℕ} [Fact p.Prime] :
    ¬Occurs (fun x y : ZMod p ↦ x = 0 ∧ y = 0) 0 := by
  rintro ⟨x,y,_,_,hg,_,ex,ey⟩
  have px := (ZMod.natCast_eq_zero_iff x p).mp ex
  have py := (ZMod.natCast_eq_zero_iff y p).mp ey
  have hd := Nat.dvd_gcd px py
  rw [hg.gcd_eq_one] at hd
  exact (Fact.out : p.Prime).not_dvd_one hd

theorem count_one {p : ℕ} [Fact p.Prime] (hp1 : p % 8 = 1) :
    2*(commonUnits p).card = p-1 := by
  classical
  have hp : p.Prime := Fact.out
  have h2 : p ≠ 2 := by omega
  obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr (Or.inl hp1)
  have ha' : a^2=2 := by simpa only [pow_two] using ha.symm
  obtain ⟨b,hb⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using h2)
  let P := fun r : (ZMod p)ˣ ↦ Occurs (fun x y ↦ x = (r:ZMod p) ∧ y = r) 0
  have swap (r : (ZMod p)ˣ) : P r ↔ ¬P (b*r) := by
    dsimp only [P]
    rw [prime_one hp1 ha' r.ne_zero,prime_one hp1 ha' (b*r).ne_zero,Units.val_mul,
      map_mul (quadraticChar (ZMod p)) (b:ZMod p) (r:ZMod p),hb]
    have nr := quadraticChar_dichotomy r.ne_zero
    have nc : 2*(1+a) ≠ 0 := by
      intro e
      have h2' : (2:ZMod p) ≠ 0 := by
        intro hz
        have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
      have ea := (mul_eq_zero.mp e).resolve_left h2'
      have ea' : a = -1 := by linear_combination ea
      rw [ea'] at ha'
      norm_num at ha'
      exact one_ne_zero (by linear_combination -ha')
    rcases nr with e|e <;> rcases quadraticChar_dichotomy nc with f|f <;> simp [e,f]
  have eqc : (Finset.univ.filter P).card = (Finset.univ.filter (fun r ↦ ¬P r)).card := by
    apply Finset.card_equiv (Equiv.mulLeft b)
    intro r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact swap r
  have eqs := Finset.card_filter_add_card_filter_not (s:=Finset.univ) P
  rw [← eqc, Finset.card_univ, ZMod.card_units] at eqs
  change 2*(Finset.univ.filter P).card = _
  omega

theorem prime_residue_count {p : ℕ} [Fact p.Prime] :
    (commonUnits p).card = if p%8=7 then p-1 else if p%8=1 then (p-1)/2 else 0 := by
  classical
  split_ifs with h7 h1
  · have hall : commonUnits p = Finset.univ := by
      ext r
      simpa only [mem_common, Finset.mem_univ, iff_true] using prime_seven h7 r.ne_zero 0
    rw [hall,Finset.card_univ,ZMod.card_units]
  · have := count_one h1
    omega
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact (split_of_common ((mem_common r).mp hr)).elim h1 h7

end Green23PrimeResidueCount
