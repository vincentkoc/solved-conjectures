import Green17OrderedDirectionCount

/-! # Restricted progressions from pointwise Boolean-direction certificates -/

namespace Green17PointwisePolynomialCertificates

open Finset Green17 MvPolynomial Green17OrderedDirectionCount Green17BooleanGridWeight

variable {n : ℕ} {A : Finset (Fin n → ZMod 3)}

/-- At each starting point the witness may use a different polynomial. Its
nonvanishing locus on the Boolean cube certifies both remaining endpoints. -/
def Certified (A : Finset (Fin n → ZMod 3)) (D : ℕ) : Prop :=
  ∀ x ∈ A, ∃ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ D ∧ eval 0 p ≠ 0 ∧
    ∀ b, eval (dir b) p ≠ 0 → b ∈ good A x

theorem weight_eq (p : MvPolynomial (Fin n) (ZMod 3)) :
    weight p=(univ.filter fun b => eval (dir b) p ≠ 0).card := by
  rw [Finset.card_filter]
  unfold weight
  apply sum_congr rfl
  intro b _
  change (if eval (dir b) p=0 then 0 else 1) = _
  split_ifs <;> simp_all

theorem at_point {p : MvPolynomial (Fin n) (ZMod 3)} {x} {D : ℕ}
    (hd : p.totalDegree ≤ D) (h0 : eval 0 p ≠ 0)
    (valid : ∀ b, eval (dir b) p ≠ 0 → b ∈ good A x) :
    2^n ≤ (good A x).card*2^D := by
  have hz : (fun _ : Fin n => false) ∈ (univ.filter fun b => eval (dir b) p ≠ 0) := by
    apply mem_filter.mpr
    rw [(dir_zero_iff _).mpr rfl]
    exact ⟨mem_univ _,h0⟩
  have hp : 0 < weight p := (weight_eq p) ▸ card_pos.mpr ⟨_,hz⟩
  refine (lower p D hd hp).trans (Nat.mul_le_mul_right _ ?_)
  rw [weight_eq]
  exact card_le_card (fun b hb => valid b (mem_filter.mp hb).2)

theorem global {D : ℕ} (h : Certified A D) :
    A.card*2^n ≤ (numRestrictedAPs A+A.card)*2^D := by
  rw [←full_count,sum_mul]
  calc
    _ = ∑ _x ∈ A, 2^n := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      obtain ⟨p,hd,h0,valid⟩ := h x hx
      exact at_point hd h0 valid

theorem zero_obstruction {D : ℕ} (h : Certified A D) (hn : D<n) (ne : A.Nonempty) :
    0 < numRestrictedAPs A := by
  by_contra! bad
  have hle := global h
  rw [Nat.eq_zero_of_le_zero bad,zero_add] at hle
  have hh := Nat.le_of_mul_le_mul_left hle (card_pos.mpr ne)
  exact (Nat.pow_lt_pow_right (by decide : 1<2) hn).not_ge hh

end Green17PointwisePolynomialCertificates

#print axioms Green17PointwisePolynomialCertificates.Certified
#print axioms Green17PointwisePolynomialCertificates.weight_eq
#print axioms Green17PointwisePolynomialCertificates.at_point
#print axioms Green17PointwisePolynomialCertificates.global
#print axioms Green17PointwisePolynomialCertificates.zero_obstruction
