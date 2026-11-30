import Erdos722SubfieldOrderRigidity

/-! Realization of the divisor spectrum in the given ambient binary field. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem embeds_at_divisor {e d : ℕ} (he : 0<e) (ed : e∣d) (order : Nat.card K=2^d) :
    Nonempty (GaloisField 2 e →+* K) := by
  let : Algebra (ZMod 2) K := ZMod.algebra _ _
  have dd : Module.finrank (ZMod 2) K=d := Nat.pow_right_injective (by decide : 1<2)
    ((FiniteField.pow_finrank_eq_natCard 2 K).trans order)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank (ZMod 2) (GaloisField 2 e) ∣ Module.finrank (ZMod 2) K by
      rwa [GaloisField.finrank 2 he.ne',dd])
  exact ⟨f.toRingHom⟩

theorem order_spectrum {d n : ℕ} (order : Nat.card K=2^d) :
    (∃ U : Finset (OnePoint K),isSubfieldLine U ∧ U.card=n) ↔
    ∃ e : ℕ, 0<e ∧ e∣d ∧ n=2^e+1 := by
  constructor
  · rintro ⟨U,hu,rfl⟩
    exact line_order order hu
  · rintro ⟨e,he,ed,rfl⟩
    let : Fintype (GaloisField 2 e) := Fintype.ofFinite _
    obtain ⟨f⟩ := embeds_at_divisor he ed order
    refine ⟨Sublines.subline f (Equiv.refl _) 1,⟨f.fieldRange,1,subline_support f 1⟩,?_⟩
    rw [embedded_size,GaloisField.card 2 e he.ne']

theorem prime_exponent {d : ℕ} (prime : d.Prime) (order : Nat.card K=2^d)
    {U : Finset (OnePoint K)} (hu : isSubfieldLine U) : U.card=3 ∨ U=univ := by
  obtain ⟨e,_,ed,size⟩ := line_order order hu
  rcases (Nat.dvd_prime prime).mp ed with one|all
  · exact Or.inl (by simpa only [one,pow_one] using size)
  · apply Or.inr
    apply eq_univ_of_card
    rw [size,all,show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option,
      ←Nat.card_eq_fintype_card,order]

#print axioms embeds_at_divisor
#print axioms order_spectrum
#print axioms prime_exponent
end Erdos722.TwoPunctures
