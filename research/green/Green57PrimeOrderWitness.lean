import Green57EquivariantKernelImages
import Green57SubgroupSupportTransfer

/-! Transport a finite cyclic separator to its prescribed copy in an arbitrary
ambient group. Cauchy's theorem supplies a copy at each prime divisor. -/

namespace Green57PrimeOrderWitness

open Green57 Green57EquivariantKernelImages Green57SubgroupSupportTransfer

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem values {A : Type*} [AddCommGroup A] [Fintype A]
    (H : AddSubgroup G) [Fintype H] (e : A ≃+ H) (a : A → ℂ) :
    let b := zeroExtend H (a ∘ e.symm)
    supportFn G b (Φ' G) = supportFn A a (Φ' A) ∧
    supportFn G b (Φ G) = supportFn A a (Φ A) := by
  dsimp only
  constructor
  · rw [restricted_value, support e, restricted_image]
  · rw [full_value, support e, full_image]

theorem prime_copy (p : ℕ) [Fact p.Prime] (h : p ∣ Fintype.card G) :
    ∃ H : AddSubgroup G, Nonempty (ZMod p ≃+ H) := by
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p h
  let H := AddSubgroup.zmultiples x
  have sz : Nat.card H = p := (Nat.card_zmultiples x).trans hx
  refine ⟨H,?_⟩
  exact ⟨(ZMod.ringEquivCongr sz.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv (G := H) inferInstance)⟩

theorem witness (p : ℕ) [Fact p.Prime] (h : p ∣ Fintype.card G) (a : ZMod p → ℂ) :
    ∃ b : G → ℂ, (∀ t ∈ Set.range b, t = 0 ∨ t ∈ Set.range a) ∧
      (∃ H : AddSubgroup G, Nat.card H = p ∧ ∀ x ∉ H, b x = 0) ∧
      supportFn G b (Φ' G) = supportFn (ZMod p) a (Φ' (ZMod p)) ∧
      supportFn G b (Φ G) = supportFn (ZMod p) a (Φ (ZMod p)) := by
  classical
  obtain ⟨H,⟨e⟩⟩ := prime_copy p h
  let _ := Fintype.ofFinite H
  refine ⟨zeroExtend H (a ∘ e.symm), ?_, ⟨H, ?_, ?_⟩, values H e a⟩
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ H
    · exact Or.inr ⟨e.symm ⟨x,hx⟩, by simp [zeroExtend,hx]⟩
    · exact Or.inl (by simp [zeroExtend,hx])
  · rw [← Nat.card_congr e.toEquiv, Nat.card_zmod]
  · intro x hx
    simp [zeroExtend,hx]

theorem gap_of_prime (p : ℕ) [Fact p.Prime] (h : p ∣ Fintype.card G) (a : ZMod p → ℂ)
    (gap : supportFn (ZMod p) a (Φ' (ZMod p)) < supportFn (ZMod p) a (Φ (ZMod p))) :
    Φ G ≠ Φ' G := by
  obtain ⟨b,_,_,small,large⟩ := witness p h a
  intro eqn
  rw [← small, ← large, eqn] at gap
  exact lt_irrefl _ gap

end Green57PrimeOrderWitness

#print axioms Green57PrimeOrderWitness.values
#print axioms Green57PrimeOrderWitness.prime_copy
#print axioms Green57PrimeOrderWitness.witness
#print axioms Green57PrimeOrderWitness.gap_of_prime
