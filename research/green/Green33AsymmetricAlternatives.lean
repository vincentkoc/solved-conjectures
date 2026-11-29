import Green33AsymmetricOrderGap

/-! Two alternatives for witnesses to the pinned ordinary Green 33 predicate. -/
namespace Green33AsymmetricGap
open Finset Filter Green33ReflectionRigidity
open scoped Topology Pointwise

def endpointWith (P : ∀ q : ℕ+, Finset (ZMod q) → Prop) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop, ∃ A : Finset (ZMod q),
    A+A=univ ∧ |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε ∧ P q A

/-- Either symmetric witnesses attain the ordinary endpoint, or asymmetric
witnesses approach it while paying every fixed additive cost below the threshold. -/
theorem ordinary_iff :
    (∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop, ∃ A : Finset (ZMod q),
      A+A=univ ∧ |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε) ↔
    endpointWith (fun _ A => ∃ c,reflectedPart A c=A) ∨
      ∀ δ : ℝ, δ<threshold/2 → endpointWith (fun q A =>
        (∀ c,reflectedPart A c≠A) ∧ δ<(A.card:ℝ)-Real.sqrt (2*(q:ℝ))) := by
  constructor
  · intro green
    by_cases yes : endpointWith (fun _ A => ∃ c,reflectedPart A c=A)
    · exact Or.inl yes
    right
    unfold endpointWith at yes
    push_neg at yes
    obtain ⟨η,hη,missing⟩ := yes
    intro δ hd ε hε
    apply (((green (min ε η) (lt_min hε hη)).and_eventually missing).and_eventually
      (cyclic_rigidity hd)).mono
    rintro q ⟨⟨⟨A,full,near⟩,none⟩,rigid⟩
    have asym : ∀ c,reflectedPart A c≠A := none A full (near.trans_le (min_le_right ..))
    refine ⟨A,full,near.trans_le (min_le_left ..),asym,?_⟩
    by_contra! low
    obtain ⟨c,h⟩ := rigid A full low
    exact asym c h
  · rintro (yes|asym) ε hε
    · exact (yes ε hε).mono fun _ ⟨A,full,near,_⟩ => ⟨A,full,near⟩
    · exact (asym (threshold/2-1) (by linarith) ε hε).mono
        fun _ ⟨A,full,near,_⟩ => ⟨A,full,near⟩

#print axioms ordinary_iff
end Green33AsymmetricGap
