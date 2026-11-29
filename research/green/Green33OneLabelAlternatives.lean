import Green33OneLabelExceptionalOrders
import Green33AsymmetricAlternatives

/-! The two cyclic alternatives for the ordinary Green 33 statement with an
explicit error in the asymmetric case. -/
namespace Green33LongShift
open Filter Finset Green33AsymmetricGap Green33ReflectionRigidity
open scoped Topology Pointwise

theorem ordinary_iff :
    (∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop, ∃ A : Finset (ZMod q),
      A+A=univ ∧ |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε) ↔
    endpointWith (fun _ A => ∃ c,reflectedPart A c=A) ∨
    endpointWith (fun q A => (∀ c,reflectedPart A c≠A) ∧
      1-1024*(A.card:ℝ)^(-((1:ℝ)/12))≤(A.card:ℝ)-Real.sqrt (2*(q:ℝ))) := by
  constructor
  · intro green
    rcases Green33AsymmetricGap.ordinary_iff.mp green with sym|asym
    · exact Or.inl sym
    right
    intro ε hε
    apply (asym (threshold/2-1) (by linarith) ε hε).mono
    rintro q ⟨A,full,near,no,_⟩
    exact ⟨A,full,near,no,one_label_loss A full no⟩
  · rintro (yes|yes) ε hε <;>
      exact (yes ε hε).mono fun _ ⟨A,full,near,_⟩ => ⟨A,full,near⟩

#print axioms ordinary_iff
end Green33LongShift
