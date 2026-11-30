import FormalConjectures.Wikipedia.Lemoine

/-! # Counting representations in the pinned Lemoine conjecture -/

open Finset
namespace Lemoine.RepresentationCounts

def witnesses (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun q ↦ q.Prime ∧ 2*q ≤ n ∧ (n-2*q).Prime

theorem witness_iff {n q : ℕ} :
    q ∈ witnesses n ↔ ∃ p, p.Prime ∧ q.Prime ∧ p+2*q=n := by
  simp only [witnesses,mem_filter,mem_range]
  constructor
  · rintro ⟨_,hq,hle,hp⟩
    exact ⟨n-2*q,hp,hq,by omega⟩
  · rintro ⟨p,hp,hq,rfl⟩
    exact ⟨by omega,hq,by omega,by simpa using hp⟩

theorem original_type : (type_of% Lemoine.lemoine_conjecture) ↔
    ∀ n : ℕ, 6 < n → Odd n → (witnesses n).Nonempty := by
  constructor
  · intro h n size odd
    obtain ⟨p,q,hp,hq,e⟩ := h n size odd
    exact ⟨q,witness_iff.mpr ⟨p,hp,hq,e⟩⟩
  · intro h n size odd
    obtain ⟨q,hq⟩ := h n size odd
    obtain ⟨p,hp,hq,e⟩ := witness_iff.mp hq
    exact ⟨p,q,hp,hq,e⟩

/-- Every prime pair in a rectangle contributes its own witness to the
first moment on the allowed set of sums. -/
theorem rectangle_mass (P Q T : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (inside : ∀ p ∈ P, ∀ q ∈ Q, p+2*q ∈ T) :
    P.card*Q.card ≤ ∑ n ∈ T,(witnesses n).card := by
  let code (v : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨v.1+2*v.2,v.2⟩
  have lower : (P ×ˢ Q).card ≤ (T.sigma witnesses).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨p,q⟩ hpq
      obtain ⟨hp,hq⟩ := mem_product.mp hpq
      exact mem_sigma.mpr ⟨inside p hp q hq,witness_iff.mpr ⟨p,hP p hp,hQ q hq,rfl⟩⟩
    · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ e
      have first : p+2*q=p'+2*q' := congrArg Sigma.fst e
      have second : q=q' := congrArg (fun t : Σ _ : ℕ, ℕ ↦ t.2) e
      congr 1; omega
  simpa only [card_product,card_sigma] using lower

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.witness_iff
#print axioms Lemoine.RepresentationCounts.original_type
#print axioms Lemoine.RepresentationCounts.rectangle_mass
