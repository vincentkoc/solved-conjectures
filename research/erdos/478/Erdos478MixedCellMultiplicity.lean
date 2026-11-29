import Erdos478HeterogeneousDeterminantCharge

/-! # Rational-key multiplicity for arbitrary paired factorial windows -/
namespace Erdos478.WeightedOverlaps
open Finset Real AnchorQuotients RisingOverlaps RisingOverlaps.RationalWindow
open scoped Classical
noncomputable section
variable {ι : Type*} {p ℓ v : ℕ} [Fact p.Prime]

theorem cell_key_cap (D : Finset ι) (u w : ι → Position ℓ v p) (c e : Anchor ℓ v p → ZMod p)
    {L h M k : ℕ} (inject : Set.InjOn u D) (left : ∀ x∈D,L ≤ (u x).2 ∧ (u x).2≤h)
    (right : ∀ x∈D,M ≤ (w x).2 ∧ (w x).2≤k)
    (matched : ∀ x∈D,valAt (u x).1 (c (u x).1) (u x).2=valAt (w x).1 (e (w x).1) (w x).2)
    (apart : ∀ x∈D,u x≠w x) (a b : Anchor ℓ v p) (r : ℚ) :
    let E := (D.filter fun x => anchorPair u w x=(a,b)).filter fun x => rationalKey u w x=r
    E.card≤3 ∧ (Shared a b ∨ 0<L ∨ 0<M → E.card≤2) ∧ (¬Shared a b → 0<L → 0<M → E.card≤1) := by
  let E := (D.filter fun x => anchorPair u w x=(a,b)).filter fun x => rationalKey u w x=r
  have get (x : ι) (m : x∈E) : x∈D ∧ (u x).1=a ∧ (w x).1=b ∧ matchKey a b (u x).2 (w x).2=r := by
    obtain ⟨m,key⟩ := mem_filter.mp m
    obtain ⟨mx,tag⟩ := mem_filter.mp m
    have A : (u x).1=a := congrArg (fun q : Anchor ℓ v p × Anchor ℓ v p => q.1) tag
    have B : (w x).1=b := congrArg (fun q : Anchor ℓ v p × Anchor ℓ v p => q.2) tag
    exact ⟨mx,A,B,by simpa only [rationalKey,A,B] using key⟩
  apply cap_at_key (i:=fun x => (u x).2) (j:=fun x => (w x).2) (D:=E) (c:=c a) (e:=e b)
  · intro x mx y my eq
    have X := get x mx
    have Y := get y my
    exact inject X.1 Y.1 (Prod.ext (X.2.1.trans Y.2.1.symm) eq)
  · exact fun x mx => left x (get x mx).1
  · exact fun x mx => right x (get x mx).1
  · intro x mx
    obtain ⟨dx,A,B,_⟩ := get x mx
    simpa only [A,B] using matched x dx
  · exact fun x mx y my => (get x mx).2.2.2.trans (get y my).2.2.2.symm
  · intro x mx
    obtain ⟨dx,A,B,_⟩ := get x mx
    by_cases diff : a=b
    · exact Or.inr (fun eq => apart x dx (Prod.ext (A.trans (diff.trans B.symm)) eq))
    · exact Or.inl diff

#print axioms cell_key_cap
end
end Erdos478.WeightedOverlaps
