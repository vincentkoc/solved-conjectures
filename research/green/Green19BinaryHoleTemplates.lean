import Green19CornerQuotientModels

/-! Complete mappings and surjections for every binary codimension of at least two. -/

open Finset Green19FiniteWedgeCounts Green19QuotientTransversalCounts

namespace Green19BinaryHoleTemplates

noncomputable def restrict {n j : ℕ} (hj : j≤n) : 𝔽₂ n →+ 𝔽₂ j where
  toFun f i := f (Fin.castLE hj i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrict_surjective {n j : ℕ} (hj : j≤n) : Function.Surjective (restrict hj) := by
  intro f
  refine ⟨fun i => if h : (i:ℕ)<j then f ⟨i,h⟩ else 0,?_⟩
  ext i
  simp [restrict,i.isLt]

theorem field_slope {j : ℕ} (hj : 2≤j) :
    ∃ σ : GaloisField 2 j → GaloisField 2 j, Function.Bijective σ ∧ Function.Bijective (fun u => u+σ u) := by
  classical
  let K := GaloisField 2 j
  let _ : Fintype K := Fintype.ofFinite _
  have card : Fintype.card K=2^j := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 j (by omega)
  have large : 2<Fintype.card K := by
    rw [card]
    calc 2 < 2^(2:ℕ) := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hj
  obtain ⟨a,b,c,ab,ac,bc⟩ := Fintype.two_lt_card_iff.mp large
  have avail : ∃ t : K, t≠0 ∧ t≠ -1 := by
    by_contra! h
    have each (x : K) : x=0 ∨ x= -1 := by by_cases h0 : x=0; exact Or.inl h0; exact Or.inr (h x h0)
    rcases each a with p|p <;> rcases each b with q|q <;> rcases each c with r|r <;> grind
  obtain ⟨t,t0,tm⟩ := avail
  have v : (1:K)+t≠0 := by intro h; apply tm; linear_combination h
  refine ⟨fun x => t*x,?_,?_⟩
  · exact (Equiv.mulLeft₀ t t0).bijective
  · have h : Function.Bijective (fun x : K => (1+t)*x) := (Equiv.mulLeft₀ (1+t) v).bijective
    simpa only [add_mul,one_mul] using h

noncomputable def field_map {n j : ℕ} (h : j≤n) (hj : 2≤j) : 𝔽₂ n →+ GaloisField 2 j :=
  let e : 𝔽₂ j ≃ₗ[ZMod 2] GaloisField 2 j :=
    LinearEquiv.ofFinrankEq _ _ (by simp [GaloisField.finrank 2 (show j≠0 by omega)])
  e.toAddEquiv.toAddMonoidHom.comp (restrict h)

theorem field_surjective {n j : ℕ} (h : j≤n) (hj : 2≤j) : Function.Surjective (field_map h hj) := by
  unfold field_map
  exact LinearEquiv.surjective _ |>.comp (restrict_surjective h)

theorem multiplicity_card {G Q : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup Q] [Fintype Q]
    (φ : G →+ Q) (hf : Function.Surjective φ) :
    (Fintype.card Q:ℤ)*multiplicity φ 0=Fintype.card G := by
  classical
  calc _ = ∑ t : Q, multiplicity φ t := by
             simp_rw [uniform φ hf _ 0]
             simp
       _ = ∑ x : G, ∑ t : Q, bit (φ x=t) := by unfold Green19QuotientTransversalCounts.multiplicity; rw [sum_comm]
       _ = _ := by
             have f (x : G) : (∑ t : Q, bit (φ x=t))=1 := by
               calc _ = ∑ t : Q, bit (t∈({φ x}:Finset Q)) := by
                          apply sum_congr rfl
                          intro t _
                          simp [eq_comm]
                    _ = _ := by simpa using Green19AggregateCornerCount.sum_bit ({φ x}:Finset Q)
             simp [f]

end Green19BinaryHoleTemplates
