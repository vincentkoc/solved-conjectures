import Green51RareHyperplaneSections

/-! # Necessary edge minima at prescribed section sizes -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51FoldedBalance

/-- The sum of the directed internal edge counts in the folded cube. -/
def edgeCount {h : ℕ} (C : Finset (Cube h)) (A : Finset (Cube h)) :=
  ∑ i : C,(representatives A i.val).card

/-- The least directed internal edge count for a section with exactly k points. -/
noncomputable def leastEdges {h : ℕ} (C : Finset (Cube h)) (k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ A : Finset (Cube h), A.card=k ∧ edgeCount C A=s}

theorem edges_le {h : ℕ} (C : Finset (Cube h)) (A : Finset (Cube h)) :
    leastEdges C A.card≤edgeCount C A := Nat.sInf_le ⟨A,rfl,rfl⟩

theorem attain {h k : ℕ} (C : Finset (Cube h)) (cap : k≤2^h) :
    ∃ A : Finset (Cube h), A.card=k ∧ edgeCount C A=leastEdges C k := by
  have room : k≤(univ : Finset (Cube h)).card := by
    simpa [Green50Downsets.Cube,Green53ParityThreshold.F] using cap
  obtain ⟨A,_,size⟩ := exists_subset_card_eq room
  exact Nat.sInf_mem (s:={s : ℕ | ∃ A : Finset (Cube h), A.card=k ∧ edgeCount C A=s})
    ⟨_,A,size,rfl⟩

theorem necessary {n K M : ℕ} (bad : obstructed n K M) :
    ∃ h t : ℕ, t+h=n ∧ ∃ e : (Cube t × Cube h) ≃ₗ[F] Cube n, ∃ C : Finset (Cube h),
      ShortestOddCircuit C C ∧ Submodule.span F (C : Set (Cube h))=⊤ ∧
      ∃ k : Cube t → ℕ, (∀ y,k y≤2^h) ∧ K≤∑ y,k y ∧ (∑ y,leastEdges C (k y))≤C.card*M := by
  obtain ⟨h,t,dims,e,C,c,span,A,mass,cols⟩ := (exact_sections n K M).mp bad
  refine ⟨h,t,dims,e,C,c,span,fun y => (A y).card,?_,mass,?_⟩
  · intro y
    simpa [Green50Downsets.Cube,Green53ParityThreshold.F] using (A y).card_le_univ
  · apply (sum_le_sum (s:=univ) (fun y _ => edges_le C (A y))).trans
    unfold edgeCount
    rw [sum_comm]
    simpa using sum_le_sum (s:=(univ : Finset C)) (fun i _ => cols i.val i.property)

end Green51FoldedBalance

#print axioms Green51FoldedBalance.edgeCount
#print axioms Green51FoldedBalance.leastEdges
#print axioms Green51FoldedBalance.edges_le
#print axioms Green51FoldedBalance.attain
#print axioms Green51FoldedBalance.necessary
