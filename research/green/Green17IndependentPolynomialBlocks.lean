import Green17LocalDirectionMinimum

/-! # Combining independently chosen isolated directions in disjoint coordinate blocks -/

namespace Green17IndependentPolynomialBlocks

open Finset MvPolynomial Green17PolynomialColourDirections Green17OrderedDirectionCount
open Green17SharpDegreeCost Green17LocalDirectionMinimum

variable {J : Type*} [Fintype J] (k : J → ℕ)

abbrev width (j : J) := 4*k j-2

noncomputable def coord : ((j : J) × Fin (width k j)) ≃ Fin (cost k) :=
  Fintype.equivFinOfCardEq (by simp [cost,width,Fintype.card_sigma])

theorem isolated (d : ℕ) : ∃ p : MvPolynomial (Fin (4*d-2)) (ZMod 3),
    p.totalDegree ≤ d ∧ eval 0 p=0 ∧ ∀ b, eval (dir b) p=0 → eval (-dir b) p=0 → b=fun _ => false := by
  obtain ⟨p,hd,h0,hc⟩ := at_budget d
  refine ⟨p,hd,h0,?_⟩
  intro b h1 h2
  have z : (fun _ : Fin (4*d-2) => false) ∈ good (level p) 0 :=
    zero_good (mem_filter.mpr ⟨mem_univ _,h0⟩)
  have hb : b ∈ good (level p) 0 := by
    simpa only [good,level,mem_filter,mem_univ,true_and,zero_add,twice] using And.intro h1 h2
  exact (card_le_one.mp hc.le) b hb _ z

theorem blocks : ∃ p : J → MvPolynomial (Fin (cost k)) (ZMod 3),
    (∀ j, (p j).totalDegree ≤ k j) ∧ (∀ j, eval 0 (p j)=0) ∧
      ∀ b, (∀ j, eval (dir b) (p j)=0 ∧ eval (-dir b) (p j)=0) → b=fun _ => false := by
  classical
  choose q hq h0 hsingle using fun j => isolated (k j)
  let idx (j : J) (i : Fin (width k j)) := coord k ⟨j,i⟩
  refine ⟨fun j => rename (idx j) (q j),?_,?_,?_⟩
  · intro j
    exact (totalDegree_rename_le ..).trans (hq j)
  · intro j
    rw [eval_rename]
    exact h0 j
  · intro b hb
    funext i
    obtain ⟨⟨j,u⟩,rfl⟩ := (coord k).surjective i
    have h := hb j
    simp only [eval_rename] at h
    have local_eq := hsingle j (b ∘ idx j) h.1 h.2
    exact congrFun local_eq u

end Green17IndependentPolynomialBlocks

#print axioms Green17IndependentPolynomialBlocks.width
#print axioms Green17IndependentPolynomialBlocks.coord
#print axioms Green17IndependentPolynomialBlocks.isolated
#print axioms Green17IndependentPolynomialBlocks.blocks
