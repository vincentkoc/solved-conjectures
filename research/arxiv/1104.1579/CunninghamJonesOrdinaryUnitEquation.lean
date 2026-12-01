import CunninghamJonesUnitPlaceBudget
import CunninghamJonesUnitEquationCounts

/-! Transfer to the nondegenerate S-unit equations of Evertse's Theorem 3. -/
namespace CunninghamChain.JonesUnitEquations
open NumberField Finset
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

instance towerNumberField (j : ℕ) : NumberField (Tower j) := {}

def evertseBound (n s : ℕ) := (2^35*n^2)^(n^3*s)

def ordinaryEquation {ι K : Type} [Fintype ι] [Field K] [NumberField K] (a w : ι→K) : Prop :=
  (∀ i,∃ h : w i≠0,Units.mk0 (w i) h∈(finitePlaces K).unit K) ∧
  (∑ i,a i*w i)=1 ∧ Nonvanishing univ (fun i=>a i*w i)

/-- Evertse, Invent. Math. 122 (1995), Theorem 3, specialized to the places
above 2 and 3 and all archimedean places. This input is explicit. -/
def EvertseInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a : ι→K), (∀ i,a i≠0) →
  ∃ S : Finset (ι→K), S.card≤evertseBound (Fintype.card ι) (placeCount K) ∧
    ∀ w,ordinaryEquation a w → w∈S

theorem restrict_equation {j : ℕ} {s u : Finset (Node j)} {v : Node j→Tower j}
    (e : equation s u v) : ordinaryEquation (fun i : u=>weight s point i.val) (fun i=>v i.val) := by
  refine ⟨fun i=>⟨(e.1 i i.property).1,ordinary_unit _ (e.1 i i.property)⟩,?_,?_⟩
  · exact (sum_attach u (fun i=>weight s point i*v i)).trans e.2.2.1
  · intro t _ ne
    let emb : u ↪ Node j := ⟨Subtype.val,Subtype.val_injective⟩
    have sub : t.map emb⊆u := by
      intro i hi
      obtain ⟨k,_,rfl⟩:=mem_map.mp hi
      exact k.property
    have h:=e.2.2.2 (t.map emb) sub ne.map
    simpa only [sum_map,emb,Function.Embedding.coeFn_mk] using h

theorem extend_equation_bank {j : ℕ} (input : EvertseInput (Tower j)) (s u : Finset (Node j))
    (sub : u⊆s) (hn : u.Nonempty) :
    ∃ S : Finset (Node j→Tower j), S.card≤evertseBound u.card (placeCount (Tower j)) ∧
      ∀ v,equation s u v → v∈S := by
  have : Nonempty u := hn.to_subtype
  obtain ⟨S,sc,cv⟩ := input u (fun i : u=>weight s point i.val) (fun i=>weight_ne_zero (sub i.property))
  let extend := fun (w : u→Tower j) (i : Node j)=>if h : i∈u then w ⟨i,h⟩ else 1
  refine ⟨S.image extend,card_image_le.trans (by simpa using sc),?_⟩
  intro v e
  refine mem_image.mpr ⟨_,cv _ (restrict_equation e),?_⟩
  funext i
  by_cases h : i∈u
  · simp [extend,h]
  · simp [extend,h,e.2.1 i h]

#print axioms extend_equation_bank
end
end CunninghamChain.JonesUnitEquations
