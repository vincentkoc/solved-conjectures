import Green51AffineRankTest
import Mathlib.Data.Finset.Preimage

/-! # Independent seven-point binary configurations -/


open Finset Green50Downsets Green51TenDimensions
open scoped Classical Pointwise
namespace Green51DispersedSums
local notation "F" => ZMod 2

def row (j : Fin 7) : Cube 6 := fun v => if j.val=6 ∨ j.val=v.val then 1 else 0

theorem row_facts : Function.Injective row ∧ (∀j,row j≠0) ∧
    ∀T : Finset (Fin 7),(∑j∈T,row j)=0 ↔ T=∅ ∨ T=univ := by decide +kernel

def word {m : ℕ} (p : Fin m × Fin 7) : Fin m → Cube 6 := Pi.single p.1 (row p.2)

theorem word_inj (m : ℕ) : Function.Injective (@word m) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have h := congrFun eq a
  have ac : a=c := by
    by_contra ne
    exact row_facts.2.1 b (by simpa [word,Pi.single_apply,ne,Ne.symm ne] using h)
  subst c
  exact Prod.ext rfl (row_facts.1 (by simpa [word,Pi.single_apply] using h))

def grid (m : ℕ) : Fin m × Fin 7 ↪ (Fin m → Cube 6) := ⟨word,word_inj m⟩
def points (m : ℕ) := univ.map (grid m)

def fibre {m : ℕ} (S : Finset (Fin m × Fin 7)) (i : Fin m) :=
  (S.filter (fun p => p.1=i)).image Prod.snd

theorem in_fibre {m} {S : Finset (Fin m × Fin 7)} {i j} : j∈fibre S i ↔ (i,j)∈S := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact e ▸ h
  · intro h
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem coordinate {m} (S : Finset (Fin m × Fin 7)) (i : Fin m) :
    (∑p∈S,word p) i=∑j∈fibre S i,row j := by
  rw [fibre,sum_image]
  · simp only [Finset.sum_apply,word,Pi.single_apply,sum_filter]
    apply sum_congr rfl;intro p _
    by_cases h : p.1=i <;> simp [h,Ne.symm]
  · intro p hp q hq eq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq

theorem product_of_zero {m} (S : Finset (Fin m × Fin 7)) (z : (∑p∈S,word p)=0) :
    ∃ I : Finset (Fin m),S=I ×ˢ (univ : Finset (Fin 7)) := by
  let I := univ.filter (fun i => fibre S i=univ)
  refine ⟨I,?_⟩
  ext ⟨i,j⟩
  have f := (row_facts.2.2 (fibre S i)).mp ((coordinate S i).symm.trans (congrFun z i))
  rw [←in_fibre,mem_product]
  rcases f with h|h <;> simp [I,h,show (∅ : Finset (Fin 7))≠univ by decide]

end Green51DispersedSums
#print axioms Green51DispersedSums.product_of_zero
