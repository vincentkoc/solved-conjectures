import FernandesSubdirectFibres

/-! The three nontrivial sign patterns of ordered generating pairs have equal size. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Subgroup

variable {G : Type*} [Group G]

abbrev GenPair (G : Type*) [Group G] := {p : G × G // generates p.1 p.2}

abbrev EvenOdd (χ : G →* ℤˣ) :=
  {p : G × G // generates p.1 p.2 ∧ χ p.1=1 ∧ χ p.2= -1}

inductive Pattern
  | evenOdd | oddEven | oddOdd
  deriving DecidableEq

def patternIndex : Pattern ≃ Fin 3 where
  toFun
    | .evenOdd => 0
    | .oddEven => 1
    | .oddOdd => 2
  invFun := ![.evenOdd,.oddEven,.oddOdd]
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Pattern := Fintype.ofEquiv (Fin 3) patternIndex.symm

def Pattern.signs : Pattern → ℤˣ × ℤˣ
  | .evenOdd => (1,-1)
  | .oddEven => (-1,1)
  | .oddOdd => (-1,-1)

theorem signs_injective : Function.Injective Pattern.signs := by decide

theorem pair_subset {x y : G} {K : Subgroup G} (hx : x∈K) (hy : y∈K) : ({x,y}:Set G)⊆K := by
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|h
  · exact hx
  · exact (Set.mem_singleton_iff.mp h) ▸ hy

theorem swap_generates (x y : G) : generates y x ↔ generates x y := by
  unfold generates
  rw [Set.pair_comm]

theorem multiply_generates (x y : G) : generates (x*y) y ↔ generates x y := by
  let K := closure ({x,y}:Set G)
  let L := closure ({x*y,y}:Set G)
  have hKx : x∈K := subset_closure (by simp)
  have hKy : y∈K := subset_closure (by simp)
  have hLx : x*y∈L := subset_closure (by simp)
  have hLy : y∈L := subset_closure (by simp)
  have hx : x∈L := by simpa using L.mul_mem hLx (L.inv_mem hLy)
  have eq : L=K := le_antisymm ((closure_le _).mpr (pair_subset (K.mul_mem hKx hKy) hKy))
    ((closure_le _).mpr (pair_subset hx hLy))
  change L=⊤ ↔ K=⊤
  rw [eq]

def assemble (χ : G →* ℤˣ) : Pattern × EvenOdd χ → GenPair G
  | (.evenOdd,p) => ⟨p.val,p.property.1⟩
  | (.oddEven,p) => ⟨(p.val.2,p.val.1),(swap_generates ..).mpr p.property.1⟩
  | (.oddOdd,p) => ⟨(p.val.1*p.val.2,p.val.2),(multiply_generates ..).mpr p.property.1⟩

theorem assemble_signs (χ : G →* ℤˣ) (u : Pattern × EvenOdd χ) :
    (χ (assemble χ u).val.1,χ (assemble χ u).val.2)=u.1.signs := by
  obtain ⟨t,p⟩ := u
  cases t <;> simp [assemble,Pattern.signs,p.property.2.1,p.property.2.2]

theorem assemble_injective (χ : G →* ℤˣ) : Function.Injective (assemble χ) := by
  rintro ⟨t,p⟩ ⟨s,q⟩ he
  have hs := congrArg (fun a : GenPair G => (χ a.val.1,χ a.val.2)) he
  change (χ (assemble χ (t,p)).val.1,χ (assemble χ (t,p)).val.2)=
    (χ (assemble χ (s,q)).val.1,χ (assemble χ (s,q)).val.2) at hs
  rw [assemble_signs,assemble_signs] at hs
  have htag := signs_injective hs
  change t=s at htag
  subst s
  congr 1
  apply Subtype.ext
  cases t with
  | evenOdd => exact congrArg (fun z : GenPair G => z.val) he
  | oddEven =>
    have h := congrArg (fun z : GenPair G => z.val.swap) he
    exact h
  | oddOdd =>
    have h₁ := congrArg (fun z : GenPair G => z.val.1) he
    have h₂ := congrArg (fun z : GenPair G => z.val.2) he
    change p.val.1*p.val.2=q.val.1*q.val.2 at h₁
    change p.val.2=q.val.2 at h₂
    rw [h₂] at h₁
    exact Prod.ext (mul_right_cancel h₁) h₂

theorem assemble_surjective (χ : G →* ℤˣ) (hχ : Function.Surjective χ) :
    Function.Surjective (assemble χ) := by
  rintro ⟨⟨x,y⟩,h⟩
  change generates x y at h
  have hx := Int.units_eq_one_or (χ x)
  have hy := Int.units_eq_one_or (χ y)
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · have hk : closure ({x,y}:Set G)≤χ.ker := (closure_le _).mpr (pair_subset hx hy)
    rw [show closure ({x,y}:Set G)=⊤ from h] at hk
    obtain ⟨z,hz⟩ := hχ (-1)
    have h1 : χ z=1 := hk (show z∈(⊤:Subgroup G) from trivial)
    exact False.elim (by rw [hz] at h1; exact (by decide : (-1:ℤˣ)≠1) h1)
  · exact ⟨(.evenOdd,⟨(x,y),h,hx,hy⟩),rfl⟩
  · exact ⟨(.oddEven,⟨(y,x),(swap_generates ..).mpr h,hy,hx⟩),rfl⟩
  · have hxy : χ (x*y⁻¹)=1 := by simp [hx,hy]
    have hg : generates (x*y⁻¹) y := (multiply_generates ..).mp (by simpa using h)
    refine ⟨(.oddOdd,⟨(x*y⁻¹,y),hg,hxy,hy⟩),Subtype.ext ?_⟩
    simp [assemble]

noncomputable def parityEquiv (χ : G →* ℤˣ) (hχ : Function.Surjective χ) :
    Pattern × EvenOdd χ ≃ GenPair G :=
  Equiv.ofBijective _ ⟨assemble_injective χ,assemble_surjective χ hχ⟩

theorem three_pattern_count (χ : G →* ℤˣ) (hχ : Function.Surjective χ) [Finite G] :
    3*Nat.card (EvenOdd χ)=Nat.card (GenPair G) := by
  have h := Nat.card_congr (parityEquiv χ hχ)
  rwa [Nat.card_prod,show Nat.card Pattern=3 by simpa using Nat.card_congr patternIndex] at h

#print axioms Arxiv.«2605.12342».GeneratingPairs.parityEquiv
#print axioms Arxiv.«2605.12342».GeneratingPairs.three_pattern_count

end Arxiv.«2605.12342».GeneratingPairs
