import FormalConjectures.Arxiv.«2605.12342».Conjecture1
import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Proper subdirect subgroups in Fernandes' equal-sign product. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Equiv.Perm Subgroup

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

def generates {G : Type*} [Group G] (x y : G) : Prop := closure ({x,y}:Set G)=⊤

theorem mem_equal_sign {m n : ℕ} (x : Sym m × Sym n) :
    x∈gammaSubgroup m n ↔ sign x.1=sign x.2 := by
  change sign x.1*(sign x.2)⁻¹=1 ↔ _
  exact mul_inv_eq_one

theorem full_of_alternating {m n : ℕ} (I : Subgroup (Sym m × Sym n))
    (hI : I≤gammaSubgroup m n) (hy : Function.Surjective (Prod.snd ∘ I.subtype))
    (halt : alternatingGroup (Fin m)≤I.goursatFst) : I=gammaSubgroup m n := by
  apply le_antisymm hI
  rintro ⟨x,y⟩ hxy
  obtain ⟨⟨⟨u,w⟩,hu⟩,he⟩ := hy y
  change w=y at he
  subst w
  have hs := (mem_equal_sign _).mp hxy
  have ht := (mem_equal_sign _).mp (hI hu)
  have hh : x*u⁻¹∈alternatingGroup (Fin m) := by
    change sign (x*u⁻¹)=1
    simp only [map_mul,map_inv]
    exact mul_inv_eq_one.mpr (hs.trans ht.symm)
  have hleft := (mem_goursatFst (I:=I)).mp (halt hh)
  simpa using I.mul_mem hleft hu

theorem fst_kernel_trivial {m n : ℕ} (hm : 5≤ m) (I : Subgroup (Sym m × Sym n))
    (hI : I≤gammaSubgroup m n) (hx : Function.Surjective (Prod.fst ∘ I.subtype))
    (hy : Function.Surjective (Prod.snd ∘ I.subtype)) (hp : I≠gammaSubgroup m n) :
    I.goursatFst=⊥ := by
  by_contra hn
  let _ : I.goursatFst.Normal := normal_goursatFst hx
  have hnt := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  exact hp (full_of_alternating I hI hy (alternatingGroup_le_of_normal (by simpa using hm) hnt))

theorem snd_injective_of_proper {m n : ℕ} (hm : 5≤ m) (I : Subgroup (Sym m × Sym n))
    (hI : I≤gammaSubgroup m n) (hx : Function.Surjective (Prod.fst ∘ I.subtype))
    (hy : Function.Surjective (Prod.snd ∘ I.subtype)) (hp : I≠gammaSubgroup m n) :
    Function.Injective (Prod.snd ∘ I.subtype) := by
  have hbot := fst_kernel_trivial hm I hI hx hy hp
  intro x y h
  have he : x.val.2=y.val.2 := h
  have hd := I.mul_mem x.property (I.inv_mem y.property)
  have eq : x.val*y.val⁻¹=(x.val.1*y.val.1⁻¹,1) := by
    ext <;> simp [he]
  rw [eq] at hd
  have hf := (mem_goursatFst (I:=I)).mpr hd
  rw [hbot,mem_bot,mul_inv_eq_one] at hf
  exact Subtype.ext (Prod.ext hf he)

theorem full_of_distinct_degrees {m n : ℕ} (hm : 5≤ m) (hn : n< m) (I : Subgroup (Sym m × Sym n))
    (hI : I≤gammaSubgroup m n) (hx : Function.Surjective (Prod.fst ∘ I.subtype))
    (hy : Function.Surjective (Prod.snd ∘ I.subtype)) : I=gammaSubgroup m n := by
  by_contra hp
  have hu := Nat.card_le_card_of_injective _ (snd_injective_of_proper hm I hI hx hy hp)
  have hl := Nat.card_le_card_of_surjective _ hx
  have h : Nat.factorial m≤Nat.factorial n := by
    simpa only [Sym,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] using hl.trans hu
  have h₂ : n.factorial< m.factorial := by
    by_cases hz : n=0
    · subst n
      simpa using (Nat.one_lt_factorial.mpr (by omega : 1< m))
    · exact Nat.factorial_lt_of_lt (by omega) hn
  omega

#print axioms Arxiv.«2605.12342».GeneratingPairs.full_of_distinct_degrees
#print axioms Arxiv.«2605.12342».GeneratingPairs.snd_injective_of_proper

end Arxiv.«2605.12342».GeneratingPairs
