import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Local mean and variance of the primitive-root indicator in the original Artin prime set. -/

set_option pp.fullNames true

open Finset
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

noncomputable def residues (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact univ.filter (fun a => orderOf a = p-1)

theorem mem_residues {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ZMod p) ∈ residues p ↔ p ∈ S a := by
  classical
  simp [residues,S,Fact.out (p:=p.Prime)]

theorem card_residues (p : ℕ) [Fact p.Prime] : (residues p).card = (p-1).totient := by
  classical
  have prime : p.Prime := Fact.out
  let U := univ.filter (fun u : (ZMod p)ˣ => orderOf u = p-1)
  have eq : residues p = U.image (fun u : (ZMod p)ˣ => (u:ZMod p)) := by
    ext a
    constructor
    · intro h
      have ord := (mem_filter.mp (show a ∈ univ.filter _ from h)).2
      have nz : a ≠ 0 := by
        intro zero
        rw [zero,orderOf_zero] at ord
        have := prime.two_le
        omega
      exact mem_image.mpr ⟨Units.mk0 a nz,mem_filter.mpr ⟨mem_univ _,
        by rwa [← orderOf_units]⟩,rfl⟩
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,by rw [orderOf_units];exact (mem_filter.mp hu).2⟩
  rw [eq,card_image_of_injective _ Units.val_injective]
  have card : Fintype.card (ZMod p)ˣ = p-1 := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime prime]
  exact IsCyclic.card_orderOf_eq_totient (α:=(ZMod p)ˣ) (card ▸ dvd_refl _)

noncomputable def mean (p : ℕ) : ℝ := ((p-1).totient:ℝ)/p

noncomputable def centered (p : ℕ) [Fact p.Prime] (a : ZMod p) : ℝ := by
  classical
  exact (if a ∈ residues p then 1 else 0) - mean p

theorem local_moments (p : ℕ) [Fact p.Prime] :
    (∑ a : ZMod p, centered p a) = 0 ∧
    (∑ a : ZMod p, (centered p a)^2) = (p:ℝ) * mean p * (1-mean p) := by
  classical
  have pos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have avg : (p:ℝ)*mean p = (residues p).card := by
    rw [mean,card_residues];field_simp
  have freq : (∑ a : ZMod p, if a ∈ residues p then (1:ℝ) else 0) = (residues p).card := by
    rw [← sum_filter];simp
  constructor
  · simp only [centered,sum_sub_distrib,freq,sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    linarith
  have ident (a : ZMod p) : (centered p a)^2 =
      (if a ∈ residues p then (1:ℝ) else 0)*(1-2*mean p)+(mean p)^2 := by
    by_cases h : a ∈ residues p
    · simp [centered,h]
      ring
    · simp [centered,h]
  simp_rw [ident,sum_add_distrib,←sum_mul,freq,sum_const,nsmul_eq_mul,card_univ,ZMod.card,←avg]
  ring

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.mem_residues
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.card_residues
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.local_moments

end ArtinPrimitiveRootsConjecture.TranslatedVariance
