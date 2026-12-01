/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Counting argument from the proof of Green4.large_green_4.R1.H1 in Open Math Agents
PR #36054. The domain hypothesis of card_goodPerms_eq is relaxed to include n = 2*k.
-/
import Mathlib

/-! # The symmetric-group count and parity pairing from Open Math Agents PR #36054. -/

namespace Green4CraneCountingInput

open Finset Filter
open scoped Classical

def goodPerms {n : ℕ} (x : Fin n) (I : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun p : Equiv.Perm (Fin n) => p x ∈ I ∧ Disjoint (I.image p) I)

lemma mem_goodPerms_iff {n : ℕ} (x : Fin n) (I : Finset (Fin n))
    (p : Equiv.Perm (Fin n)) :
    p ∈ goodPerms x I ↔
      p x ∈ (I : Set (Fin n)) ∧ Disjoint ((I : Set (Fin n)).image p) (I : Set (Fin n)) := by
  simp only [goodPerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe,
    ← Finset.coe_image, Finset.disjoint_coe]

lemma card_even_goodPerms_mul_two {n : ℕ} (x : Fin n) (I : Finset (Fin n))
    (a b : Fin n) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (haI : a ∉ I) (hbI : b ∉ I) :
    2 * ((goodPerms x I).filter (fun p => p ∈ alternatingGroup (Fin n))).card =
      (goodPerms x I).card := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
  have hτ_mul : ∀ p : Equiv.Perm (Fin n), p ∈ goodPerms x I → p * τ ∈ goodPerms x I := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpx, hdisj⟩
    rw [goodPerms, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ,
        Equiv.swap_apply_of_ne_of_ne hax.symm hbx.symm]
      exact hpx
    · have himg : I.image (p * τ) = I.image p := by
        ext y
        simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hza : z ≠ a := fun h => haI (h ▸ hz)
          have hzb : z ≠ b := fun h => hbI (h ▸ hz)
          exact ⟨z, hz, by simp [τ, Equiv.swap_apply_of_ne_of_ne hza hzb]⟩
        · rintro ⟨z, hz, rfl⟩
          have hza : z ≠ a := fun h => haI (h ▸ hz)
          have hzb : z ≠ b := fun h => hbI (h ▸ hz)
          exact ⟨z, hz, by simp [τ, Equiv.swap_apply_of_ne_of_ne hza hzb]⟩
      rw [himg]
      exact hdisj
  have hbij : ((goodPerms x I).filter (fun p => p ∈ alternatingGroup (Fin n))).card =
      ((goodPerms x I).filter (fun p => p ∉ alternatingGroup (Fin n))).card := by
    refine Finset.card_bij (fun p _ => p * τ) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hgood, heven⟩
      rw [Finset.mem_filter]
      refine ⟨hτ_mul p hgood, ?_⟩
      rw [Equiv.Perm.mem_alternatingGroup] at heven ⊢
      rw [map_mul, heven, hτ_sign, one_mul]
      decide
    · intro p₁ _ p₂ _ heq
      exact mul_right_cancel heq
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hgood, hodd⟩
      refine ⟨σ * τ, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hτ_mul σ hgood, ?_⟩
        rw [Equiv.Perm.mem_alternatingGroup] at hodd ⊢
        rw [map_mul, hτ_sign]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg1
        · exact absurd h1 hodd
        · rw [hneg1]; decide
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hpart := Finset.card_filter_add_card_filter_not (s := goodPerms x I)
    (fun p => p ∈ alternatingGroup (Fin n))
  omega

lemma card_goodPerms_eq {n k : ℕ} (_hk : 2 * k ≤ n)
    (x : Fin n) (I : Finset (Fin n)) (hxI : x ∉ I) (hIc : I.card = k) :
    (goodPerms x I).card =
      k * ((n - k).descFactorial k) * (n - 1 - k).factorial := by
  classical
  let S : Finset (Fin n) := insert x I
  have hSc : S.card = k + 1 := by rw [Finset.card_insert_of_notMem hxI, hIc]
  let E : Finset (S ↪ Fin n) := Finset.univ.filter (fun f : S ↪ Fin n =>
    f ⟨x, Finset.mem_insert_self x I⟩ ∈ I ∧
    ∀ z : S, z.1 ∈ I → f z ∉ I)
  have hcard_E : E.card = k * (n - k).descFactorial k := by
    let target := I ×ˢ (Finset.univ : Finset (I ↪ (Iᶜ : Finset (Fin n))))
    have hbij : E.card = target.card := by
      refine Finset.card_bij
        (fun f hf =>
          (f ⟨x, Finset.mem_insert_self x I⟩,
           ⟨fun z => ⟨f ⟨z.1, Finset.mem_insert_of_mem z.2⟩,
              Finset.mem_compl.mpr ((Finset.mem_filter.mp hf).2.2 ⟨z.1, Finset.mem_insert_of_mem z.2⟩ z.2)⟩,
            fun z₁ z₂ h => by
              have h1 : f ⟨z₁.1, Finset.mem_insert_of_mem z₁.2⟩ = f ⟨z₂.1, Finset.mem_insert_of_mem z₂.2⟩ :=
                congrArg Subtype.val h
              have h2 := f.injective h1
              exact Subtype.ext (congrArg (Subtype.val : S → Fin n) h2)⟩))
        ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_product]
        exact ⟨(Finset.mem_filter.mp hf).2.1, Finset.mem_univ _⟩
      · intro f₁ _ f₂ _ heq
        rcases Prod.mk.inj heq with ⟨hx_eq, hI_eq⟩
        apply DFunLike.ext
        rintro ⟨z, hz⟩
        rcases Finset.mem_insert.mp hz with rfl | hzI
        · exact hx_eq
        · have hstep := congrArg (fun g : I ↪ (Iᶜ : Finset (Fin n)) => (g ⟨z, hzI⟩).1) hI_eq
          exact hstep
      · rintro ⟨y, g⟩ hpair
        rcases Finset.mem_product.mp hpair with ⟨hyI, _⟩
        let ffn : S → Fin n := fun z =>
          if hz : z.1 = x then y else (g ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩).1
        have hfinj : Function.Injective ffn := by
          intro z₁ z₂ heq
          dsimp only [ffn] at heq
          by_cases h1 : z₁.1 = x <;> by_cases h2 : z₂.1 = x
          · exact Subtype.ext (h1.trans h2.symm)
          · simp only [dif_pos h1, dif_neg h2] at heq
            have hnot : (g ⟨z₂.1, (Finset.mem_insert.mp z₂.2).resolve_left h2⟩).1 ∉ I :=
              Finset.mem_compl.mp (g _).2
            exact absurd (heq ▸ hyI) hnot
          · simp only [dif_neg h1, dif_pos h2] at heq
            have hnot : (g ⟨z₁.1, (Finset.mem_insert.mp z₁.2).resolve_left h1⟩).1 ∉ I :=
              Finset.mem_compl.mp (g _).2
            exact absurd (heq.symm ▸ hyI) hnot
          · simp only [dif_neg h1, dif_neg h2] at heq
            have hg := g.injective (Subtype.ext heq)
            exact Subtype.ext (congrArg (Subtype.val : I → Fin n) hg)
        refine ⟨⟨ffn, hfinj⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · change ffn ⟨x, Finset.mem_insert_self x I⟩ ∈ I
            simp [ffn, hyI]
          · intro z hzI
            change ffn z ∉ I
            have hzx : z.1 ≠ x := fun h => hxI (h ▸ hzI)
            simp only [ffn, dif_neg hzx]
            exact Finset.mem_compl.mp (g _).2
        · apply Prod.ext
          · change ffn ⟨x, Finset.mem_insert_self x I⟩ = y
            simp [ffn]
          · apply DFunLike.ext
            rintro ⟨z, hzI⟩
            apply Subtype.ext
            change ffn ⟨z, Finset.mem_insert_of_mem hzI⟩ = (g ⟨z, hzI⟩).1
            have hzx : z ≠ x := fun h => hxI (h ▸ hzI)
            simp [ffn, dif_neg hzx]
    rw [hbij, Finset.card_product, hIc, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hIc]
  let restrict : Equiv.Perm (Fin n) → (S ↪ Fin n) := fun p =>
    ⟨fun z => p z.1, fun z₁ z₂ h => Subtype.ext (p.injective h)⟩
  have hmaps : ∀ p ∈ goodPerms x I, restrict p ∈ E := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpx, hdisj⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hpx, ?_⟩
    intro z hzI
    exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem p hzI)
  have hfiber : ∀ f ∈ E, ((goodPerms x I).filter (fun p => restrict p = f)).card =
      (n - 1 - k).factorial := by
    intro f hf
    let imgF : Finset (Fin n) := Finset.univ.image f
    have himgFc : imgF.card = k + 1 := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_coe, hSc]
    have hcomp_eq : (Sᶜ : Finset (Fin n)).card = (imgFᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, hSc, himgFc]
    have hcomp_val : (Sᶜ : Finset (Fin n)).card = n - 1 - k := by
      rw [Finset.card_compl, Fintype.card_fin, hSc]; omega
    let eqv : (Sᶜ : Finset (Fin n)) ≃ (imgFᶜ : Finset (Fin n)) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcomp_eq])
    have hbij : ((goodPerms x I).filter (fun p => restrict p = f)).card =
        (Finset.univ : Finset (Equiv.Perm (Sᶜ : Finset (Fin n)))).card := by
      refine Finset.card_bij
        (fun p hp =>
          ⟨fun u => eqv.symm ⟨p u.1, by
              rw [Finset.mem_compl]
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨z, _, hfz⟩
              have hrest : restrict p = f := (Finset.mem_filter.mp hp).2
              have hpz : p z.1 = f z := congrArg (fun g => g z) hrest
              have heq : z.1 = u.1 := p.injective (hpz.trans hfz)
              exact (Finset.mem_compl.mp u.2) (heq ▸ z.2)⟩,
           fun u => ⟨p.symm (eqv u).1, by
              rw [Finset.mem_compl]
              intro hmem
              have hrest : restrict p = f := (Finset.mem_filter.mp hp).2
              have hpz : p (p.symm (eqv u).1) = f ⟨p.symm (eqv u).1, hmem⟩ :=
                congrArg (fun g => g ⟨p.symm (eqv u).1, hmem⟩) hrest
              rw [Equiv.apply_symm_apply] at hpz
              exact (Finset.mem_compl.mp (eqv u).2)
                (hpz ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))⟩,
           fun u => by
             apply Subtype.ext
             dsimp only
             rw [Equiv.apply_symm_apply]
             exact p.symm_apply_apply u.1,
           fun u => by
             apply eqv.injective
             rw [Equiv.apply_symm_apply]
             apply Subtype.ext
             exact p.apply_symm_apply (eqv u).1⟩)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : restrict p₁ = f := (Finset.mem_filter.mp hp₁).2
        have h2 : restrict p₂ = f := (Finset.mem_filter.mp hp₂).2
        apply DFunLike.ext
        intro z
        by_cases hz : z ∈ S
        · have hz1 : p₁ z = f ⟨z, hz⟩ := congrArg (fun g => g ⟨z, hz⟩) h1
          have hz2 : p₂ z = f ⟨z, hz⟩ := congrArg (fun g => g ⟨z, hz⟩) h2
          exact hz1.trans hz2.symm
        · have hzu : z ∈ Sᶜ := Finset.mem_compl.mpr hz
          have hstep := congrArg (fun σ => (eqv (σ ⟨z, hzu⟩)).1) heq
          simpa using hstep
      · intro σ _
        let fwd : Fin n → Fin n := fun z =>
          if hz : z ∈ S then f ⟨z, hz⟩ else (eqv (σ ⟨z, Finset.mem_compl.mpr hz⟩)).1
        have hfwd_inj : Function.Injective fwd := by
          intro z₁ z₂ heq
          dsimp only [fwd] at heq
          by_cases h1 : z₁ ∈ S <;> by_cases h2 : z₂ ∈ S
          · simp only [dif_pos h1, dif_pos h2] at heq
            exact congrArg (Subtype.val : S → Fin n) (f.injective heq)
          · simp only [dif_pos h1, dif_neg h2] at heq
            exact absurd (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨z₁, h1⟩ : S)))
              (Finset.mem_compl.mp (eqv _).2)
          · simp only [dif_neg h1, dif_pos h2] at heq
            exact absurd (heq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨z₂, h2⟩ : S)))
              (Finset.mem_compl.mp (eqv _).2)
          · simp only [dif_neg h1, dif_neg h2] at heq
            have hstep := σ.injective (eqv.injective (Subtype.ext heq))
            exact congrArg (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) hstep
        let p : Equiv.Perm (Fin n) := Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
        have hp_rest : restrict p = f := by
          apply DFunLike.ext
          intro z
          change fwd z.1 = f z
          simp [fwd, z.2]
        refine ⟨p, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨?_, hp_rest⟩
          rw [goodPerms, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · have hfx := (Finset.mem_filter.mp hf).2.1
            have hpx : p x = f ⟨x, Finset.mem_insert_self x I⟩ :=
              congrArg (fun g => g ⟨x, Finset.mem_insert_self x I⟩) hp_rest
            rwa [hpx]
          · rw [Finset.disjoint_left]
            intro y hyimg hyI
            rcases Finset.mem_image.mp hyimg with ⟨z, hzI, rfl⟩
            have hpz : p z = f ⟨z, Finset.mem_insert_of_mem hzI⟩ :=
              congrArg (fun g => g ⟨z, Finset.mem_insert_of_mem hzI⟩) hp_rest
            rw [hpz] at hyI
            exact (Finset.mem_filter.mp hf).2.2 ⟨z, Finset.mem_insert_of_mem hzI⟩ hzI hyI
        · apply DFunLike.ext
          intro u
          apply eqv.injective
          apply Subtype.ext
          change (eqv (eqv.symm ⟨p u.1, _⟩)).1 = (eqv (σ u)).1
          rw [Equiv.apply_symm_apply]
          change fwd u.1 = (eqv (σ u)).1
          have hnot : u.1 ∉ S := Finset.mem_compl.mp u.2
          simp [fwd, dif_neg hnot]
    rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hcomp_val]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hcard_E]

end Green4CraneCountingInput

#print axioms Green4CraneCountingInput.goodPerms
#print axioms Green4CraneCountingInput.mem_goodPerms_iff
#print axioms Green4CraneCountingInput.card_even_goodPerms_mul_two
#print axioms Green4CraneCountingInput.card_goodPerms_eq
