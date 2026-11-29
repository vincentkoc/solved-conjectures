import Green51ExceptionalWordOrbits
import Green51WeightTenHalfspaces
import Green51BinaryWeightIsometries
import Green51ShortenedProfiles

/-! # Equal sixteen-site relation profiles yield equivalent binary codes -/

namespace Green51ColumnWeights
open Finset Green50Downsets Green50Sharp Green51ExceptionalSets
open scoped Classical
local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] [FiniteDimensional F U]

theorem align_words (T R : U →ₗ[F] Cube 16) (S B : Finset U) (w : ℕ)
    (c : Fintype.card U=16) (sz : S.card=B.card)
    (ns : 0∉S) (nb : 0∉B)
    (wt : ∀x:U,x≠0 → (supp (T x)).card=if x∈S then w else 8)
    (wr : ∀x:U,x≠0 → (supp (R x)).card=if x∈B then w else 8)
    (shape : S.card=0 ∨ S.card=2 ∨ (S.card=4 ∧ w=10)) :
    ∃g : U ≃ₗ[F] U,∀x,(supp (T x)).card=(supp (R (g x))).card := by
  classical
  have aligned : ∃g : U ≃ₗ[F] U,S.image g=B := by
    rcases shape with h|h|⟨h,rfl⟩
    · exact ⟨LinearEquiv.refl F U,by simp [card_eq_zero.mp h,card_eq_zero.mp (sz.symm.trans h)]⟩
    · exact two_orbit h (sz.symm.trans h) ns nb
    · exact four_orbit h (sz.symm.trans h) ns nb
        (sum_zero_of_even_halfspaces S (even_halfspace T S c h ns wt))
        (sum_zero_of_even_halfspaces B (even_halfspace R B c (sz.symm.trans h) nb wr))
  obtain ⟨g,hg⟩ := aligned
  refine ⟨g,fun x => ?_⟩
  by_cases z : x=0
  · simp [z]
  · have nz : g x≠0 := fun bad => z (g.injective (bad.trans (map_zero g).symm))
    have equiv : g x∈B ↔ x∈S := by rw [←hg];simp
    rw [wt x z,wr (g x) nz]
    simp only [equiv]
end Green51ColumnWeights
#print axioms Green51ColumnWeights.align_words

namespace Green51ColumnWeights
open Finset Green50Downsets Green50Sharp Green51AffineCodeOrbits Green51ShortenedProfiles
open scoped Classical
local notation "F" => ZMod 2

def Signature {n : ℕ} (C : Submodule F (Cube n)) (w m : ℕ) : Prop :=
  Module.finrank F C=4 ∧ Green51ShortenedProfiles.multiplicity C w=m ∧
    ∀x:C,x≠0 → (supp x.val).card=8 ∨ (supp x.val).card=w

theorem same_signature {C D : Submodule F (Cube 16)} {w m : ℕ}
    (wc : w≠0) (shape : m=0 ∨ m=2 ∨ (m=4 ∧ w=10))
    (hc : Signature C w m) (hd : Signature D w m) : Equivalent C D := by
  classical
  obtain ⟨rc,mc,ac⟩ := hc
  obtain ⟨rd,md,ad⟩ := hd
  let e := LinearEquiv.ofFinrankEq C D (rc.trans rd.symm)
  let S := univ.filter (fun x:C => (supp x.val).card=w)
  let B := univ.filter (fun x:C => (supp (e x).val).card=w)
  have sc : S.card=m := mc
  have bc : B.card=m := by
    rw [←md]
    apply card_bij (fun x _ => e x)
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · intro _ _ _ _ eq;exact e.injective eq
    · intro y hy;refine ⟨e.symm y,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply y⟩
      simpa using (mem_filter.mp hy).2
  have cu : Fintype.card C=16 := by rw [Module.card_eq_pow_finrank (K:=F),rc,ZMod.card];rfl
  have nzs : 0∉S := by simp [S,supp,wc.symm]
  have nzb : 0∉B := by simp [B,supp,wc.symm]
  obtain ⟨g,hg⟩ := align_words C.subtype (D.subtype.comp e.toLinearMap) S B w cu
    (sc.trans bc.symm) nzs nzb (by
      intro x hx; change (supp x.val).card=_
      by_cases hit : (supp x.val).card=w
      · simp [S,hit]
      · simp [S,(ac x hx).resolve_right hit]) (by
      intro x hx; change (supp (e x).val).card=_
      have z : e x≠0 := fun eq => hx (e.injective (eq.trans (map_zero e).symm))
      by_cases hit : (supp (e x).val).card=w
      · simp [B,hit]
      · simp [B,(ad (e x) z).resolve_right hit]) (sc.symm ▸ shape)
  exact equivalent_of_isometry C D (g.trans e) hg
end Green51ColumnWeights
#print axioms Green51ColumnWeights.same_signature

namespace Green51SixteenPhysical
open Green51ColumnWeights Green51ShortenedProfiles Green50Downsets Green50Sharp Finset
open scoped Classical
local notation "F" => ZMod 2
local notation "mu" => Green51ShortenedProfiles.multiplicity

theorem three_signatures {n : ℕ} (C : Submodule F (Cube n)) (rank : Module.finrank F C=4)
    (ok : ∀x:C,x≠0 → (supp x.val).card∈({8,10,12,14}:Finset ℕ))
    (profile : (mu C 10,mu C 12,mu C 14)∈({(0,0,0),(0,2,0),(4,0,0)}:Finset (ℕ×ℕ×ℕ))) :
    (mu C 10=0 ∧ mu C 12=0 ∧ Signature C 10 0) ∨
    (mu C 10=0 ∧ mu C 12=2 ∧ Signature C 12 2) ∨
    (mu C 10=4 ∧ mu C 12=0 ∧ Signature C 10 4) := by
  classical
  have exclude (j : ℕ) (hj : mu C j=0) (x : C) : (supp x.val).card≠j := by
    intro bad
    have : 0 < mu C j := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
    omega
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at profile
  rcases profile with ⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩
  · refine Or.inl ⟨a,b,rank,a,?_⟩
    intro x hx
    have h := ok x hx
    have h₁ := exclude 12 b x
    have h₂ := exclude 14 d x
    simp only [mem_insert,mem_singleton] at h
    omega
  · refine Or.inr (Or.inl ⟨a,b,rank,b,?_⟩)
    intro x hx
    have h := ok x hx
    have h₁ := exclude 10 a x
    have h₂ := exclude 14 d x
    simp only [mem_insert,mem_singleton] at h
    omega
  · refine Or.inr (Or.inr ⟨a,b,rank,a,?_⟩)
    intro x hx
    have h := ok x hx
    have h₁ := exclude 12 b x
    have h₂ := exclude 14 d x
    simp only [mem_insert,mem_singleton] at h
    omega
end Green51SixteenPhysical
#print axioms Green51SixteenPhysical.three_signatures
