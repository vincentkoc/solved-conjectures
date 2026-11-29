import Green51SixteenCodeIsometries

/-! # Binary relation codes with at most two exceptional nonzero words -/

open Finset Green50Downsets Green50Sharp Green51ExceptionalSets Green51AffineCodeOrbits Green51ColumnWeights
open scoped Classical
namespace Green51SparseWordTypes
local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]

private theorem small_orbit {S B : Finset U} (sz : S.card=B.card) (bound : S.card≤2) (ns : 0∉S) (nb : 0∉B) :
    ∃g : U ≃ₗ[F] U,S.image g=B := by
  rcases (show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega) with z|one|two
  · exact ⟨LinearEquiv.refl F U,by simp [card_eq_zero.mp z,card_eq_zero.mp (sz.symm.trans z)]⟩
  · obtain ⟨u,hu⟩ := card_eq_one.mp one
    obtain ⟨v,hv⟩ := card_eq_one.mp (sz.symm.trans one)
    have un : u≠0 := fun eq => ns (hu ▸ eq ▸ mem_singleton_self u)
    have vn : v≠0 := fun eq => nb (hv ▸ eq ▸ mem_singleton_self v)
    let a : Fin 1 → U := fun _ => u
    let b : Fin 1 → U := fun _ => v
    obtain ⟨g,hg⟩ := independent_orbit (linearIndependent_unique_iff.mpr (show a default≠0 from un))
      (linearIndependent_unique_iff.mpr (show b default≠0 from vn))
    have hit : g u=v := hg 0
    exact ⟨g,by simp [hu,hv,hit]⟩
  · exact two_orbit two (sz.symm.trans two) ns nb

def Signature {n : ℕ} (C : Submodule F (Cube n)) (rank w m : ℕ) : Prop :=
  Module.finrank F C=rank ∧ Green51ShortenedProfiles.multiplicity C w=m ∧
    ∀x:C,x≠0 → (supp x.val).card=8 ∨ (supp x.val).card=w

theorem same_signature {n r w m : ℕ} {C D : Submodule F (Cube n)}
    (wc : w≠0) (bound : m≤2)
    (hc : Signature C r w m) (hd : Signature D r w m) : Equivalent C D := by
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
  have nzs : 0∉S := by simp [S,supp,wc.symm]
  have nzb : 0∉B := by simp [B,supp,wc.symm]
  obtain ⟨g,hg⟩ := small_orbit (sc.trans bc.symm) (sc ▸ bound) nzs nzb
  refine equivalent_of_isometry C D (g.trans e) (fun x => ?_)
  by_cases zero : x=0
  · simp [zero]
  · have nz : e (g x)≠0 := fun eq => zero ((g.trans e).injective (eq.trans (map_zero (g.trans e)).symm))
    have hit : g x∈B ↔ x∈S := by rw [←hg];simp
    have key : (supp (e (g x)).val).card=w ↔ (supp x.val).card=w := by simpa [B,S] using hit
    change (supp x.val).card=(supp (e (g x)).val).card
    rcases ac x zero with h|h
    · by_cases endwt : (supp x.val).card=w
      · exact endwt.trans (key.mpr endwt).symm
      · exact h.trans ((ad _ nz).resolve_right (fun eq => endwt (key.mp eq))).symm
    · exact h.trans (key.mpr h).symm
end Green51SparseWordTypes
#print axioms Green51SparseWordTypes.same_signature
