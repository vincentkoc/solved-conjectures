import Erdos478VandermondeCharacterSquare
import Erdos478DiscriminantCharacterTable
import Erdos478LowerDegreeActions

/-! Ordered roots of each actual rational gap polynomial and their Galois signs. -/

namespace Erdos478.DiscriminantCharacters
open Polynomial Finset Equiv MulAction FrobeniusCounts BinaryGap FirstCollision SplittingDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]

theorem product_over_roots {F : ℚ[X]} (mon : F.Monic) (sep : F.Separable)
    (split : (F.map (algebraMap ℚ K)).Splits) {n : ℕ} (e : Fin n ≃ F.rootSet K) :
    F.map (algebraMap ℚ K) = splitPoly (fun i ↦ (e i : K)) := by
  classical
  let P := F.map (algebraMap ℚ K)
  have nodup : P.roots.Nodup := nodup_roots sep.map
  have bridge : ∀ a : K, a ∈ P.roots.toFinset ↔ a ∈ F.rootSet K := by
    intro a
    rw [rootSet_def]
    rfl
  calc
    _ = (P.roots.map (X-C ·)).prod := split.eq_prod_roots_of_monic (mon.map _)
    _ = ∏ a ∈ P.roots.toFinset, (X-C a) := by
      rw [prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nodup]
    _ = ∏ a : F.rootSet K, (X-C (a:K)) := prod_subtype _ bridge _
    _ = _ := (Equiv.prod_comp e (fun a ↦ X-C (a:K))).symm

def gapSign (K : Type*) [Field K] [Algebra ℚ K] (k : ℕ) :
    Aut K →* ℤˣ := Equiv.Perm.sign.comp (toPermHom (Aut K) (GapRoots K k))

def gapOrientation {k : ℕ} (e : Fin k ≃ GapRoots K k) := orderedRoot (fun i ↦ (e i : K))

theorem orientation_action {k : ℕ} (e : Fin k ≃ GapRoots K k) (g : Aut K) :
    g (gapOrientation e) = ((gapSign K k g : ℤˣ) : ℤ)*gapOrientation e := by
  let τ := toPermHom (Aut K) (GapRoots K k) g
  let σ := e.symm.permCongr τ
  have h (i : Fin k) : g (e i : K) = (e (σ i) : K) := by
    simp only [σ,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
    rfl
  have hm := map_orderedRoot (fun i ↦ (e i : K)) g.toRingEquiv σ h
  rw [show Equiv.Perm.sign σ = Equiv.Perm.sign τ from Equiv.Perm.sign_permCongr _ _] at hm
  exact hm

theorem orientation_square {k : ℕ} (hk : 0 < k) (e : Fin k ≃ GapRoots K k)
    (split : ((rationalGap k).map (algebraMap ℚ K)).Splits) :
    (gapOrientation e)^2 = (gapDiscriminant k : K) := by
  let φ := Int.castRingHom K
  have hq : (gapPoly k).map (Int.castRingHom ℚ) = rationalGap k := by
    rw [gapPoly,rationalGap,Polynomial.map_sub,descPochhammer_map,Polynomial.map_one]
  have mon : (rationalGap k).Monic := hq ▸ (gap_degree hk).monic.map _
  have sp := product_over_roots mon (GapFamilies.irreducible_gap_rat hk).separable split e
  have same : (gapPoly k).map φ = splitPoly (fun i ↦ (e i : K)) := by
    rw [← sp,rationalGap,gapPoly,Polynomial.map_sub,Polynomial.map_sub,
      descPochhammer_map,descPochhammer_map,Polynomial.map_one,Polynomial.map_one]
  have hm := resultant_square (fun i ↦ (e i : K))
  rw [←same,derivative_map,resultant_map_map] at hm
  have cast (a : ℤ) : φ a = (a:K) := by simpa only [Int.cast_id] using map_intCast φ a
  simpa only [gapOrientation,gapDiscriminant,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,cast] using hm.symm

#print axioms orientation_square
#print axioms orientation_action
end
end Erdos478.DiscriminantCharacters
