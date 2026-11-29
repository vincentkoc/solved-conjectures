import HosoyaQuadraticPairObstruction
import Erdos478GaloisObservables

/-! Rational irreducible factors give transitive actions on the integral
polynomial's roots in any common normal splitting field. -/
namespace Arxiv.«2211.10788».RootObstruction
open Polynomial Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw
open scoped Classical
noncomputable section

theorem map_through_rat (K : Type*) [Field K] [Algebra ℚ K] (f : ℤ[X]) :
    (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) = f.map (Int.castRingHom K) := by
  rw [Polynomial.map_map,RingHom.ext_int ((algebraMap ℚ K).comp _) (Int.castRingHom K)]

theorem root_action_size (K : Type*) [Field K] [Algebra ℚ K] {f : ℤ[X]} (hm : f.Monic)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (hs : (f.map (Int.castRingHom K)).Splits) :
    Fintype.card (rootType K f)=f.natDegree := by
  change Fintype.card ((f.map (Int.castRingHom ℚ)).rootSet K) = _
  rw [card_rootSet_eq_natDegree hi.separable (by rwa [map_through_rat] : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)]
  exact hm.natDegree_map _

theorem root_action_transitive (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [Normal ℚ K]
    {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∀ x y : rootType K f, ∃ g : Aut K, g • x=y := by
  let F := f.map (Int.castRingHom ℚ)
  intro x y
  have ey : aeval (y:K) F = 0 := (mem_rootSet'.mp y.prop).2
  have ex : aeval (x:K) F = 0 := (mem_rootSet'.mp x.prop).2
  have eq : F = minpoly ℚ (y:K) := minpoly.eq_of_irreducible_of_monic hi ey (hm.map _)
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (y:K)) (eq ▸ ex)
  exact ⟨g,Subtype.ext hg⟩

theorem single_normal_split (f : ℤ[X]) :
    (f.map (Int.castRingHom (SplittingDensity.SplitField f))).Splits := by
  let K := SplittingDensity.SplitField f
  exact (congrArg (fun P : K[X] => P.Splits) (map_through_rat K f)).mp (SplittingField.splits _)

theorem common_normal_split {f g : ℤ[X]} (hm : f.Monic) (gm : g.Monic) :
    (f.map (Int.castRingHom (SplittingDensity.SplitField (f*g)))).Splits ∧
    (g.map (Int.castRingHom (SplittingDensity.SplitField (f*g)))).Splits := by
  let K := SplittingDensity.SplitField (f*g)
  have eq : (f*g).map (Int.castRingHom K) = f.map (Int.castRingHom K)*g.map (Int.castRingHom K) := Polynomial.map_mul ..
  have sp := (congrArg (fun P : K[X] => P.Splits) eq).mp (single_normal_split (f*g))
  exact (splits_mul (hm.map _).ne_zero (gm.map _).ne_zero).mp sp

#print axioms root_action_transitive
#print axioms common_normal_split
end
end Arxiv.«2211.10788».RootObstruction
