import CunninghamJonesAffinePlaces
import CunninghamJonesRadicalSubstitution
import CunninghamJonesCompositumDegree

/-! A rational-function splitting field embedded at zero retains its degree after every power substitution. -/
namespace CunninghamChain.JonesJointFields
open Polynomial IntermediateField JonesMonodromy
noncomputable section
variable {K : Type*} [Field K]

theorem rational_power_splitting {d : ℕ} (hd : 0<d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    letI : Algebra (RatFunc K) (RatFunc K) := (powerHom K d hd).toRingHom.toAlgebra
    IsSplittingField (RatFunc K) (RatFunc K) (X^d-C RatFunc.X) := by
  let F := RatFunc K
  let h := powerHom K d hd
  let : Algebra F (RatFunc K) := h.toRingHom.toAlgebra
  let f : F[X] := X^d-C RatFunc.X
  have val : algebraMap F (RatFunc K) RatFunc.X=RatFunc.X^d := powerHom_X hd
  change IsSplittingField F (RatFunc K) f
  apply isSplittingField_iff_intermediateField.mpr
  constructor
  · simp only [f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,val]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap K (RatFunc K)).injective) rfl
  · let U := IntermediateField.adjoin F (f.rootSet (RatFunc K))
    have root : RatFunc.X∈f.rootSet (RatFunc K) := by
      rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero hd _)]
      simp [aeval_def,val]
    have x : RatFunc.X∈U := subset_adjoin F _ root
    have const (v : K) : RatFunc.C v∈U := by
      change algebraMap K (RatFunc K) v∈U
      rw [←h.commutes v]
      exact U.algebraMap_mem _
    have poly (v : K[X]) : parameter v∈U := by
      induction v using Polynomial.induction_on' with
      | add v w hv hw => simpa only [parameter,map_add] using U.add_mem hv hw
      | monomial n v =>
        rw [←C_mul_X_pow_eq_monomial]
        simpa [parameter,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using U.mul_mem (const v) (U.pow_mem x n)
    apply top_unique
    intro v _
    rw [←RatFunc.num_div_denom v]
    exact U.div_mem (poly _) (poly _)

theorem power_rank_of_split_at_zero [IsAlgClosed K] [CharZero K] {f : (RatFunc K)[X]} (nz : f≠0)
    (split : (f.map (affinePlace 0 1 (by norm_num))).Splits) {d : ℕ} (hd : 0<d) :
    Module.finrank (RatFunc K) (f.map (powerHom K d hd).toRingHom).SplittingField=
      Module.finrank (RatFunc K) f.SplittingField := by
  let e := affinePlace (0:K) 1 (by norm_num)
  let : Algebra (RatFunc K) (seriesField K) := e.toAlgebra
  let j := SplittingField.lift f (show (f.map (algebraMap (RatFunc K) (seriesField K))).Splits from split)
  have x : j (algebraMap (RatFunc K) f.SplittingField RatFunc.X)=
      algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C (1:K)*PowerSeries.X) := by
    rw [j.commutes]
    change affinePlace (0:K) 1 _ RatFunc.X=_
    simp [affinePlace_X]
  have irr : Irreducible ((X : f.SplittingField[X])^d-C (algebraMap (RatFunc K) f.SplittingField RatFunc.X)) := by
    apply (monic_X_pow_sub_C _ hd.ne').irreducible_of_irreducible_map j.toRingHom
    simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe,x] using (uniformizer_radical_irreducible (K:=K) (c:=1) (d:=d) one_ne_zero hd)
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K d
  let : Algebra (RatFunc K) (RatFunc K) := (powerHom K d hd).toRingHom.toAlgebra
  let : IsSplittingField (RatFunc K) (RatFunc K) (X^d-C RatFunc.X) := rational_power_splitting hd hζ
  exact radical_base_change_degree f nz RatFunc.X hd (hζ.map_of_injective (algebraMap K (RatFunc K)).injective)
    irr (RatFunc K)

#print axioms rational_power_splitting
#print axioms power_rank_of_split_at_zero
end
end CunninghamChain.JonesJointFields
