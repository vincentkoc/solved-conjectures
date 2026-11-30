import CunninghamJonesBinaryRootLifting

/-! Each binary irreducible dividing the reduction of a monic dyadic polynomial lifts to a root class. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial Classical
noncomputable section

def closureMap : ℤ_[2] →+* Dyadic := (algebraMap ℚ_[2] Dyadic).comp embedTwo

theorem norm_closureMap (v : ℤ_[2]) : ‖closureMap v‖=‖v‖ :=
  PadicAlgCl.norm_extends 2 (v:ℚ_[2])

private theorem integral_residue (A : ℤ[X]) :
    (A.map (Int.castRingHom ℤ_[2])).map PadicInt.toZMod=A.map (reduction 1) := by
  rw [map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem root_above_integral_factor {F : DyadicPolynomial} (fm : F.Monic)
    {g : Binary} (irr : Irreducible g) (div : g∣F.map PadicInt.toZMod) :
    ∃ z∈(F.map closureMap).roots, ‖atRoot z (residueLift g)‖<1 := by
  let W := residueLift g
  let A := W.map (Int.castRingHom ℤ_[2])
  have red : A.map PadicInt.toZMod=g := (integral_residue W).trans (residueLift_spec g)
  let V := F.resultant A F.natDegree A.natDegree
  have zero : PadicInt.toZMod V=0 := by
    dsimp [V]
    rw [←resultant_map_map]
    exact padded_common_factor (fm.map _).ne_zero irr div (red ▸ dvd_refl _)
      natDegree_map_le natDegree_map_le
  have even := (RingHom.mem_ker (f:=PadicInt.toZMod)).mpr zero
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at even
  have low : ‖closureMap V‖<1 := by
    rw [norm_closureMap]
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr even
  let T := F.map closureMap
  let G := A.map closureMap
  have eq : closureMap V=(T.roots.map G.eval).prod := by
    dsimp only [V,T,G]
    rw [←resultant_map_map,←fm.natDegree_map closureMap,resultant_eq_prod_eval _ _ _
      natDegree_map_le (IsAlgClosed.splits _),(fm.map _).leadingCoeff,one_pow,one_mul]
  have form : G=W.map (Int.castRingHom Dyadic) := by
    dsimp only [G,A];rw [map_map];congr 1
  by_contra! all
  have high : ∀ z∈T.roots, 1≤‖G.eval z‖ := by
    intro z hz
    rw [form,eval_map]
    exact all z hz
  have mult (S : Multiset Dyadic) (high : ∀ z∈S,1≤‖G.eval z‖) : 1≤‖(S.map G.eval).prod‖ := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons z S ih =>
      have a := high z (Multiset.mem_cons_self ..)
      have b := ih (fun y hy => high y (Multiset.mem_cons_of_mem hy))
      simpa using (one_le_mul_of_one_le_of_one_le a b)
  exact (not_lt_of_ge (eq ▸ mult T.roots high)) low

theorem primary_residue_unique {F : DyadicPolynomial} (fm : F.Monic)
    (irrF : Irreducible (F.map embedTwo)) (bounded : ∀ z∈(F.map closureMap).roots,‖z‖≤1)
    {g h : Binary} (gi : Irreducible g) (hi : Irreducible h) (gm : g.Monic) (hm : h.Monic)
    (gd : g∣F.map PadicInt.toZMod) (hd : h∣F.map PadicInt.toZMod) : g=h := by
  by_contra ne
  have cop : IsCoprime g h := gi.coprime_iff_not_dvd.mpr (fun div =>
    ne (eq_of_monic_of_associated gm hm (gi.associated_of_dvd hi div)))
  obtain ⟨x,hx,smallx⟩ := root_above_integral_factor fm gi gd
  obtain ⟨y,hy,smally⟩ := root_above_integral_factor fm hi hd
  have same (z : Dyadic) (hz : z∈(F.map closureMap).roots) : F.map embedTwo=localPoly z := by
    have root := isRoot_of_mem_roots hz
    apply minpoly.eq_of_irreducible_of_monic irrF _ (fm.map _)
    simpa only [Polynomial.IsRoot,closureMap,←map_map,eval_map_algebraMap] using root
  have cannot := distinct_residue_minpolys (A:=residueLift g) (B:=residueLift h)
    (by simpa only [residueLift_spec] using cop) (bounded x hx) smallx smally
  exact cannot ((same x hx).symm.trans (same y hy))

#print axioms root_above_integral_factor
#print axioms primary_residue_unique
end
end CunninghamChain.JonesFactorCounting
