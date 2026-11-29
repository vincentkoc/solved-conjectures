import HosoyaSplitRadicalTests
import HosoyaCompleteFamilyDensity

/-! Four rational polynomial tests for complete splitting in a mixed radical field. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Polynomial HosoyaRadicalClasses QuinticTests Erdos478.CollisionLaw
noncomputable section

def tests (R : Type*) [CommRing R] (n i : ℕ) : Fin 4 → R[X] :=
  ![cyclotomic n R, X^2-C 5, toric R n false, toric R i true]

theorem tests_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (n i : ℕ) (t : Fin 4) :
    (tests K n i t).map f=tests L n i t := by
  fin_cases t <;> simp [tests,toric_map,map_cyclotomic,Polynomial.map_ofNat,_root_.map_ofNat]

theorem tests_good {n i : ℕ} (hn : 0 < n) (hi : 0 < i) (t : Fin 4) : Good (tests ℤ n i t) := by
  fin_cases t
  · change (cyclotomic n ℤ).Monic ∧ 0<(cyclotomic n ℤ).natDegree ∧ _
    refine ⟨cyclotomic.monic _ _,by rwa [natDegree_cyclotomic,Nat.totient_pos],?_⟩
    simpa [tests,map_cyclotomic] using (cyclotomic.irreducible_rat hn).separable
  · refine ⟨monic_X_pow_sub_C _ (by decide : 2≠0),by change 0<(X^2-C (5:ℤ)).natDegree; rw [natDegree_X_pow_sub_C]; decide,?_⟩
    rw [tests_map]
    exact separable_X_pow_sub_C (n:=2) (5:ℚ) (by norm_num) (by norm_num)
  · have deg := toric_degree ℤ hn false
    exact ⟨deg.monic,by change 0<(toric ℤ n false).natDegree; rw [deg.natDegree_eq]; omega,by rw [tests_map]; exact toric_separable hn false⟩
  · have deg := toric_degree ℤ hi true
    exact ⟨deg.monic,by change 0<(toric ℤ i true).natDegree; rw [deg.natDegree_eq]; omega,by rw [tests_map]; exact toric_separable hi true⟩

abbrev TestField (n i : ℕ) := (rationalProduct (tests ℤ n i)).SplittingField

theorem testField_splits {n i : ℕ} (hn : 0 < n) (hi : 0 < i) (t : Fin 4) :
    (tests (TestField n i) n i t).Splits := by
  let f := fun t => (tests ℤ n i t).map (Int.castRingHom ℚ)
  have nz : (∏ t,f t)≠0 := Finset.prod_ne_zero_iff.mpr fun t _ => ((tests_good hn hi t).1.map _).ne_zero
  rw [←tests_map (algebraMap ℚ (TestField n i)) n i t,←tests_map (Int.castRingHom ℚ) n i t]
  exact (SplittingField.splits (rationalProduct (tests ℤ n i))).of_dvd (Polynomial.map_ne_zero nz)
    (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ t)))

theorem split_data {K : Type*} [Field K] [Algebra ℚ K] {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (sp : ∀ t, (tests K (i*j) i t).Splits) :
    ∃ f : Golden →ₐ[ℚ] K, ∃ z u v : K, IsPrimitiveRoot z (i*j) ∧ u^(i*j)=f A ∧ v^i=f B := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  have hn := Nat.mul_pos hi hj
  let : NeZero ((i*j:ℕ):K) := ⟨by exact_mod_cast hn.ne'⟩
  have cz : (cyclotomic (i*j) K).Splits := sp 0
  obtain ⟨z,hz⟩ := cz.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
    rw [natDegree_cyclotomic]; exact (Nat.totient_pos.mpr hn).ne'))
  have prim : IsPrimitiveRoot z (i*j) := isRoot_cyclotomic_iff.mp hz
  have sq : ((X:K[X])^2-C 5).Splits := sp 1
  obtain ⟨s,hs⟩ := sq.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide : 0<2)]; decide)
  have h : s^2=5 := by simpa [sub_eq_zero] using hs
  let t := (s+1)/2
  let f : Golden →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨t,by dsimp [t]; simp only [one_smul]; linear_combination h/4⟩
  have pf : f phi=t := by change (0:ℚ) • (1:K)+(1:ℚ) • t=t; simp
  have center : f (2*phi-1)=s := by rw [map_sub,map_mul,map_ofNat,map_one,pf]; dsimp [t]; ring
  have ma : f A=torusValue s false := by rw [←torus_coordinates.2.1]; simp [torusValue,center,_root_.map_ofNat]
  have mb : f B=torusValue s true := by rw [←torus_coordinates.2.2]; simp [torusValue,center,_root_.map_ofNat]
  obtain ⟨u,hu⟩ := (toric_split_iff (by norm_num) (by norm_num) h hn prim false).mp (sp 2)
  obtain ⟨v,hv⟩ := (toric_split_iff (by norm_num) (by norm_num) h hi
    (prim.pow hn (show i*j=j*i from Nat.mul_comm _ _)) true).mp (sp 3)
  exact ⟨f,z,u,v,prim,hu.trans ma.symm,hv.trans mb.symm⟩

/-- The four tests split over exactly the characteristic-zero fields
containing the golden phase and the two radicals at their respective orders. -/
theorem tests_split_iff {K : Type*} [Field K] [Algebra ℚ K] {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (∀ t, (tests K (i*j) i t).Splits) ↔
      ∃ f : Golden →ₐ[ℚ] K, ∃ z u v : K, IsPrimitiveRoot z (i*j) ∧ u^(i*j)=f A ∧ v^i=f B := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  have hn := Nat.mul_pos hi hj
  refine ⟨split_data hi hj,?_⟩
  rintro ⟨f,z,u,v,prim,ua,vb⟩ t
  let s := f (2*phi-1)
  have sq : s^2=5 := by simp only [s,←map_pow,torus_coordinates.1,_root_.map_ofNat]
  have mapA : f A=torusValue s false := by rw [←torus_coordinates.2.1]; simp [torusValue,s,_root_.map_ofNat]
  have mapB : f B=torusValue s true := by rw [←torus_coordinates.2.2]; simp [torusValue,s,_root_.map_ofNat]
  fin_cases t
  · change (cyclotomic (i*j) K).Splits
    have h : (X^(i*j)-1 : K[X]).Splits := by
      simpa only [map_one] using X_pow_sub_C_splits_of_isPrimitiveRoot prim (one_pow (i*j) : (1:K)^(i*j)=1)
    exact h.of_dvd (by simpa only [map_one] using (monic_X_pow_sub_C (1:K) hn.ne').ne_zero)
      (cyclotomic.dvd_X_pow_sub_one _ _)
  · change (X^2-C (5:K)).Splits
    have eq : (X^2-C (5:K))=(X-C s)*(X-C (-s)) := by rw [←sq,map_pow,map_neg]; ring
    rw [eq]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  · exact (toric_split_iff (by norm_num) (by norm_num) sq hn prim false).mpr ⟨u,ua.trans mapA⟩
  · exact (toric_split_iff (by norm_num) (by norm_num) sq hi
      (prim.pow hn (show i*j=j*i from Nat.mul_comm _ _)) true).mpr ⟨v,vb.trans mapB⟩

#print axioms tests_split_iff
#print axioms tests_good
#print axioms testField_splits
#print axioms split_data
end
end Arxiv.«2211.10788».HosoyaSplitDensity
