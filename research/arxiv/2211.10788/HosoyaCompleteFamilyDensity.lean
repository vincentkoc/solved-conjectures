import Erdos478GaloisObservables

/-! Complete splitting of a finite family, allowing common roots between its members. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Polynomial Finset Filter Topology Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open Erdos478.CollisionLaw
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

def rationalProduct (f : I → ℤ[X]) : ℚ[X] := ∏ i, (f i).map (Int.castRingHom ℚ)

private theorem rat_map {K : Type*} [Field K] [Algebra ℚ K] (f : ℤ[X]) :
    (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)=f.map (Int.castRingHom K) := by
  rw [Polynomial.map_map,RingHom.ext_int ((algebraMap ℚ K).comp (Int.castRingHom ℚ)) (Int.castRingHom K)]

private theorem full_fixed {K : Type*} [Field K] [Algebra ℚ K] {f : ℤ[X]}
    (good : Good f) (sp : (f.map (Int.castRingHom K)).Splits) (g : Aut K) :
    fixed K f g=f.natDegree ↔ ∀ x : rootType K f, g (x:K)=x := by
  classical
  let Y := rootType K f
  let F := MulAction.fixedBy Y g
  have card : Nat.card Y=f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card ((f.map (Int.castRingHom ℚ)).rootSet K)=_
    rw [card_rootSet_eq_natDegree good.2.2 (by simpa only [rat_map] using sp),
      good.1.natDegree_map]
  change Nat.card F=f.natDegree ↔ _
  rw [←card]
  change F.ncard=Nat.card Y ↔ _
  rw [←Set.eq_univ_iff_ncard]
  constructor
  · intro all x
    have hx : x ∈ F := all ▸ Set.mem_univ x
    exact congrArg Subtype.val (MulAction.mem_fixedBy.mp hx)
  · intro all
    exact Set.eq_univ_of_forall fun x => MulAction.mem_fixedBy.mpr (Subtype.ext (all x))

theorem full_family_mean (A : PrimeAverage) (f : I → ℤ[X]) (good : ∀ i, Good (f i)) :
    Tendsto (fun X => A.avg X (fun p => if ∀ i, primeRoots (f i) p=(f i).natDegree then (1:ℝ) else 0))
      atTop (𝓝 (Module.finrank ℚ (rationalProduct f).SplittingField:ℝ)⁻¹) := by
  classical
  let P := rationalProduct f
  let K := P.SplittingField
  let : IsSplittingField ℚ K P := IsSplittingField.splittingField P
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let t := fun i => (f i).map (Int.castRingHom ℚ)
  have nz (i : I) : t i≠0 := ((good i).1.map _).ne_zero
  have pn : P≠0 := prod_ne_zero_iff.mpr fun i _ => nz i
  have sp (i : I) : ((f i).map (Int.castRingHom K)).Splits := by
    rw [←rat_map (K:=K) (f i)]
    exact (SplittingField.splits P).of_dvd (Polynomial.map_ne_zero pn)
      (Polynomial.map_dvd _ (dvd_prod_of_mem t (mem_univ i)))
  let w := fun v : I → ℕ => if ∀ i, v i=(f i).natDegree then (1:ℝ) else 0
  have lim := observable_mean A f K (fun i => ⟨good i,sp i⟩) w
  have test (g : Aut K) : (∀ i, fixed K (f i) g=(f i).natDegree) ↔ g=1 := by
    constructor
    · intro hits
      have same : g.toAlgHom=(1 : Aut K).toAlgHom := by
        apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K P)
        intro x hx
        have z := (Polynomial.mem_rootSet_of_ne pn).mp hx
        change aeval x (∏ i,t i)=0 at z
        rw [map_prod,prod_eq_zero_iff] at z
        obtain ⟨i,_,hi⟩ := z
        exact (full_fixed (good i) (sp i) g).mp (hits i) ⟨x,(Polynomial.mem_rootSet_of_ne (nz i)).mpr hi⟩
      exact AlgEquiv.ext fun x => AlgHom.congr_fun same x
    · rintro rfl i
      exact (full_fixed (good i) (sp i) 1).mpr (fun _ => rfl)
  have avg : uniform (Aut K) (fun g => w (fun i => fixed K (f i) g)) = (Module.finrank ℚ K:ℝ)⁻¹ := by
    change (∑ g : Aut K, w (fun i => fixed K (f i) g)) / _ = _
    simp only [w,test,Finset.sum_ite_eq',Finset.mem_univ,if_true,one_div]
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank]
  exact avg ▸ lim

#print axioms full_family_mean
end
end Arxiv.«2211.10788».HosoyaSplitDensity
