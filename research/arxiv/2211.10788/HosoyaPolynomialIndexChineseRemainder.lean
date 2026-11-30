import HosoyaPolynomialIndexMotions

/-! A local polynomial index and its root witness glue independently by the Chinese remainder theorem. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Finset Polynomial OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] (d : ι → ℕ) (cop : Pairwise (fun i j => (d i).Coprime (d j)))
local notation "N" => ∏ i,d i
private def project (j : ι) := ZMod.castHom (dvd_prod_of_mem d (mem_univ j)) (ZMod (d j))

private theorem project_equation (j : ι) (P : ℤ[X]) (M : Motion N) (x i : ZMod N) :
    let f := project d j
    let g := M.reduce (dvd_prod_of_mem d (mem_univ j))
    f (value P x*M.source-M.target+M.slope.val*i)=
      value P (f x)*g.source-g.target+g.slope.val*(f i) := by
  simp only [project,_root_.map_add,_root_.map_sub,_root_.map_mul,map_value]
  rfl

include cop in
theorem allowed_product (P : ℤ[X]) (M : Motion N) :
    allowed P M ↔ ∀ j, allowed P (M.reduce (dvd_prod_of_mem d (mem_univ j))) := by
  let e := ZMod.prodEquivPi d cop
  have eq (x : ZMod N) (j : ι) : e x j=project d j x := ZMod.prodEquivPi_apply d cop x j
  constructor
  · rintro ⟨x,i,h⟩ j
    exact ⟨project d j x,project d j i,(project_equation d j P M x i).symm.trans (congrArg (project d j) h)⟩
  · intro h
    choose x i hi using h
    refine ⟨e.symm x,e.symm i,e.injective (funext fun j => ?_)⟩
    simp only [eq,project_equation]
    have ex (v : ∀ j,ZMod (d j)) : project d j (e.symm v)=v j := (eq _ _).symm.trans (congrFun (e.apply_symm_apply v) j)
    simpa only [ex] using hi j

include cop in
theorem joint_survival [∀ j, NeZero (d j)] [NeZero N] (P : ℤ[X]) :
    uniform (Motion N) (fun M => indicator (allowed P M))=
      ∏ j, uniform (Motion (d j)) (fun g => indicator (allowed P g)) := by
  rw [←Motion.coprime_product d cop]
  congr 1;funext M
  by_cases h : allowed P M
  · have all := (allowed_product d cop P M).mp h
    simp [indicator,h,all]
  · obtain ⟨j,bad⟩ := not_forall.mp (fun all => h ((allowed_product d cop P M).mpr all))
    rw [show indicator (allowed P M)=0 by simp [indicator,h]]
    symm
    exact prod_eq_zero (mem_univ j) (by simp [indicator,bad])

#print axioms allowed_product
#print axioms joint_survival
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
