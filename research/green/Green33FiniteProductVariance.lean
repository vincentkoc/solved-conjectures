import Mathlib

/-! A variance bound for independent finite coordinates, proved by conditioning. -/
open Finset
open scoped BigOperators
namespace Green33SlideFloor
variable {G:Type*} [Fintype G] [Nonempty G]

noncomputable def variance {α:Type*} [Fintype α] (f:α→ℝ) : ℝ :=
  (𝔼 x,f x^2)-(𝔼 x,f x)^2

theorem center_identity (f:G→ℝ) (a:ℝ) :
    (𝔼 x,(f x-a)^2)=variance f+((𝔼 x,f x)-a)^2 := by
  simp_rw [show ∀ x,(f x-a)^2=f x^2-f x*(2*a)+a^2 by intro;ring]
  rw [expect_add_distrib,expect_sub_distrib,←expect_mul,Fintype.expect_const]
  unfold variance
  ring

private theorem range_bound (f:G→ℝ) (b:ℝ) (bound:∀ x y,|f x-f y|≤b) : variance f≤b^2/4 := by
  obtain ⟨z,_,lo⟩:=exists_min_image (univ:Finset G) f univ_nonempty
  let a:=f z+b/2
  have bn:0≤b:=(abs_nonneg _).trans (bound z z)
  have squares (x:G):(f x-a)^2≤(b/2)^2:=by
    have l:=lo x (mem_univ x)
    have u:=(abs_le.mp (bound x z)).2
    apply (sq_le_sq).mpr
    rw [abs_of_nonneg (by linarith : 0≤b/2)]
    dsimp [a];exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e:(𝔼 x,(f x-a)^2)≤(b/2)^2:=expect_le univ_nonempty fun x _=>squares x
  rw [center_identity] at e
  nlinarith [sq_nonneg ((𝔼 x,f x)-a)]

omit [Nonempty G] in
private theorem split_mean {n:ℕ} (f:(Fin (n+1)→G)→ℝ) :
    (𝔼 h,f h)=𝔼 x:G,𝔼 y:Fin n→G,f (Fin.cons x y) := by
  calc
    _=𝔼 p:G×(Fin n→G),f (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv (fun _:Fin (n+1)=>G)) _ _ (fun _=>rfl)).symm
    _=_:=by simpa only [univ_product_univ] using
      (expect_product (univ:Finset G) (univ:Finset (Fin n→G)) (fun p=>f (Fin.cons p.1 p.2)))

private theorem fin_variance (n:ℕ) (b:Fin n→ℝ) (f:(Fin n→G)→ℝ)
    (lip:∀ i h g,(∀ j,j≠i → h j=g j) → |f h-f g|≤b i) :
    variance f≤(∑ i,b i^2)/4 := by
  induction n with
  | zero =>
    have same (h:Fin 0→G):h=Fin.elim0:=Subsingleton.elim _ _
    simp [variance,same]
  | succ n ih =>
    let row (x:G) (h:Fin n→G):=f (Fin.cons x h)
    let μ (x:G):ℝ:=𝔼 h,row x h
    have within (x:G):variance (row x)≤(∑ i:Fin n,b i.succ^2)/4 := by
      apply ih (fun i=>b i.succ)
      intro i h g agree
      apply lip i.succ
      intro j diff
      refine Fin.cases ?_ (fun k=>?_) j diff
      · simp
      · intro dk
        simp only [Fin.cons_succ]
        exact agree k (fun eq=>dk (congrArg Fin.succ eq))
    have between:variance μ≤b 0^2/4:=by
      apply range_bound
      intro x y
      change |(𝔼 h,row x h)-(𝔼 h,row y h)|≤_
      rw [←expect_sub_distrib]
      apply (abs_expect_le _ _).trans
      apply expect_le univ_nonempty
      intro h _
      apply lip 0
      intro j diff
      refine Fin.cases ?_ (fun k=>?_) j diff
      · exact fun h=>False.elim (h rfl)
      · simp
    have avg:(𝔼 x,variance (row x))≤(∑ i:Fin n,b i.succ^2)/4:=
      expect_le univ_nonempty fun x _=>within x
    have split:variance f=(𝔼 x,variance (row x))+variance μ:=by
      unfold variance
      rw [split_mean f,split_mean (fun h=>f h^2)]
      change _=(𝔼 x,((𝔼 h,(row x h)^2)-(μ x)^2))+_
      rw [expect_sub_distrib]
      dsimp [μ,row];ring
    rw [split,Fin.sum_univ_succ]
    linarith

/-- A coordinate with maximal oscillation b contributes at most b²/4
to the variance, for independent uniform coordinates of any finite type. -/
theorem bounded_variance {C:Type*} [Fintype C] [DecidableEq C] (b:C→ℝ) (f:(C→G)→ℝ)
    (lip:∀ i h g,(∀ j,j≠i → h j=g j) → |f h-f g|≤b i) :
    variance f≤(∑ i,b i^2)/4 := by
  classical
  let e:=Fintype.equivFin C
  let E:=e.arrowCongr (Equiv.refl G)
  let g (h:Fin (Fintype.card C)→G):=f (E.symm h)
  have bound:=fin_variance _ (fun i=>b (e.symm i)) g (by
    intro i h h' agree
    apply lip
    intro j ne
    change h (e j)=h' (e j)
    exact agree _ (fun eq=>ne (e.injective (eq.trans (e.apply_symm_apply i).symm))))
  have v:variance f=variance g:=by
    unfold variance
    rw [Fintype.expect_equiv E (fun h=>f h^2) (fun h=>g h^2) (fun h=>by simp [g]),
      Fintype.expect_equiv E f g (fun h=>by simp [g])]
  rw [v]
  simpa only [Equiv.sum_comp e.symm (fun c=>b c^2)] using bound
#print axioms center_identity
#print axioms bounded_variance
end Green33SlideFloor
