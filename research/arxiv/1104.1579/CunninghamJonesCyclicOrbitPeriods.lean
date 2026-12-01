import CunninghamJonesCyclicMultiplierTranslation

/-! The weights at two adjacent places bound the order of the multiplier. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra Function

private theorem scale_at {N : ℕ} {t : ZMod N} (ut : IsUnit t) (v : Cyc ℤ N) (i : ZMod N) :
    (scale t v).coeff (t*i)=v.coeff i := by
  classical
  induction v using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add j c v _ _ ih => simp [ih,Finsupp.single_apply,ut.mul_right_inj]

theorem periodic_fiber {α : Type*} [Fintype α] (f : α → α) (inj : Injective f)
    (w : α → ℤ) (nn : ∀ i, 0≤w i) (inv : ∀ i, w (f i)=w i) (x : α) :
    ∃ d : ℕ, 0<d ∧ (d:ℤ)*w x≤∑ i, w i ∧ IsPeriodicPt f d x := by
  classical
  let s := Finset.univ.filter (fun i => w i=w x)
  let y : s := ⟨x,by simp [s]⟩
  let F (i : s) : s := ⟨f i,by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(inv i).trans (Finset.mem_filter.mp i.property).2⟩⟩
  have embed : Semiconj (fun i : s => (i : α)) F f := fun _ => rfl
  have fi : Injective F := fun i j eq => Subtype.ext (inj (congrArg Subtype.val eq))
  let d := minimalPeriod F y
  have small : d ≤ s.card := by simpa [d] using (minimalPeriod_le_card (f:=F) (x:=y))
  have eqsum : (s.card:ℤ)*w x = ∑ i ∈ s, w i := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i hi
    exact ((Finset.mem_filter.mp hi).2).symm
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => nn i)
  refine ⟨d,minimalPeriod_pos_of_mem_periodicPts (fi.mem_periodicPts y),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast small) (nn x)).trans (eqsum ▸ bound)
  · exact (isPeriodicPt_minimalPeriod F y).map embed

theorem adjacent_periods {N : ℕ} [NeZero N] {t : ZMod N} (ut : IsUnit t)
    {h : Cyc ℤ N} (mass : h*scale (-1) h=341^2) (lo : h.coeff 0=17)
    (hi : h.coeff (-1)=18) {a : ZMod N} {s : ℤ} (sign : s^2=1)
    (tr : scale t h=single a s*h) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u≤402 ∧ v≤358 ∧ t^(u.lcm v)=1 := by
  let f (i : ZMod N) := t*i-a
  let w (i : ZMod N) := (h.coeff i)^2
  have fi : Injective f := fun i j eq => ut.mul_right_inj.mp (sub_left_inj.mp eq)
  have inv (i) : w (f i)=w i := by
    have e := congrArg (fun v : Cyc ℤ N => v.coeff (t*i)) tr
    rw [scale_at ut,coeff_single_mul_apply] at e
    change (h.coeff (t*i-a))^2=_
    rw [←show -a+t*i=t*i-a by ring]
    change _=(h.coeff i)^2
    rw [e,mul_pow,sign,one_mul]
  have total : ∑ i, w i=116281 := by
    have e := congrArg (fun v : Cyc ℤ N => v.coeff 0) mass
    rw [dot_zero] at e
    norm_num at e
    have hnum : (116281 : Cyc ℤ N).coeff 0=116281 := by change (Finsupp.single (0 : ZMod N) (116281:ℤ)) 0=_;simp
    simpa [w,pow_two,hnum] using e
  obtain ⟨u,up,ub,ux⟩ := periodic_fiber f fi w (fun i => sq_nonneg _) inv 0
  obtain ⟨v,vp,vb,vx⟩ := periodic_fiber f fi w (fun i => sq_nonneg _) inv (-1)
  rw [total] at ub vb
  simp [w,lo] at ub
  simp [w,hi] at vb
  refine ⟨u,v,up,vp,by omega,by omega,?_⟩
  let l := u.lcm v
  have iter (k : ℕ) (i j : ZMod N) : f^[k] i-f^[k] j=t^k*(i-j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply',pow_succ']
      dsimp [f]
      linear_combination t*ih
  have p₀ := ux.trans_dvd (Nat.dvd_lcm_left u v)
  have p₁ := vx.trans_dvd (Nat.dvd_lcm_right u v)
  have eq := iter (u.lcm v) 0 (-1)
  rw [p₀.eq,p₁.eq] at eq
  simpa using eq.symm

#print axioms periodic_fiber
#print axioms adjacent_periods
end CunninghamChain.CyclicJones
