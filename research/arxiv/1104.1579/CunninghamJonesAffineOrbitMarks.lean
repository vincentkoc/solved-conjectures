import CunninghamJonesCyclicOrbitPeriods

/-! Barycentres of invariant square weights in finite cyclic quotients. -/

namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra Function Finset

theorem translation_squares {N : ℕ} [NeZero N] {t a : ZMod N} (ut : IsUnit t)
    {h : Cyc ℤ N} {s : ℤ} (hs : s^2=1) (tr : scale t h=single a s*h) :
    ∀ i : ZMod N, (h.coeff (t*i-a))^2=(h.coeff i)^2 := by
  have scaled (v : Cyc ℤ N) (i : ZMod N) : (scale t v).coeff (t*i)=v.coeff i := by
    classical
    induction v using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add j c v _ _ ih => simp [ih,Finsupp.single_apply,ut.mul_right_inj]
  intro i
  have eq := congrArg (fun v : Cyc ℤ N => v.coeff (t*i)) tr
  rw [scaled,coeff_single_mul_apply] at eq
  rw [←show -a+t*i=t*i-a by ring,eq,mul_pow,hs,one_mul]

theorem square_total {N : ℕ} [NeZero N] {h : Cyc ℤ N}
    (mass : h*scale (-1) h=341^2) : ∑ i, (h.coeff i)^2=(116281:ℤ) := by
  have eq := congrArg (fun v : Cyc ℤ N => v.coeff 0) mass
  rw [dot_zero] at eq
  norm_num at eq
  have one : (116281 : Cyc ℤ N).coeff 0=116281 := by
    change (Finsupp.single (0 : ZMod N) (116281:ℤ)) 0=_
    simp
  simpa [pow_two,one] using eq

/-- An invariant mass invertible modulo the observation period fixes the
translation by its first moment. -/
theorem translated_center {N : ℕ} [NeZero N] (π : ZMod N →+* ZMod 61440)
    (t a : ZMod N) (ut : IsUnit t) (ht : π t=961)
    (w : ZMod N → ℤ) (inv : ∀ i, w (t*i-a)=w i) (total : ∑ i,w i=116281) :
    ∃ c : ZMod 61440, π a=960*c := by
  let f (i : ZMod N) := t*i-a
  have inj : Injective f := fun i j eq => ut.mul_right_inj.mp (sub_left_inj.mp eq)
  let c := ∑ i, (w i:ZMod 61440)*π i
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have changeVar := e.sum_comp (fun i : ZMod N => (w i:ZMod 61440)*π i)
  change ∑ i, (w (t*i-a):ZMod 61440)*π (t*i-a)=c at changeVar
  simp only [inv,map_sub,map_mul,ht,mul_sub] at changeVar
  have wt : ∑ i, (w i:ZMod 61440)=116281 := by rw [←Int.cast_sum,total];norm_num
  have moment : 961*c-116281*π a=c := by
    rw [←wt,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
    convert changeVar using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have inverse : (116281:ZMod 61440)*59401=1 := by decide
  refine ⟨59401*c,?_⟩
  calc
    π a = (116281*59401)*π a := by rw [inverse,one_mul]
    _ = 960*(59401*c) := by linear_combination -59401*moment

/-- For this quotient 960 squared vanishes, so the projected iterates are
arithmetic progressions. -/
theorem marked_iterates {N : ℕ} (π : ZMod N →+* ZMod 61440) (t a : ZMod N)
    (ht : π t=961) {c : ZMod 61440} (ha : π a=960*c) (k : ℕ) (i : ZMod N) :
    π ((fun z => t*z-a)^[k] i)=π i+960*(k:ZMod 61440)*(π i-c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',map_sub,map_mul,ht,ha,ih,Nat.cast_succ]
    have zero : (960:ZMod 61440)^2=0 := by decide
    linear_combination zero*(k:ZMod 61440)*(π i-c)

#print axioms translation_squares
#print axioms square_total
#print axioms translated_center
#print axioms marked_iterates

end CunninghamChain.CyclicJones
