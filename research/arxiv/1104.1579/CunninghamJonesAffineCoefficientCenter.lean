import CunninghamJonesCyclicMultiplierTranslation

/-! The augmentation determines the sign of a multiplier, and its first
moment determines an affine center in the full cyclic group. -/

namespace CunninghamChain.CyclicJones
open Function Finset AddMonoidAlgebra

theorem centered_multiplier {N : ℕ} [NeZero N] (h : Cyc ℤ N) {t a : ZMod N} {s : ℤ}
    (ut : IsUnit t) (unit : IsUnit (341:ZMod N)) (sum : ∑ i,h.coeff i=341)
    (tr : scale t h=single a s*h) :
    ∃ c : ZMod N, ∀ k : ℕ, ∀ i : ZMod N, h.coeff (c+t^k*(i-c))=h.coeff i := by
  let f (i : ZMod N) := t*i-a
  have inj : Injective f := fun i j e => ut.mul_right_inj.mp (sub_left_inj.mp e)
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have scaled (v : Cyc ℤ N) (i : ZMod N) : (scale t v).coeff (t*i)=v.coeff i := by
    classical
    induction v using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add j b v _ _ ih => simp [ih,Finsupp.single_apply,ut.mul_right_inj]
  have eq (i : ZMod N) : h.coeff i=s*h.coeff (f i) := by
    have q := congrArg (fun v : Cyc ℤ N => v.coeff (t*i)) tr
    rw [scaled,coeff_single_mul_apply] at q
    simpa [f,sub_eq_add_neg,add_comm] using q
  have reindex : ∑ i,h.coeff (f i)=∑ i,h.coeff i := e.sum_comp h.coeff
  have signs := sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  rw [←mul_sum,reindex,sum] at signs
  have sig : s=1 := by omega
  have inv (i) : h.coeff (f i)=h.coeff i := by simpa [sig] using (eq i).symm
  let W := ∑ i,(h.coeff i:ZMod N)*i
  have shift := e.sum_comp (fun i => (h.coeff i:ZMod N)*i)
  change ∑ i,(h.coeff (f i):ZMod N)*f i=W at shift
  simp only [inv,f,mul_sub] at shift
  have total : ∑ i,(h.coeff i:ZMod N)=341 := by rw [←Int.cast_sum,sum];norm_num
  have moment : t*W-341*a=W := by
    rw [←total,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
    convert shift using 1
    apply sum_congr rfl
    intro i _
    ring
  obtain ⟨u,hu⟩ := unit
  let c := (↑u⁻¹:ZMod N)*W
  have undo : (341:ZMod N)*c=W := by
    dsimp [c]
    rw [←hu,←mul_assoc,Units.mul_inv,one_mul]
  have center : a=(t-1)*c := by
    apply (show IsUnit (341:ZMod N) from ⟨u,hu⟩).mul_right_inj.mp
    linear_combination -moment + (1-t)*undo
  refine ⟨c,?_⟩
  intro k i
  induction k with
  | zero => simp
  | succ k ih =>
    have id : c+t^(k+1)*(i-c)=f (c+t^k*(i-c)) := by
      dsimp [f]
      rw [center,pow_succ']
      ring
    rw [id,inv,ih]

#print axioms centered_multiplier
end CunninghamChain.CyclicJones
