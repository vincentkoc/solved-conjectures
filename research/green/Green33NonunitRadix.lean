import Mathlib

/-! A progression of arbitrary step has a small additive complement even
when the step is a nonunit. The extra term is the index of its subgroup. -/
namespace Green33AllCofactorRepair
open Finset
open scoped Pointwise

theorem coset_digits (w n : ℕ) [NeZero n] (x : ZMod n) :
    ∃ b<Nat.gcd w n,∃ t<n/Nat.gcd w n,(b:ZMod n)+w*(t:ZMod n)=x := by
  let g:=Nat.gcd w n
  let p:=n/g
  let v:=w/g
  have gp : 0<g:=Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have order : g*p=n:=Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have step : g*v=w:=Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have pp : 0<p:=by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,mul_zero] at order
    exact (NeZero.ne n) order.symm
  let _ : NeZero p:=⟨pp.ne'⟩
  have cop : v.Coprime p:=Nat.coprime_div_gcd_div_gcd gp
  obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime v p).mpr cop
  let y:ZMod p:=↑u⁻¹*((x.val/g:ℕ):ZMod p)
  have eq : ((v*y.val:ℕ):ZMod p)=((x.val/g:ℕ):ZMod p) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,←hu]
    simp [y,←mul_assoc]
  have e:=((ZMod.natCast_eq_natCast_iff ..).mp eq).mul_left' g
  change g*(v*y.val)≡g*(x.val/g) [MOD g*p] at e
  rw [←Nat.mul_assoc,step,order] at e
  have add:=e.add_left (x.val%g)
  rw [Nat.mod_add_div] at add
  refine ⟨x.val%g,Nat.mod_lt _ gp,y.val,y.val_lt,?_⟩
  have h:=(ZMod.natCast_eq_natCast_iff ..).mpr add
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using h

/-- In the canonical high and low digits, coincident summands force both
coordinates to vanish. Reduction modulo the subgroup index kills the
coset coordinate, after which the bounded digits agree as integers. -/
private theorem digit_coincidence (w n d b a : ℕ) [NeZero n] (dp : 0 < d)
    (hb : b < Nat.gcd w n) (ha : a < n / Nat.gcd w n)
    (same : w * (a % d) ≡ b + w * (d * (a / d)) [MOD n]) :
    b = 0 ∧ a = 0 := by
  let g := Nat.gcd w n
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have zero (v : ℕ) : w * v ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left w n) v)
  have small := (zero (a % d)).symm.trans (same.of_dvd (Nat.gcd_dvd_right w n))
  have red := small.trans ((zero (d * (a / d))).add_left b)
  have bz : b = 0 := (show b ≡ 0 [MOD g] by simpa using red.symm).eq_of_lt_of_lt hb gp
  subst b
  simp only [zero_add] at same
  have co := same.cancel_left_div_gcd (NeZero.pos n)
  rw [Nat.gcd_comm n w] at co
  have lo := Nat.mod_le a d
  have hi := Nat.mul_div_le a d
  have eq := co.eq_of_lt_of_lt (lo.trans_lt ha) (hi.trans_lt ha)
  have z : a / d = 0 := by
    by_contra h
    have le : d ≤ d * (a / d) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    have small := Nat.mod_lt a dp
    omega
  have split := Nat.mod_add_div a d
  rw [z, Nat.mul_zero] at eq split
  omega

theorem separated_complement (w n d : ℕ) [NeZero n] (positive : 0<d) :
    ∃ R:Finset (ZMod n),(∀ x:ZMod n,∃ t<d,∃ r∈R,(w:ZMod n)*t+r=x ∧ ((w:ZMod n)*t=r → x=0)) ∧
      R.card≤n/d+Nat.gcd w n := by
  let g:=Nat.gcd w n
  let p:=n/g
  let low (v:ℕ×ℕ):ZMod n:=((v.1+w*(d*v.2):ℕ):ZMod n)
  let R:=((range g)×ˢ(range (p/d+1))).image low
  refine ⟨R,?_,?_⟩
  · intro x
    obtain ⟨b,hb,a,ha,eq⟩:=coset_digits w n x
    have hd : a/d<p/d+1:=Nat.lt_succ_of_le (Nat.div_le_div_right ha.le)
    refine ⟨a%d,Nat.mod_lt _ positive,low (b,a/d),
      mem_image.mpr ⟨(b,a/d),mk_mem_product (mem_range.mpr hb) (mem_range.mpr hd),rfl⟩,?_⟩
    constructor
    · rw [←eq]
      change (w:ZMod n)*((a%d:ℕ):ZMod n)+((b+w*(d*(a/d)):ℕ):ZMod n)=_
      have split:=congrArg (fun j:ℕ=>(j:ZMod n)) (Nat.mod_add_div a d)
      push_cast at split ⊢
      linear_combination (w:ZMod n)*split
    · intro same
      have congr : w*(a%d) ≡ b+w*(d*(a/d)) [MOD n] := by
        apply (ZMod.natCast_eq_natCast_iff ..).mp
        simpa only [Nat.cast_mul] using same
      obtain ⟨bz,az⟩ := digit_coincidence w n d b a positive hb ha congr
      simpa [bz,az] using eq.symm
  · have cap : R.card≤g*(p/d+1):=by simpa only [card_product,card_range] using (card_image_le (f:=low) (s:=range g ×ˢ range (p/d+1)))
    have prod : g*(p/d)≤n/d:=by
      apply (Nat.le_div_iff_mul_le positive).mpr
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left g (Nat.div_mul_le_self p d)).trans_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..))
    exact cap.trans (by rw [Nat.mul_add,Nat.mul_one];omega)

theorem nonunit_complement (w n d : ℕ) [NeZero n] (dp : 0 < d) :
    ∃ R : Finset (ZMod n), (∀ x : ZMod n, ∃ t < d, ∃ r ∈ R, (w : ZMod n)*t+r=x) ∧
      R.card ≤ n/d+Nat.gcd w n := by
  obtain ⟨R, digits, cap⟩ := separated_complement w n d dp
  refine ⟨R, fun x => ?_, cap⟩
  obtain ⟨t, ht, r, hr, eq, _⟩ := digits x
  exact ⟨t, ht, r, hr, eq⟩

#print axioms separated_complement
#print axioms coset_digits
#print axioms nonunit_complement
end Green33AllCofactorRepair
