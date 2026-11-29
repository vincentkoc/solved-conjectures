import HosoyaOddDivisorActions

/-! The first failed root lift in an odd prime-power tower. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset
open scoped Classical
noncomputable section

namespace Motion
private theorem point_iff {n : ℕ} [NeZero n] (M : Motion n) (b : Bool) :
    0<M.fixedCount b ↔ (1-M.slope.val)∣(if b then M.target else M.source) := by
  rw [Motion.fixedCount,Finset.card_pos,Finset.filter_nonempty_iff]
  simp only [Finset.mem_univ,true_and,Motion.apply]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,by linear_combination h⟩
  · rintro ⟨i,h⟩
    exact ⟨i,by linear_combination h⟩

variable {l : ℕ} [Fact l.Prime]
theorem stepDvd (l e : ℕ) : l^e ∣ l^(e+1) := pow_dvd_pow _ (Nat.le_succ e)

private theorem divides_step {e : ℕ} (c : ZMod (l^(e+1))) (nz : c≠0) :
    c ∣ (l^e : ℕ) := by
  let g := c.val.gcd (l^(e+1))
  have low : g∣l^e := by
    by_contra h
    have eq := Nat.eq_prime_pow_of_dvd_least_prime_pow (Fact.out : l.Prime) h
      (Nat.gcd_dvd_right c.val (l^(e+1)))
    have div := Nat.gcd_dvd_left c.val (l^(e+1))
    change g∣c.val at div
    rw [eq] at div
    have pos : 0<c.val := Nat.pos_of_ne_zero (fun z => nz (by rw [←ZMod.natCast_zmod_val c,z]; simp))
    exact c.val_lt.not_ge (Nat.le_of_dvd pos div)
  have base : c∣(g:ZMod (l^(e+1))) := ⟨c⁻¹,(ZMod.mul_inv_eq_gcd c).symm⟩
  exact base.trans (Nat.cast_dvd_cast low)

private theorem ker_multiple {n d : ℕ} [NeZero n] (h : d∣n) (x : ZMod n)
    (z : ZMod.castHom h (ZMod d) x=0) : (d:ZMod n)∣x := by
  have hval : d∣x.val := (ZMod.natCast_eq_zero_iff ..).mp (by simpa only [ZMod.castHom_apply,ZMod.cast_eq_val] using z)
  simpa only [ZMod.natCast_zmod_val] using Nat.cast_dvd_cast (α:=ZMod n) hval

/-- If the lower action has a fixed point and the upper action has none,
the multiplier at the upper level equals one. -/
private theorem slope_one {e : ℕ} (M : Motion (l^(e+1))) (b : Bool)
    (has : 0<(M.reduce (stepDvd l e)).fixedCount b) (lost : M.fixedCount b=0) : M.slope=1 := by
  let h := stepDvd l e
  let f := ZMod.castHom h (ZMod (l^e))
  let c := 1-M.slope.val
  let t := if b then M.target else M.source
  have low : f c∣f t := by
    have p := ((M.reduce h).point_iff b).mp has
    rw [show f c=1-f M.slope.val from map_sub f _ _ |>.trans (by rw [map_one])]
    cases b <;> exact p
  by_contra neq
  have nz : c≠0 := fun z => neq (Units.ext (by apply Eq.symm; exact sub_eq_zero.mp z))
  obtain ⟨j,hj⟩ := low
  obtain ⟨i,hi⟩ := ZMod.castHom_surjective h j
  have zero : f (t-c*i)=0 := by rw [map_sub,map_mul,show f i=j from hi,hj,sub_self]
  have dv := (divides_step c nz).trans (ker_multiple h _ zero)
  have hit := (M.point_iff b).mpr (show c∣t from by
    simpa only [sub_add_cancel] using dvd_add dv (dvd_mul_right c i))
  omega

def fresh {l : ℕ} [Fact l.Prime] (e : ℕ) (M : Motion (l^(e+1))) : Prop :=
  0<M.fixedCount false ∧ M.fixedCount true=0 ∧ 0<(M.reduce (stepDvd l e)).fixedCount true

theorem fresh_iff {e : ℕ} (M : Motion (l^(e+1))) :
    fresh e M ↔ M.slope=1 ∧ M.source=0 ∧ M.target≠0 ∧ ZMod.castHom (stepDvd l e) (ZMod (l^e)) M.target=0 := by
  have positive (k : ℕ) : k=0 ↔ ¬0<k := by omega
  constructor
  · rintro ⟨src,empty,low⟩
    have one := slope_one M true low empty
    refine ⟨one,?_,?_,?_⟩
    · simpa [point_iff,one] using src
    · simpa [positive,point_iff,one] using empty
    · simpa [point_iff,reduce,one] using low
  · rintro ⟨one,s,t,red⟩
    exact ⟨by simp [point_iff,one,s], by simpa [positive,point_iff,one] using t,
      by simpa [point_iff,reduce,one] using red⟩

#print axioms fresh_iff
end Motion
end
end Arxiv.«2211.10788».OddHosoyaAction
