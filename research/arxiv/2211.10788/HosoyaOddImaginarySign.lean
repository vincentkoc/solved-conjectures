import HosoyaOddCyclotomicCharacters
/-! A cyclotomic automorphism changing only the imaginary quadratic sign. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem Motion.translation_period {n : ℕ} (x y : ZMod n) :
    (⟨1,x,y⟩ : Motion n)^n=1 := by
  have v (m : ℕ) : (⟨1,x,y⟩ : Motion n)^m=⟨1,(m:ZMod n)*x,(m:ZMod n)*y⟩ := by
    induction m with
    | zero => ext <;> simp
    | succ m ih =>
      rw [pow_succ,ih]
      apply Motion.ext <;> simp [add_mul]
  rw [v]
  apply Motion.ext <;> simp

variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

omit [Algebra ℚ K] in
private theorem half_phase {n : ℕ} [NeZero n] {z : K} (h : IsPrimitiveRoot z (4*n)) :
    z^(2*n)= -1 := by
  have sq : (z^(2*n))^2=1 := by rw [←pow_mul,show 2*n*2=4*n by omega,h.pow_eq_one]
  refine (sq_eq_one_iff.mp sq).resolve_left (h.pow_ne_one_of_pos_of_lt ?_ ?_) <;> have := NeZero.pos n <;> omega

def imaginary {n : ℕ} (Z : Layer K (4*n)) := Z.z^n

theorem imaginary_sq {n : ℕ} [NeZero n] (Z : Layer K (4*n)) : imaginary Z^2= -1 := by
  simpa [imaginary,←pow_mul,Nat.mul_comm n 2] using half_phase Z.primitive

def imaginarySign (i : K) (hi : i^2= -1) : Aut K →* ℤˣ := by
  classical
  have nz : i≠0 := by rintro rfl; norm_num at hi
  have flip : -i≠i := by intro eq; apply nz; linear_combination -eq/2
  have alt (g : Aut K) : g i=i ∨ g i= -i := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←map_pow,hi,map_neg,map_one])
  refine { toFun := fun g => if g i=i then 1 else -1
           map_one' := by simp
           map_mul' := ?_ }
  intro g h
  rcases alt g with a|a <;> rcases alt h with b|b <;>
    simp [AlgEquiv.mul_apply,b,map_neg,a,flip]

theorem imaginarySign_apply (i : K) (hi : i^2= -1) (g : Aut K) :
    imaginarySign i hi g=(if g i=i then 1 else -1) := rfl

theorem independent_imaginary {n : ℕ} [NeZero n] [NeZero (4*n)]
    [NumberField K] [IsGalois ℚ K] (Z : Layer K (4*n)) (odd : Odd n) (h5 : 5∣n) :
    let L : Layer K n := Z.atDivisor (r:=4) rfl
    Function.Surjective (L.action.prod (imaginarySign (imaginary Z) (imaginary_sq Z))) := by
  let L : Layer K n := Z.atDivisor (r:=4) rfl
  let I := imaginarySign (imaginary Z) (imaginary_sq Z)
  change Function.Surjective (L.action.prod I)
  have c2 : (1+2*n).Coprime 2 := Nat.coprime_two_right.mpr ⟨n,by omega⟩
  have cn : (1+2*n).Coprime n := (Nat.coprime_add_mul_right_left 1 n 2).mpr (Nat.coprime_one_left _)
  have cp : (1+2*n).Coprime (4*n) := (show (1+2*n).Coprime 4 from c2.mul_right c2).mul_right cn
  have prim := (Z.primitive.pow_iff_coprime (NeZero.pos (4*n)) (1+2*n)).mpr cp
  have orbit : Z.z^(1+2*n)∈MulAction.orbit (Aut K) Z.z := by
    apply (Normal.minpoly_eq_iff_mem_orbit K).mp
    have v (x : K) (hx : IsPrimitiveRoot x (4*n)) : minpoly ℚ x=cyclotomic (4*n) ℚ := by
      convert! (cyclotomic_eq_minpoly_rat hx (NeZero.pos (4*n))).symm using 2
      exact Subsingleton.elim _ _
    exact (v _ prim).trans (v _ Z.primitive).symm
  obtain ⟨g,hg⟩ := orbit
  have neg : g Z.z= -Z.z := by change g Z.z=Z.z^(1+2*n) at hg; rw [hg,pow_add,pow_one,half_phase Z.primitive,mul_neg_one]
  have zi : g (imaginary Z)= -imaginary Z := by simp [imaginary,neg,odd.neg_pow]
  have iz : imaginary Z≠0 := by intro h; have e := imaginary_sq Z; rw [h] at e; norm_num at e
  have sign : I g= -1 := by
    rw [show I g=if g (imaginary Z)=imaginary Z then 1 else -1 from rfl,zi,if_neg]
    intro h
    apply iz
    linear_combination -h/2
  have exponent : L.phase (1:(ZMod n)ˣ).val=g L.z := by
    change L.z^(1:ZMod n).val=g (Z.z^4)
    rw [ZMod.val_one_eq_one_mod,←pow_eq_pow_mod 1 L.primitive.pow_eq_one,pow_one,map_pow,neg]
    change Z.z^4=(-Z.z)^4
    ring
  have fix := L.disc_character h5 exponent
  have slope := L.slope_fixed exponent (by simpa [Layer.cycloChar,unitAt] using fix)
  have motion : L.action g=⟨1,(L.action g).source,(L.action g).target⟩ := Motion.ext slope rfl rfl
  have clean : L.action (g^n)=1 := by rw [map_pow,motion,Motion.translation_period]
  have sg : I (g^n)= -1 := by rw [map_pow,sign,odd.neg_one_pow]
  rintro ⟨M,j⟩
  obtain ⟨h,hm⟩ := L.action_surjective odd M
  change ∃ t, (L.action t,I t)=(M,j)
  by_cases hit : I h=j
  · exact ⟨h,Prod.ext hm hit⟩
  · refine ⟨g^n*h,Prod.ext (by rw [map_mul,clean,one_mul,hm]) ?_⟩
    change I (g^n*h)=j
    rw [map_mul,sg]
    have opp (a b : ℤˣ) (ne : a≠b) : -1*a=b := by
      rcases Int.units_eq_one_or a with A|A <;> rcases Int.units_eq_one_or b with B|B <;>
        rw [A,B] at ne ⊢ <;> first | exact (ne rfl).elim | decide
    exact opp _ _ hit

#print axioms independent_imaginary
end
end Arxiv.«2211.10788».OddHosoyaAction
