import Green33CoreSignedError
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Character sums of a reflected set in a ternary group give
integer parameters after multiplying by two and adding one. -/
namespace Green33TernaryDeficit
open Finset Green33ReflectionRigidity Green33CoreSpectrum
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def amplitude (D:Finset G) (χ:AddChar G ℂ):ℂ:=∑ a∈D,χ a
noncomputable def parameter (D:Finset G) (χ:AddChar G ℂ):ℤ:=
  3*((D.filter (fun a=>χ a=1)).card:ℤ)-D.card+1

omit [Fintype G] in
private theorem neg_members (D:Finset G) (stable:reflectedPart D 0=D) (x:G) (hx:x∈D) : -x∈D:=by
  have h:x∈reflectedPart D 0:=stable.symm ▸ hx
  simpa only [zero_sub] using (mem_filter.mp h).2

omit [Fintype G] in
theorem reflected_sum (D:Finset G) (stable:reflectedPart D 0=D) (f:G→ℂ) :
    (∑ a∈D,f (-a))=∑ a∈D,f a:=
  sum_nbij' (fun a=>-a) (fun a=>-a) (fun a ha=>neg_members D stable a ha)
    (fun a ha=>neg_members D stable a ha) (fun a _=>neg_neg a) (fun a _=>neg_neg a)
    (fun _ _=>rfl)

omit [Fintype G] in
theorem parameter_eq (D:Finset G) (stable:reflectedPart D 0=D)
    (ternary:∀ a:G,a+a+a=0) (χ:AddChar G ℂ) :
    (parameter D χ:ℂ)=2*amplitude D χ+1 := by
  have pt (a:G) : χ a+χ (-a)=(if χ a=1 then 3 else 0)-1:=by
    have d:a+a=-a:=eq_neg_of_add_eq_zero_left (ternary a)
    have c:(χ a)^3=1:=by
      simpa only [χ.map_add_eq_mul,χ.map_zero_eq_one,pow_succ,pow_zero,one_mul] using congrArg χ (ternary a)
    rw [←d,χ.map_add_eq_mul]
    by_cases one:χ a=1
    · rw [if_pos one,one];norm_num
    rw [if_neg one]
    have eq:(χ a-1)*((χ a)^2+χ a+1)=0:=by linear_combination c
    have fac:=(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr one)
    linear_combination fac
  have sum:=sum_congr (s₁:=D) rfl (fun a _=>pt a)
  simp only [sum_add_distrib,reflected_sum D stable (fun a=>χ a),sum_sub_distrib,
    ←sum_filter,sum_const,nsmul_eq_mul,mul_one] at sum
  simp only [parameter,Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    amplitude]
  linear_combination -sum

theorem parameter_window (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (ternary:∀ a:G,a+a+a=0) (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H)
    (χ:AddChar G ℂ) (nz:χ≠0) :
    |(parameter D χ)^2-(4*(D.card:ℤ)+1)|≤4*((H:ℤ)+4) := by
  have diag:(∑ a∈D,(χ+χ) a)=amplitude D χ:=by
    rw [amplitude,←reflected_sum D stable (fun a=>χ a)]
    apply sum_congr rfl;intro a _
    rw [AddChar.add_apply,←χ.map_add_eq_mul,eq_neg_of_add_eq_zero_left (ternary a)]
  have h:=character_law D 0 stable χ nz
  simp only [full,sdiff_self,Finset.bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero,χ.map_zero_eq_one,mul_one,diag] at h
  have b:(D.card:ℝ)^2≤2*Fintype.card G+(H:ℝ):=by exact_mod_cast bd
  have id:(((parameter D χ)^2-(4*(D.card:ℤ)+1):ℤ):ℂ)=
      4*((amplitude D χ)^2+amplitude D χ-(D.card:ℂ)):=by
    push_cast;rw [parameter_eq D stable ternary χ];ring
  have n:=congrArg norm id
  simp only [Complex.norm_intCast,norm_mul,Complex.norm_ofNat] at n
  change ‖(amplitude D χ)^2+amplitude D χ-(D.card:ℂ)‖≤_ at h
  have lim:(|(parameter D χ)^2-(4*(D.card:ℤ)+1)|:ℤ)≤4*((H:ℤ)+4):=by
    have cast: |(((parameter D χ)^2-(4*(D.card:ℤ)+1):ℤ):ℝ)|≤4*((H:ℝ)+4):=by
      linarith only [n,h,b]
    exact_mod_cast cast
  exact lim

#print axioms reflected_sum
#print axioms parameter_eq
#print axioms parameter_window
end Green33TernaryDeficit
