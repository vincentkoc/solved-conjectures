import HosoyaOddQuarticSlopeSigns
import HosoyaQuarticCoordinates
import HosoyaOddWeightedSurvival

/-! Averaging the three positive quadratic signs gives two explicit slope-character factors. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Erdos478.FrobeniusCounts Finset QuarticTests
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

private theorem fixes_iff (g : Aut K) {x : K} (nz : x≠0) {a : ℤ} (eq : g x=(a:K)*x) :
    g x=x ↔ a=1 := by rw [eq,mul_eq_right₀ nz];norm_cast

theorem all_fixed_gate {n : ℕ} [NeZero n] (L : Layer K n) (r : Radicals K)
    (h5 : 5∣n) (h11 : 11∣n) (hu : r.u=L.disc) (hv : r.v=elevenRoot L r.i h11) (g : Aut K) :
    (r.bits g 0 && r.bits g 1 && r.bits g 2)=true ↔
      imaginarySign r.i r.hi g=1 ∧ Layer.cycloChar h5 (L.action g).slope=1 ∧
      Layer.cycloChar h11 (L.action g).slope=1 := by
  let a := Layer.cycloChar h5 (L.action g).slope
  let b := Layer.cycloChar h11 (L.action g).slope
  let I := imaginarySign r.i r.hi g
  have ei : I=1 ↔ g r.i=r.i := by
    change (if g r.i=r.i then (1:ℤˣ) else -1)=1 ↔ _
    by_cases h : g r.i=r.i <;> simp [h]
  have eu : g r.u=r.u ↔ a=1 := by
    apply fixes_iff g (x:=r.u) (r.reference_ne g 1)
    rw [hu]
    exact L.disc_slope h5 g
  have ev : g r.v=r.v ↔ (I.val*a*b)=1 := by
    apply fixes_iff g (x:=r.v) (r.reference_ne g 2)
    rw [hv]
    simpa only [signProduct,Int.cast_mul,mul_assoc] using eleven_slope_character L r.i r.hi h5 h11 g
  change (decide (g r.i=r.i) && decide (g r.u=r.u) && decide (g r.v=r.v))=true ↔ I=1 ∧ a=1 ∧ b=1
  simp only [Bool.and_eq_true,decide_eq_true_eq,←ei,eu,ev]
  constructor
  · rintro ⟨⟨hi,ha⟩,hb⟩
    exact ⟨hi,ha,by simpa [hi,ha] using hb⟩
  · rintro ⟨hi,ha,hb⟩
    exact ⟨⟨hi,ha⟩,by simp [hi,ha,hb]⟩

theorem positive_sign_mean {n : ℕ} [NeZero n] (h5 : 5∣n) (h11 : 11∣n) (w : Motion n → ℝ) :
    uniform (Motion n × ℤˣ) (fun q => if q.2=1 ∧ Layer.cycloChar h5 q.1.slope=1 ∧
      Layer.cycloChar h11 q.1.slope=1 then w q.1 else 0)=
    uniform (Motion n) (fun M => (1+slopeChar h5 M)*(1+slopeChar h11 M)*w M)/8 := by
  have signs : (univ : Finset ℤˣ)={1,-1} := by
    ext j
    simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using Int.units_eq_one_or j
  have two : Fintype.card ℤˣ=2 := by
    change (univ : Finset ℤˣ).card=2
    rw [signs]; decide
  have row (M : Motion n) : (∑ s : ℤˣ, if s=1 ∧ Layer.cycloChar h5 M.slope=1 ∧
      Layer.cycloChar h11 M.slope=1 then w M else 0)= (1+slopeChar h5 M)*(1+slopeChar h11 M)*w M/4 := by
    rw [signs,sum_insert (by decide : (1:ℤˣ)∉({-1}:Finset ℤˣ)),sum_singleton]
    have values (p : ℕ) [Fact p.Prime] (h : p∣n) :
        Layer.cycloChar h M.slope=1 ∨ Layer.cycloChar h M.slope= -1 := quadraticChar_dichotomy (unitAt h M.slope).ne_zero
    change _=((1+(Layer.cycloChar h5 M.slope:ℝ))*(1+(Layer.cycloChar h11 M.slope:ℝ))*w M)/4
    rcases values 5 h5 with a|a <;> rcases values 11 h11 with b|b <;> simp [a,b]
    ring
  change (∑ q : Motion n × ℤˣ, _)/(Fintype.card (Motion n × ℤˣ):ℝ)=((∑ M : Motion n, _)/(Fintype.card (Motion n):ℝ))/8
  rw [Fintype.sum_prod_type,Fintype.card_prod,two,Nat.cast_mul,Nat.cast_ofNat]
  simp_rw [row]
  rw [←sum_div]
  ring

#print axioms all_fixed_gate
#print axioms positive_sign_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
