import Green33DilatedEnergyBudget
import Green33DilatedResidueBudget

/-! The remaining residue class has a spike in the number of labeled
dilated sums, even while almost all its counts can equal two. -/
namespace Green33DilatedProfile
open Finset Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- In the singular size class the total absolute deviation from two
is bounded by the sparse Frobenius exceptional set and the squared deficit. -/
theorem spike_variation (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (size:D.card%3=1) :
    (∑ z:G,|(dilated D z:ℝ)-2|)≤(H:ℝ)+4*D.card*(H+6) := by
  let f:=dilated D
  let bad (z:G):Prop:=(f z:ZMod 3)≠2*(D.card:ZMod 3)
  have many:=residue_budget D c full stable H bd
  have mag:(∑ z:G,(f z:ℝ))=(D.card:ℝ)^2:=by exact_mod_cast dilated_mass D
  have lim:(D.card:ℝ)^2≤2*(Fintype.card G)+H:=by exact_mod_cast bd
  have cls:(D.card:ZMod 3)=1:=by apply ZMod.val_injective;simpa only [ZMod.val_natCast,show (1:ZMod 3).val=1 by decide] using size
  have variation:∑ z:G,|(f z:ℝ)-2|≤(H:ℝ)+4*D.card*(H+6):=by
    have point (z:G):|(f z:ℝ)-2|≤(f z:ℝ)-2+(if bad z then 4 else 0):=by
      by_cases lo:f z<2
      · have wrong:bad z:=by
          dsimp [bad];rw [cls,mul_one]
          intro eq
          have val:=congrArg ZMod.val eq
          simp only [ZMod.val_natCast,show (2:ZMod 3).val=2 by decide] at val
          omega
        rw [if_pos wrong,abs_of_nonpos (by exact_mod_cast (show (f z:ℤ)-2≤0 by omega))]
        have pos:(0:ℝ)≤f z:=Nat.cast_nonneg _
        linarith
      rw [abs_of_nonneg (by exact_mod_cast (show 0≤(f z:ℤ)-2 by omega))]
      split_ifs <;> linarith
    have total:=sum_le_sum (s:=univ) (fun z _=>point z)
    have value:(∑ z:G,if bad z then (4:ℝ) else 0)=4*((univ.filter bad).card:ℝ):=by rw [←sum_filter];simp [mul_comm]
    have mb:((univ.filter bad).card:ℝ)≤(D.card:ℝ)*(H+6):=by
      have same:(univ.filter bad).card≤D.card*(H+6):=many
      exact_mod_cast same
    rw [sum_add_distrib,sum_sub_distrib,mag,value] at total
    simp only [sum_const,card_univ,nsmul_eq_mul] at total
    linarith
  exact variation

theorem spike_certificate (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H T M:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T)
    (size:D.card%3=1) (cap:∀ z,dilated D z≤M) :
    let k:ℝ:=D.card
    let q:ℝ:=Fintype.card G
    let error:ℝ:=H+4*k*(H+6)
    ((univ.filter (fun z:G=>dilated D z≠2)).card:ℝ)≤error ∧
      2*q≤H+T*k*(3*((H:ℝ)+4)+5)+(M+2)*error := by
  dsimp only
  let f:=dilated D
  have mag:(∑ z:G,(f z:ℝ))=(D.card:ℝ)^2:=by exact_mod_cast dilated_mass D
  have lim:(D.card:ℝ)^2≤2*(Fintype.card G)+H:=by exact_mod_cast bd
  have variation:=spike_variation D c stable full H bd size
  change (∑ z:G,|(f z:ℝ)-2|)≤(H:ℝ)+4*D.card*(H+6) at variation
  constructor
  · apply le_trans _ variation
    have compare (z:G): (if f z≠2 then (1:ℝ) else 0)≤|(f z:ℝ)-2|:=by
      by_cases h:f z=2
      · simp [h]
      rw [if_pos h]
      have v:(1:ℤ)≤|(f z:ℤ)-2|:=Int.one_le_abs (by omega)
      exact_mod_cast v
    have result:=sum_le_sum (s:=univ) (fun z _=>compare z)
    rw [←sum_filter] at result
    simpa [f] using result
  have energy:=energy_budget D c stable full H T bd fiber
  have lo:= (abs_le.mp energy).1
  have centered:(∑ z:G,((f z:ℝ)-2)^2)=(∑ z:G,(f z:ℝ)^2)-4*(D.card:ℝ)^2+4*(Fintype.card G):=by
    have exp (x:ℝ):(x-2)^2=x^2-4*x+4:=by ring
    simp only [exp,sum_add_distrib,sum_sub_distrib,←mul_sum,mag,sum_const,card_univ,nsmul_eq_mul];ring
  have upper: (∑ z:G,((f z:ℝ)-2)^2)≤((M:ℝ)+2)*((H:ℝ)+4*D.card*(H+6)):=by
    calc
      _≤∑ z:G,((M:ℝ)+2)*|(f z:ℝ)-2|:=by
        apply sum_le_sum;intro z _
        have x:(f z:ℝ)≤M:=by exact_mod_cast cap z
        have ab:|(f z:ℝ)-2|≤M+2:=by
          apply abs_le.mpr;constructor <;> linarith only [x,Nat.cast_nonneg (α:=ℝ) (f z),Nat.cast_nonneg (α:=ℝ) M]
        rw [←sq_abs,pow_two]
        exact mul_le_mul_of_nonneg_right ab (abs_nonneg _)
      _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left variation (by positivity)
  rw [centered] at upper
  change _≤(∑ z:G,(f z:ℝ)^2)-3*(D.card:ℝ)^2 at lo
  linarith only [lo,upper,lim]
#print axioms spike_variation
#print axioms spike_certificate
end Green33DilatedProfile
