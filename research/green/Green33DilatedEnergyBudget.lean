import Green33DilatedErrorWeights

/-! In a bounded squared-deficit window the labeled dilated counts have
a second moment close to three times the square of the set size. -/
namespace Green33DilatedProfile
open Finset Green33Multiplicity Green33CoreSpectrum Green33ReflectionRigidity Green33TailEnergy
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem correlation_budget (D:Finset G) (c v:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H T:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T) :
    |(∑ z:G,(dilated D (z+v):ℝ)*dilated D z)-(2*(D.card:ℝ)^2+(if v=0 then (D.card:ℝ)^2 else 0))|≤T*(D.card:ℝ)*(3*(H+4)+5) := by
  let k:ℝ:=D.card
  let L:ℝ:=H+4
  let r (h:G):ℝ:=diffReps D h
  let d (z:G):ℝ:=diagonalReps D z
  let e (z:G):ℝ:=signedError D c z
  let u (h:G):=(c+v)+(h+h)
  let J:Finset G:=univ.filter (fun h:G=>h+h= -v ∧ h≠0)
  have rk:0≤k:=by dsimp [k];positivity
  have l0:0≤L:=by dsimp [L];positivity
  have r0 (h:G):0≤r h:=by dsimp [r];positivity
  have d0 (z:G):0≤d z:=by dsimp [d];positivity
  have rz:r 0=k:=by simp only [r,k,diffReps,sub_eq_zero,←diag_eq_filter,diag_card]
  have rc (h:G):r h≤k:=by dsimp only [r,k];exact_mod_cast (Green33AsymmetricGap.finish_card D h ▸ card_filter_le D _)
  have shape (h:G):r h=2+(if h=0 then k else 0)-d (c+h)+e (c+h):=by
    simp only [r,d,e,k,signedError,shifted_diff D c stable,add_eq_left]
    ring
  have err:∑ z:G,|e z|≤L:=by
    have norm:=error_norm D c stable
    simp [full] at norm
    have cap:(D.card:ℝ)^2≤2*Fintype.card G+H:=by exact_mod_cast bd
    dsimp only [e,L];linarith
  have normal (h:G) (ne:h≠0):r h≤L+2:=by
    have site:|e (c+h)|≤L:=(single_le_sum (fun z _=>abs_nonneg (e z)) (mem_univ (c+h))).trans err
    rw [shape h,if_neg ne]
    linarith only [le_abs_self (e (c+h)),d0 (c+h),site]
  have r_mass_nat:(∑ h:G,diffReps D h)=D.card^2:=by
    unfold diffReps
    simpa [pow_two] using
      sum_card_fiberwise_eq_card_filter (D×ˢD) univ (fun x:G×G=>x.1-x.2)
  have r_mass:(∑ h:G,r h)=k^2:=by dsimp [r,k];exact_mod_cast r_mass_nat
  have d_mass_nat:(∑ z:G,diagonalReps D z)=D.card:=by
    simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun x:G=>x+x)
  have d_mass:(∑ z:G,d z)=k:=by dsimp [d,k];exact_mod_cast d_mass_nat
  have cap_d:d (c+v)≤T:=by
    dsimp only [d,diagonalReps]
    exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ D))).trans (fiber (c+v))
  have pulled:=pull_weight T fiber (c+v) d d0
  rw [d_mass] at pulled
  have pulled_e:∑ h:G,|e (u h)|≤T*L:=(pull_weight T fiber (c+v) (fun z=>|e z|) (fun _=>abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _))
  have js:J.card≤T:=(card_le_card (show J⊆univ.filter (fun h:G=>h+h= -v) from
    fun h hh=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.1⟩)).trans (fiber (-v))
  have sj:(∑ h:G,if h∈J then r h*k else 0)≤(T:ℝ)*(L+2)*k:=calc
    _=∑ h∈J,r h*k:=by rw [←sum_filter];simp
    _≤∑ _h∈J,(L+2)*k:=sum_le_sum (fun h hh=>mul_le_mul_of_nonneg_right (normal _ (mem_filter.mp hh).2.2) rk)
    _≤_:=by
      simp only [sum_const,nsmul_eq_mul]
      have cast:(J.card:ℝ)≤T:=by exact_mod_cast js
      exact (mul_le_mul_of_nonneg_right cast (mul_nonneg (by linarith) rk)).trans_eq (by ring)
  have sd:∑ h:G,r h*d (u h)≤k*T+(L+2)*(T*k):=by
    calc
      _≤∑ h:G,((if h=0 then k*T else 0)+(L+2)*d (u h)):=by
        apply sum_le_sum;intro h _
        by_cases hz:h=0
        · subst h
          simp only [rz,u,add_zero,if_true]
          exact (mul_le_mul_of_nonneg_left cap_d rk).trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (d0 _)))
        rw [if_neg hz,zero_add]
        exact mul_le_mul_of_nonneg_right (normal h hz) (d0 _)
      _≤_:=by
        simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,←mul_sum]
        exact add_le_add_right (mul_le_mul_of_nonneg_left pulled (by linarith)) _
  have se:∑ h:G,r h*|e (u h)|≤k*(T*L):=calc
    _≤∑ h:G,k*|e (u h)|:=sum_le_sum (fun h _=>mul_le_mul_of_nonneg_right (rc h) (abs_nonneg _))
    _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left pulled_e rk
  have identity:(∑ z:G,(dilated D (z+v):ℝ)*dilated D z)=∑ h:G,r h*r (h+h+v):=by
    dsimp only [r];exact_mod_cast dilated_correlation D v
  let t (h:G):= (if h∈J then r h*k else 0)-r h*d (u h)+r h*e (u h)
  have delta (h:G): r h*r (h+h+v)=2*r h+(if h=0 then (if v=0 then k^2 else 0) else 0)+t h:=by
    rw [shape (h+h+v),show c+(h+h+v)=u h by dsimp [u];abel]
    dsimp only [t,J]
    by_cases h0:h=0
    · subst h;by_cases zero:v=0 <;> simp [rz,zero] <;> ring
    by_cases hh:h+h= -v
    · have sum:h+h+v=0:=by rw [hh];simp
      simp [hh,h0,sum];ring
    · have sum:h+h+v≠0:=by intro e;apply hh;exact eq_neg_of_add_eq_zero_left e
      simp [hh,h0,sum];ring
  have central:(∑ z:G,(dilated D (z+v):ℝ)*dilated D z)-(2*k^2+(if v=0 then k^2 else 0))=∑ h:G,t h:=by
    rw [identity]
    simp_rw [delta]
    simp only [sum_add_distrib,←mul_sum,r_mass,sum_ite_eq',mem_univ,if_true]
    ring
  have peak (h:G):|t h|≤(if h∈J then r h*k else 0)+r h*d (u h)+r h*|e (u h)|:=by
    dsimp only [t]
    have n:0≤(if h∈J then r h*k else 0):=by positivity
    calc
      _≤|(if h∈J then r h*k else 0)-r h*d (u h)|+|r h*e (u h)|:=abs_add_le _ _
      _≤_:=by
        have b:=abs_sub_le (if h∈J then r h*k else 0) 0 (r h*d (u h))
        rw [sub_zero,zero_sub,abs_neg] at b
        rw [abs_of_nonneg n,abs_of_nonneg (mul_nonneg (r0 h) (d0 _))] at b
        rw [abs_mul,abs_of_nonneg (r0 h)]
        linarith
  change |(∑ z:G,(dilated D (z+v):ℝ)*dilated D z)-(2*k^2+(if v=0 then k^2 else 0))|≤T*k*(3*L+5)
  rw [central]
  calc
    _≤∑ h:G,|t h|:=abs_sum_le_sum_abs _ _
    _≤_:= (sum_le_sum (fun h _=>peak h)).trans (by
      rw [sum_add_distrib,sum_add_distrib]
      nlinarith only [sj,sd,se])
theorem energy_budget (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H T:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T) :
    |(∑ z:G,(dilated D z:ℝ)^2)-3*(D.card:ℝ)^2|≤T*(D.card:ℝ)*(3*(H+4)+5) := by
  simpa only [add_zero,if_true,←sq,show ∀ x:ℝ,2*x^2+x^2=3*x^2 by intro x;ring] using
    correlation_budget D c 0 stable full H T bd fiber

#print axioms correlation_budget
#print axioms energy_budget
end Green33DilatedProfile
