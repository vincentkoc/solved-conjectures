import Green33CollisionDifferenceBudget

/-! Refine the shifted correlation by summing the positive surplus over a
whole doubling fibre before charging the collision at the origin. -/
namespace Green33QuadraticDeficit
open Finset Green33Multiplicity Green33CoreSpectrum Green33ReflectionRigidity Green33TailEnergy
open Green33DilatedProfile
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem all_shift_correlation (D:Finset G) (c v:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H T:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T) :
    |(∑ z:G,(dilated D (z+v):ℝ)*dilated D z)-(2*(D.card:ℝ)^2+(if v=0 then (D.card:ℝ)^2 else 0))|≤
      ((D.card:ℝ)+H+4)*(5*T+2*((H:ℝ)+4)) := by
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
  have shape (h:G):r h=2+(if h=0 then k else 0)-d (c+h)+e (c+h):=by
    simp only [r,d,e,k,signedError,shifted_diff D c stable,add_eq_left]
    ring
  have err:∑ z:G,|e z|≤L:=by
    have norm:=error_norm D c stable
    simp [full] at norm
    have cap:(D.card:ℝ)^2≤2*Fintype.card G+H:=by exact_mod_cast bd
    dsimp only [e,L];linarith
  have r_mass_nat:(∑ h:G,diffReps D h)=D.card^2:=by
    unfold diffReps
    simpa [pow_two] using
      sum_card_fiberwise_eq_card_filter (D×ˢD) univ (fun x:G×G=>x.1-x.2)
  have r_mass:(∑ h:G,r h)=k^2:=by dsimp [r,k];exact_mod_cast r_mass_nat
  have d_mass_nat:(∑ z:G,diagonalReps D z)=D.card:=by
    simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun x:G=>x+x)
  have d_mass:(∑ z:G,d z)=k:=by dsimp [d,k];exact_mod_cast d_mass_nat
  have cap_d (z:G):d z≤T:=by
    dsimp only [d,diagonalReps]
    exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ D))).trans (fiber z)
  have pulled:=pull_weight T fiber (c+v) d d0
  rw [d_mass] at pulled
  have pulled_e:∑ h:G,|e (u h)|≤T*L:=(pull_weight T fiber (c+v) (fun z=>|e z|) (fun _=>abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _))
  have js:J.card≤T:=(card_le_card (show J⊆univ.filter (fun h:G=>h+h= -v) from
    fun h hh=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.1⟩)).trans (fiber (-v))
  obtain ⟨sm,roof⟩:=surplus_budget D c stable full H bd
  let η:=surplus D c
  have mass:(∑ h:G,η h)≤L:=sm
  have hull (h:G):r h≤2+η h+(if h=0 then k else 0):=roof h
  have sj:(∑ h:G,if h∈J then r h*k else 0)≤(2*T+L)*k:=by
    rw [←sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,←sum_mul]
    apply mul_le_mul_of_nonneg_right _ rk
    have sub:(∑ h∈J,η h)≤∑ h:G,η h:=sum_le_univ_sum_of_nonneg (fun h=>abs_nonneg _)
    have h:=sum_le_sum (s:=J) (fun t ht=>show r t≤2+η t by
      simpa only [if_neg (mem_filter.mp ht).2.2,add_zero] using hull t)
    have size:(J.card:ℝ)≤T:=by exact_mod_cast js
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    linarith only [h,sub,mass,size]
  have weighted (w:G→ℝ) (M N:ℝ) (pos:∀ z,0≤w z) (cap:∀ z,w z≤M)
      (tot:(∑ h:G,w (u h))≤N):
      (∑ h:G,r h*w (u h))≤2*N+(L+k)*M:=by
    have nn:0≤M:=(pos 0).trans (cap 0)
    have pt (h:G):r h*w (u h)≤2*w (u h)+η h*M+(if h=0 then k*M else 0):=by
      have a:=mul_le_mul_of_nonneg_right (hull h) (pos (u h))
      have b:=mul_le_mul_of_nonneg_left (cap (u h)) (show 0≤η h from abs_nonneg _)
      have d:=mul_le_mul_of_nonneg_left (cap (u h)) rk
      split_ifs at * <;> nlinarith only [a,b,d]
    have sum:=sum_le_sum (s:=univ) (fun h _=>pt h)
    simp only [sum_add_distrib,←mul_sum,←sum_mul,sum_ite_eq',mem_univ,if_true] at sum
    nlinarith only [sum,tot,mul_le_mul_of_nonneg_right mass nn]
  have sd:=weighted d T (T*k) d0 cap_d pulled
  have se:=weighted (fun z=>|e z|) L (T*L) (fun _=>abs_nonneg _)
    (fun z=>(single_le_sum (fun h _=>abs_nonneg (e h)) (mem_univ z)).trans err) pulled_e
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
  change |(∑ z:G,(dilated D (z+v):ℝ)*dilated D z)-(2*k^2+(if v=0 then k^2 else 0))|≤
    (k+H+4)*(5*T+2*L)
  rw [show k+H+4=k+L by dsimp only [L];ring,central]
  calc
    _≤∑ h:G,|t h|:=abs_sum_le_sum_abs _ _
    _≤_:= (sum_le_sum (fun h _=>peak h)).trans (by
      rw [sum_add_distrib,sum_add_distrib]
      nlinarith only [sj,sd,se,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) l0,sq_nonneg L])

#print axioms all_shift_correlation
end Green33QuadraticDeficit
