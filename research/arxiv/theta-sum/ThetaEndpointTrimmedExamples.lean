import ThetaEndpointFirstMoment
import ThetaHorizontalArcAverage
import ThetaHorizontalTrimmedWave
import ThetaEndpointReciprocalGain

/-! The super-square-root endpoint examples survive deletion around simple rational directions. -/
namespace Arxiv.«2501.03234».ThetaEndpointTrimmedExamples
open Finset Filter Real ThetaSquarefreeEndpoint ThetaEndpointPrimeWindow ThetaPrimorialPrimeRows
open ThetaShortDivisorEuler ThetaHorizontalRationalArcs ThetaHorizontalTrimmedWave ThetaAdditiveReciprocity
noncomputable section

theorem detect {p n D A Q H : ℕ} (hD : 0 < D) (hclass : p ≡ 1 [MOD modulus n (D^2)])
    (hc : ∀ d∈Icc 1 (D^2),p.Coprime (4*d)) (ha : 16 ≤ A)
    (hcount : A*D≤(divisorsTo n (D^2)).card) (hcost : 64*Q*(2*H+2) ≤ A) :
    ∃ j∈Ico 1 D,(A:ℝ)*D/64<‖retained p (D^2) j Q H‖ := by
  let N := D^2
  let J := Ico 1 D
  let T := (A:ℝ)*D/64
  by_contra! h
  have point (j : ℕ) (hj : j∈J) : ‖horizontal p N (j:ℤ)‖ ≤ T+(flagged p j N Q H).card := by
    have herr := error (p:=p) (j:=j) (Q:=Q) (H:=H) (le_refl N)
    have hh := norm_sub_norm_le (horizontal p N (j:ℤ)) (retained p N j Q H)
    have hjv : ‖retained p N j Q H‖≤T := h j hj
    linarith only [herr,hh,hjv]
  have hfirst := ThetaEndpointFirstMoment.lower hD hclass ha hcount
  have hsum := sum_le_sum point
  change ThetaEndpointFirstMoment.total p (D^2) D≤_ at hsum
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hcard : J.card ≤ D := by dsimp [J];rw [Nat.card_Ico];omega
  have hT := mul_le_mul_of_nonneg_right (show (J.card:ℝ) ≤ D by exact_mod_cast hcard) (show 0 ≤ T by dsimp [T];positivity)
  have he := ThetaHorizontalArcAverage.total (M:=D) (Q:=Q) (H:=H) hc
  have hflag : (∑ j∈J,((flagged p j N Q H).card:ℝ))≤(Q:ℝ)*D^2+(D:ℝ)^2*(Q*(2*H+1)) := by exact_mod_cast he
  have ha' : 0<(A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hd' : 0<(D:ℝ) := by exact_mod_cast hD
  have hc' : 64*(Q:ℝ)*(2*H+2) ≤ A := by exact_mod_cast hcost
  have hnum := mul_le_mul_of_nonneg_right hc' (sq_nonneg (D:ℝ))
  dsimp only [T] at hsum hT
  nlinarith only [hfirst,hsum,hT,hflag,hnum,mul_pos ha' (sq_pos_of_pos hd')]

def survives (a p : ℕ) : Prop :=
  let E := exp (log (length a:ℝ)/(32*log (log (length a:ℝ))))
  ∀ Q H : ℕ,64*(Q:ℝ)*(2*H+2) ≤ E → ∃ j∈Ico 1 (radius a),
    E*radius a/64<‖retained p (length a) j Q H‖

theorem all_primes : ∀ᶠ a : ℕ in atTop,∀ p : ℕ,p.Prime →
    p ≡ 1 [MOD modulus (carrier a) (length a)] →
    p%8=1 ∧ (length a)^2<p ∧ survives a p := by
  filter_upwards [products,ThetaEndpointReciprocalGain.gain,eventually_ge_atTop (5:ℕ)] with a hs hg ha
  intro p hp hclass
  obtain ⟨h8,hN⟩ := congruence hp hclass
  let D := radius a
  let N := length a
  let t := steps a
  let E := exp (log (N:ℝ)/(32*log (log N)))
  have hd : 0 < D := by unfold D radius side steps;positivity
  have hN' := (Nat.le_self_pow (by decide : 2≠0) N).trans_lt hN
  have ho := hp.odd_of_ne_two (by intro e;subst p;norm_num at h8)
  have hc (d : ℕ) (hd : d∈Icc 1 N) : p.Coprime (4*d) := by
    have hfour : p.Coprime 4 := ho.coprime_two_right.mul_right ho.coprime_two_right
    exact hfour.mul_right (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans_lt hN')))
  have h32 : 32≤2^t := (show 32=2^5 by decide).le.trans (Nat.pow_le_pow_right (by decide) (ha.trans (Nat.lt_two_pow_self (n:=a)).le))
  refine ⟨h8,hN,?_⟩
  change ∀ Q H : ℕ,64*(Q:ℝ)*(2*H+2)≤E → ∃ j∈Ico 1 D,E*D/64<‖retained p N j Q H‖
  intro Q H hcost
  change E≤(2:ℝ)^t at hg
  have hc' : 64*Q*(2*H+2)≤2^t := by exact_mod_cast hcost.trans hg
  obtain ⟨j,hj,H⟩ := detect hd hclass hc (by omega : 16≤2^t) hs.1 hc'
  refine ⟨j,hj,lt_of_le_of_lt ?_ H⟩
  push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)) (by norm_num)

theorem primes (hL : TenthPowerOne) : ∀ᶠ a : ℕ in atTop,∃ p : ℕ,p.Prime ∧ p%8=1 ∧
    (length a)^2 < p ∧ 32*(log (length a:ℝ))^2 ≤ log p ∧ log p≤131072*(log (length a:ℝ))^2 ∧
    let E := exp (log (length a:ℝ)/(32*log (log (length a:ℝ))))
    ∀ Q H : ℕ,64*(Q:ℝ)*(2*H+2) ≤ E → ∃ j∈Ico 1 (radius a),
      E*radius a/64<‖retained p (length a) j Q H‖ := by
  filter_upwards [select_prime hL,all_primes] with a hP hall
  obtain ⟨p,hp,hclass,h8,hN,hl,hu⟩ := hP
  exact ⟨p,hp,h8,hN,hl,hu,(hall p hp hclass).2.2⟩

#print axioms detect
#print axioms all_primes
#print axioms primes
end
end Arxiv.«2501.03234».ThetaEndpointTrimmedExamples
