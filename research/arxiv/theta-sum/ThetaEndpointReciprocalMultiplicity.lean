import ThetaEndpointFrequencyCount
import ThetaEndpointReciprocalGain

/-! Many short multipliers attain the subpower excess for the actual prime-field inverse sum. -/
namespace Arxiv.«2501.03234».ThetaEndpointReciprocalMultiplicity
open Filter Finset Real ThetaSquarefreeEndpoint ThetaEndpointPrimeWindow ThetaEndpointReciprocalGain
open ThetaEndpointFrequencyCount ThetaEndpointReciprocalExamples ThetaAdditiveReciprocity ThetaReciprocalPrefixes
noncomputable section
open scoped Classical

def winners (p N D : ℕ) [Fact p.Prime] (T : ℝ) : Finset ℕ :=
  (Ico 1 D).filter (fun j => T<‖recipSum N ((j:ZMod p)/4)‖)

theorem primes (hL : TenthPowerOne) : ∀ᶠ a : ℕ in atTop,∃ p : ℕ,∃ hp : p.Prime,
    p%8=1 ∧ (length a)^2 < p ∧ 32*(log (length a:ℝ))^2 ≤ log p ∧ log p≤131072*(log (length a:ℝ))^2 ∧
    letI : Fact p.Prime := ⟨hp⟩
    let E := exp (log (length a:ℝ)/(32*log (log (length a:ℝ))))
    E/32≤(winners p (length a) (radius a) (E*radius a/32)).card := by
  filter_upwards [select_prime hL,products,gain,eventually_ge_atTop (6:ℕ)] with a hP hcard hg ha
  obtain ⟨p,hp,hclass,h8,hN,hl,hu⟩ := hP
  let : Fact p.Prime := ⟨hp⟩
  let D := radius a
  let N := length a
  let t := steps a
  let E := exp (log (N:ℝ)/(32*log (log N)))
  have hd : 0 < D := by unfold D radius side steps;positivity
  have hn : 0 < N := pow_pos hd _
  have hD : D ≤ N := Nat.le_self_pow (by decide : 2≠0) _
  have h64 : 64≤2^t := (show 64=2^6 by decide).le.trans (Nat.pow_le_pow_right (by decide) (ha.trans (Nat.lt_two_pow_self (n:=a)).le))
  have hA : 32≤2^t := by omega
  have H := ThetaEndpointFrequencyCount.count hd hclass hA hcard.1
  have ho := hp.odd_of_ne_two (by intro he;subst p;norm_num at h8)
  have HS : large p N D (((2^t:ℕ):ℝ)*D/16)⊆winners p N D (E*D/32) := by
    intro j hj
    obtain ⟨hj,Hj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_⟩
    have h := transfer (p:=p) ho hn hN ((mem_Ico.mp hj).2.le.trans hD)
    have hh := norm_sub_norm_le (horizontal p N (j:ℤ)) (recipSum N ((j:ZMod p)/4))
    rw [norm_sub_rev] at hh
    change ((2^t:ℕ):ℝ)*D/16<‖horizontal p N (j:ℤ)‖ at Hj
    change E≤(2:ℝ)^t at hg
    have ht : (64:ℝ)≤(2:ℝ)^t := by exact_mod_cast h64
    have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
    rw [Nat.cast_pow,Nat.cast_ofNat] at Hj
    nlinarith only [h,hh,Hj,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) D),
      mul_le_mul ht hd' (by norm_num) (by positivity)]
  refine ⟨p,hp,h8,hN,hl,hu,?_⟩
  change E/32≤(winners p N D (E*D/32)).card
  have hs : ((large p N D (((2^t:ℕ):ℝ)*D/16)).card:ℝ)≤(winners p N D (E*D/32)).card :=
    by exact_mod_cast card_le_card HS
  refine le_trans ?_ (H.trans hs)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right hg (by norm_num)

#print axioms primes
end
end Arxiv.«2501.03234».ThetaEndpointReciprocalMultiplicity
