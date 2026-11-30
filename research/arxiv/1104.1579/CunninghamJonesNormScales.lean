import CunninghamJonesDyadicNormRange
import CunninghamJonesParameterLacunarity

/-! Computable dyadic norm tests on intervals of Jones parameters. -/
namespace CunninghamChain.JonesParameterScales
open JonesParameterGap

def candidate (t : ℕ) : Prop :=
  3 ≤ t ∧ Odd t ∧ 3 * (((2^(t+3)+11)/3).sqrt)^2 = 2^(t+3)+11

instance (t : ℕ) : Decidable (candidate t) := by unfold candidate; infer_instance

theorem candidate_of_exceptional {t : ℕ} (e : exceptional t) : candidate t := by
  obtain ⟨lo,ot,j,hj,cp,red⟩ := e
  obtain ⟨u,_,eq⟩ := norm_of_reducible lo ot hj cp red
  refine ⟨lo,ot,?_⟩
  rw [←eq]
  simp [Nat.sqrt_eq, pow_two]

private theorem half_norm {t : ℕ} (ct : candidate t) :
    ∃ h v : ℕ, 3 ≤ h ∧ 2*h=t+3 ∧ 3*v^2=(2^h)^2+11 := by
  obtain ⟨lo,⟨k,rfl⟩,eq⟩ := ct
  refine ⟨k+2,((2^(2*k+1+3)+11)/3).sqrt,by omega,by omega,?_⟩
  simpa only [←pow_mul,show (k+2)*2=2*k+1+3 by omega] using eq

theorem candidate_gap {t u : ℕ} (ct : candidate t) (cu : candidate u) (lt : t<u) :
    2^((t+1)/2)<u+3 := by
  obtain ⟨h,v,h3,th,eh⟩ := half_norm ct
  obtain ⟨l,w,_,ul,el⟩ := half_norm cu
  have gap := JonesPellGap.norm_exponent_gap h3 (by omega : h<l) eh el
  rw [show (t+1)/2=h-1 by omega]; omega

def scale (k : ℕ) : ℕ := 2^(2^k)

theorem scale_mono : Monotone scale := fun _ _ le =>
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) le)

def suspect (k : ℕ) : Prop := ∃ t ∈ Finset.Ioc (scale k) (scale (k+5)), candidate t

instance (k : ℕ) : Decidable (suspect k) := by unfold suspect; infer_instance

private theorem elementary_exponent {k : ℕ} (hk : 6 ≤ k) : 2*k+8 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem scale_gap_bound {k : ℕ} (hk : 6 ≤ k) :
    scale (2*k+5)+3 ≤ 2^(scale k / 2) := by
  have big := elementary_exponent hk
  have h : 2 * 2^(2*k+6) ≤ scale k := by
    change _ ≤ 2^(2^k)
    rw [Nat.mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have step : 2*scale (2*k+5) ≤ 2^(scale k/2) := by
    unfold scale at h ⊢
    rw [Nat.mul_comm,←pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [show 2*k+6=(2*k+5)+1 by omega,pow_succ] at h
    have : 0 < 2^(2*k+5) := by positivity
    omega
  have low : 4 ≤ scale (2*k+5) := by
    calc
      4 = scale 1 := by decide
      _ ≤ _ := scale_mono (by omega)
  omega

/-- Inside one dyadic block of scale indices, all suspect indices are within four steps. -/
theorem separated_scales {k l : ℕ} (hk : 6 ≤ k) (sk : suspect k) (sl : suspect l)
    (apart : k+5 ≤ l) : 2*k < l := by
  obtain ⟨t,ht,ct⟩ := sk
  obtain ⟨u,hu,cu⟩ := sl
  obtain ⟨tlo,thi⟩ := Finset.mem_Ioc.mp ht
  obtain ⟨ulo,uhi⟩ := Finset.mem_Ioc.mp hu
  have gap := candidate_gap ct cu (lt_of_le_of_lt (thi.trans (scale_mono apart)) ulo)
  by_contra! small
  have ub := uhi.trans (scale_mono (Nat.add_le_add_right small 5))
  have v := scale_gap_bound hk
  have exp := Nat.pow_le_pow_right (n:=2) (by decide) (show scale k/2 ≤ (t+1)/2 by omega)
  omega

#print axioms candidate_of_exceptional
#print axioms candidate_gap
#print axioms scale_gap_bound
#print axioms separated_scales
end CunninghamChain.JonesParameterScales
