import Green51ReciprocalPowerOrbit

/-! # Uniform moment bound without a permutation condition on the exponent -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance
open scoped Classical BigOperators

namespace Green51ReciprocalPowers

theorem power_fibres {K : Type*} [Field K] [DecidableEq K] [Fintype K] {c : K}
    (nonzero : c≠0) {j : ℕ} (pos : 0<j) (b : K) :
    (univ.filter (fun u : K => c*u^j=b)).card ≤ j := by
  classical
  calc _ ≤ (nthRoots j (b/c)).toFinset.card := by
             apply card_le_card
             intro u hu
             rw [Multiset.mem_toFinset,mem_nthRoots pos]
             apply (eq_div_iff nonzero).mpr
             simpa only [mul_comm] using (mem_filter.mp hu).2
       _ ≤ (nthRoots j (b/c)).card := Multiset.toFinset_card_le _
       _ ≤ j := card_nthRoots _ _

theorem gcd_fibres {K : Type*} [Field K] [DecidableEq K] [Fintype K] {c : K}
    (nonzero : c≠0) {j : ℕ} (pos : 0<j) (b : K) :
    (univ.filter (fun u : K => c*u^j=b)).card ≤ j.gcd (Fintype.card K-1) := by
  classical
  let g := j.gcd (Fintype.card K-1)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pos
  by_cases empty : ∃ v : K,c*v^j=b
  · obtain ⟨v,hv⟩ := empty
    by_cases vz : v=0
    · have bz : b=0 := by simpa [vz,pos.ne'] using hv.symm
      calc _ ≤ ({0} : Finset K).card := by
                 apply card_le_card
                 intro u hu
                 have zz : c*u^j=0 := (mem_filter.mp hu).2.trans bz
                 exact mem_singleton.mpr (by simpa [nonzero,pos.ne'] using zz)
           _ = 1 := card_singleton _
           _ ≤ _ := gp
    · calc _ ≤ (univ.filter (fun u : K => (1:K)*u^g=1)).card := by
                 apply card_le_card_of_injOn (fun u : K => u/v)
                 · intro u hu
                   have uj := (mem_filter.mp hu).2
                   have hpow : u^j=v^j := mul_left_cancel₀ nonzero (uj.trans hv.symm)
                   have qpow : (u/v)^j=1 := by rw [div_pow,hpow,div_self (pow_ne_zero _ vz)]
                   have un : u≠0 := by intro uz; rw [uz,zero_pow pos.ne'] at hpow; exact pow_ne_zero _ vz hpow.symm
                   have qcard := FiniteField.pow_card_sub_one_eq_one (u/v) (div_ne_zero un vz)
                   exact mem_filter.mpr ⟨mem_univ _,by
                     rw [one_mul]
                     exact orderOf_dvd_iff_pow_eq_one.mp
                       (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr qpow) (orderOf_dvd_iff_pow_eq_one.mpr qcard))⟩
                 · intro u _ w _ eq
                   exact (div_left_inj' vz).mp eq
           _ ≤ _ := power_fibres one_ne_zero gp 1
  · have none : univ.filter (fun u : K => c*u^j=b)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact empty ⟨u,(mem_filter.mp hu).2⟩
    simp [none]

theorem bounded_pullback {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → B) (w : B → ℤ) (positive : ∀ b,0≤w b) (j : ℕ)
    (fibres : ∀ b,(univ.filter (fun a : A => p a=b)).card ≤ j) :
    (∑ a : A,w (p a)) ≤ (j:ℤ)*∑ b : B,w b := by
  classical
  calc _ = ∑ a : A,∑ b : B,if p a=b then w b else 0 := by simp
       _ = ∑ b : B,∑ a : A,if p a=b then w b else 0 := sum_comm
       _ ≤ ∑ b : B,(j:ℤ)*w b := by
             apply sum_le_sum
             intro b _
             rw [←sum_filter,sum_const, nsmul_eq_mul]
             exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibres b) (positive b)
       _ = _ := (mul_sum ..).symm

theorem moment_budget_of_fibres {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] {j : ℕ}
    (s t : ℕ) (c : K) (pos : 0<j)
    (fibres : ∀ b : K,(univ.filter (fun u : K => c*u^j=b)).card ≤ t) :
    ((Fintype.card K:ℤ)-1)*powerMoment j (s+1) c ≤
      (t:ℤ)*(Fintype.card K:ℤ)*(((2^(s+1)-1)*(j+1)+2^(s+1):ℕ):ℤ)*(Fintype.card K:ℤ)^(s+1) := by
  classical
  let T : Finset K := univ.erase 0
  let W (b : K) := powerMoment j (s+1) b
  have size : (T.card:ℤ)=(Fintype.card K:ℤ)-1 := by
    have eq : T.card+1=Fintype.card K := card_erase_add_one (mem_univ (0:K))
    have eq' : (T.card:ℤ)+1=(Fintype.card K:ℤ) := by exact_mod_cast eq
    omega
  have identity : ((Fintype.card K:ℤ)-1)*W c = ∑ u∈T,W (c*u^j) := by
    rw [←size]
    calc _ = ∑ _u∈T,W c := by simp [nsmul_eq_mul]
         _ = _ := sum_congr rfl (fun u hu => (moment_scale j (s+1) c u (mem_erase.mp hu).1).symm)
  have bounded := bounded_pullback (fun u : K => c*u^j) W (moment_nonnegative j s) t fibres
  rw [identity]
  refine ((sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => moment_nonnegative j s _)).trans bounded).trans ?_
  change (t:ℤ)*(∑ b : K,powerMoment j (s+1) b) ≤ _
  rw [sum_moments]
  have cap : (zeroes K j (s+1):ℤ) ≤ (((2^(s+1)-1)*(j+1)+2^(s+1):ℕ):ℤ)*(Fintype.card K:ℤ)^(s+1) := by
    exact_mod_cast power_zero_bound (K := K) j pos (s+1)
  calc _ ≤ (t:ℤ)*((Fintype.card K:ℤ)*((((2^(s+1)-1)*(j+1)+2^(s+1):ℕ):ℤ)*(Fintype.card K:ℤ)^(s+1))) := by gcongr
       _ = _ := by ring

theorem moment_budget {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] {j : ℕ}
    (pos : 0<j) (s : ℕ) {c : K} (nonzero : c≠0) :
    ((Fintype.card K:ℤ)-1)*powerMoment j (s+1) c ≤
      (j:ℤ)*(Fintype.card K:ℤ)*(((2^(s+1)-1)*(j+1)+2^(s+1):ℕ):ℤ)*(Fintype.card K:ℤ)^(s+1) :=
  moment_budget_of_fibres s j c pos (power_fibres nonzero pos)

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.power_fibres
#print axioms Green51ReciprocalPowers.gcd_fibres
#print axioms Green51ReciprocalPowers.bounded_pullback
#print axioms Green51ReciprocalPowers.moment_budget_of_fibres
#print axioms Green51ReciprocalPowers.moment_budget
