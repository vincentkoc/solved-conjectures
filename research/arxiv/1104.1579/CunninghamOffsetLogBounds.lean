import CunninghamLeastAdmissibleOffset

/-! Logarithmic cost of the transition band in the least admissible center. -/
namespace CunninghamChain.ShiftedDivisor
open Finset Real
open scoped Classical
noncomputable section

theorem conductor_mono : Monotone conductorPrimes := by
  intro x y le q mem
  obtain ⟨small,rest⟩ := conductor_spec.mp mem
  exact conductor_spec.mpr ⟨small.trans le,rest⟩

def conductorWeight (x : ℕ) : ℝ := ∑ q∈conductorPrimes x,log q

theorem center_log (x : ℕ) : log (centerProduct x)=log 2+conductorWeight x := by
  have nn (q : ℕ) (hq : q∈conductorPrimes x) : (q:ℝ)≠0 :=
    by exact_mod_cast (conductor_spec.mp hq).2.1.ne_zero
  simp only [centerProduct,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_prod,conductorWeight]
  rw [log_mul (by norm_num) (prod_ne_zero_iff.mpr nn),log_prod nn]

theorem weight_difference {x y : ℕ} (le : x≤y) :
    0≤conductorWeight y-conductorWeight x ∧
      conductorWeight y-conductorWeight x≤(y-x:ℕ)*log y := by
  have sub := conductor_mono le
  let T := conductorPrimes y \ conductorPrimes x
  have mem (q : ℕ) (hq : q∈T) : q∈Ioc x y := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hq
    obtain ⟨qy,r⟩ := conductor_spec.mp a
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun z => b (conductor_spec.mpr ⟨z,r⟩)),qy⟩
  have eq : conductorWeight y-conductorWeight x=∑ q∈T,log q := by
    exact (sum_sdiff_eq_sub sub).symm
  rw [eq]
  constructor
  · exact sum_nonneg fun q hq => log_nonneg (by exact_mod_cast (conductor_spec.mp (mem_sdiff.mp hq).1).2.1.one_le)
  · have inc : T.card≤y-x := by simpa using card_le_card (show T⊆Ioc x y from fun _ h => mem _ h)
    by_cases yp : 0<y
    · calc
        _ ≤ ∑ _q∈T,log y := sum_le_sum fun q hq => log_le_log
          (by exact_mod_cast (conductor_spec.mp (mem_sdiff.mp hq).1).2.1.pos)
          (by exact_mod_cast (mem_Ioc.mp (mem q hq)).2)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast inc) (log_nonneg (by exact_mod_cast yp))
    · have e : T=∅ := eq_empty_iff_forall_notMem.mpr fun q h => by have := mem_Ioc.mp (mem q h);omega
      simp [e,show y=0 by omega]

theorem log_offset_band {k : ℕ} (pos : 0<k) :
    0≤log (leastOffset k+2:ℕ)-log (centerProduct k) ∧
      log (leastOffset k+2:ℕ)-log (centerProduct k)≤(2*bandWidth k:ℕ)*log (bandEnd k) := by
  obtain ⟨_,div,hi⟩ := least_offset_bounds pos
  have lower := Nat.le_of_dvd (by omega : 0<leastOffset k+2) div
  have low := log_le_log (by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (center_two_le (k+1))))
    (by exact_mod_cast lower : (centerProduct (k+1):ℝ)≤(leastOffset k+2:ℕ))
  have high := log_le_log (by positivity : (0:ℝ)<(leastOffset k+2:ℕ)) (by exact_mod_cast hi : ((leastOffset k+2:ℕ):ℝ)≤centerProduct (bandEnd k))
  have small := (weight_difference (Nat.le_succ k)).1
  have big := (weight_difference (show k≤bandEnd k by unfold bandEnd;omega)).2
  have gap : bandEnd k-k=2*bandWidth k := by unfold bandEnd;omega
  rw [gap] at big
  rw [center_log] at low high ⊢
  constructor <;> linarith

#print axioms log_offset_band
end
end CunninghamChain.ShiftedDivisor
