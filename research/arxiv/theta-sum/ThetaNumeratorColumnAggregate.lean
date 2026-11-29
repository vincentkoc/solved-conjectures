import ThetaNumeratorSummableTail
import ThetaNumeratorColumnBlock
import ThetaNumeratorColumnTiling

/-! A single reciprocal column, restricted at any positive starting denominator. -/
namespace Arxiv.«2501.03234».ThetaNumeratorColumnAggregate
open Finset Real ThetaNumeratorSummableTail ThetaNumeratorColumnBlock ThetaReciprocalPrefixes
open ThetaShortReciprocalBlocks ThetaCotangentTriangle
noncomputable section

theorem split {t T : ℕ} (hT : 0<T) {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (f : ℕ → ℝ)
    (hs : ∀ i<t,|f i|≤2) (hl : ∀ i<t,|f i|≤A+B/(((i:ℝ)+1)*sqrt ((i:ℝ)+1))) :
    |∑ i∈range t,f i|≤2*T+A*t+2*B/sqrt T := by
  have hrt : 0<sqrt (T:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have small (n : ℕ) (hn : n≤t) : ∑ i∈range n,|f i|≤2*n := by
    calc _ ≤ ∑ _i∈range n,(2:ℝ) := sum_le_sum (fun i hi => hs i ((mem_range.mp hi).trans_le hn))
         _ = _ := by simp [mul_comm]
  apply (abs_sum_le_sum_abs ..).trans
  by_cases ht : T≤t
  · rw [←sum_range_add_sum_Ico _ ht]
    have late : ∑ i∈Ico T t,|f i| ≤ A*t+B*(2/sqrt T) := by
      calc _ ≤ ∑ i∈Ico T t,(A+B*(1/(((i:ℝ)+1)*sqrt ((i:ℝ)+1)))) := sum_le_sum
             (fun i hi => (hl i (mem_Ico.mp hi).2).trans_eq (by ring))
           _ = ((t-T:ℕ):ℝ)*A+B*(∑ i∈Ico T t,1/(((i:ℝ)+1)*sqrt ((i:ℝ)+1))) := by
             rw [sum_add_distrib,←mul_sum,sum_const,Nat.card_Ico,nsmul_eq_mul]
           _ ≤ _ := add_le_add
             ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le t T)) hA).trans_eq (mul_comm ..))
             (mul_le_mul_of_nonneg_left (tail hT) hB)
    exact (add_le_add (small T ht) late).trans_eq (by ring)
  · have h := small t le_rfl
    have h₀ : (t:ℝ)≤T := by exact_mod_cast (show t≤T by omega)
    have ha : 0≤A*t := by positivity
    have hb : 0≤2*B/sqrt T := by positivity
    linarith only [h,h₀,ha,hb]

def column (p : ℕ) [Fact p.Prime] (k lo : ℕ) := (∑ j∈Ico lo (p/2),weight p (2*j+1)*sgn p j k)/(p:ℝ)

theorem finite {p : ℕ} [Fact p.Prime] {K : ℝ} (hK : 1≤K) (hb : PrefixBound p K) (hp : p%2=1)
    {t T k lo : ℕ} (ht : 2≤t) (ht₂ : t≤p/2) (htp : p/2≤2^t) (hT : 0<T) (hk : k<p/2) (hlo : 0<lo) :
    |column p k lo|≤2*T+4+1024*((harmonic t:ℝ)+2)*K/sqrt T := by
  have hh : 0≤(harmonic t:ℝ) := by unfold harmonic;positivity
  have hc : column p k lo=∑ i∈range t,chunk p k lo i := by
    unfold column chunk
    rw [ThetaNumeratorColumnTiling.window _ hlo htp,sum_div]
  have ht' : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  rw [hc]
  apply (split hT (A:=4/t) (B:=512*((harmonic t:ℝ)+2)*K) (by positivity) (by positivity) _
    (fun i _ => trivial k lo i) (fun i _ => analytic hK hb hp ht ht₂ hk lo i)).trans_eq
  field_simp
  ring

#print axioms split
#print axioms finite
end
end Arxiv.«2501.03234».ThetaNumeratorColumnAggregate
