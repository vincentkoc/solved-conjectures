import FiroozbakhtInversionLocalization
import FiroozbakhtMaximalSecants

/-! Count both endpoints of all exceptional pairs meeting a dyadic interval. -/

open Finset Filter Real
namespace Firoozbakht.GlobalInversions

def Exceptional (ε : ℝ) (i : ℕ) : Prop :=
  (∃ j, i < j ∧ Steep ε i j) ∨ ∃ j, j < i ∧ Steep ε j i

private theorem slope_lower {N i : ℕ} (np : 0 < N) (low : N≤2*i) (high : i≤2*N) :
    log N/(6*N) ≤ score i := by
  have p := Nat.add_two_le_nth_prime i
  have pn := (Nat.prime_nth_prime i).two_le
  have cap : N ≤ (primeAt i)^2 := by dsimp [primeAt]; nlinarith
  have l := log_le_log (by exact_mod_cast np) (show (N:ℝ) ≤ (primeAt i:ℝ)^2 by exact_mod_cast cap)
  rw [log_pow] at l
  have ip : (0:ℝ) < i+1 := by positivity
  have np' : (0:ℝ) < N := by exact_mod_cast np
  have le : i+1 ≤ 3*N := by omega
  have le' : (i:ℝ)+1 ≤ 3*N := by exact_mod_cast le
  have wi := weight_pos i
  change log (N:ℝ) ≤ (2:ℝ)*weight i at l
  unfold score
  apply (div_le_div_iff₀ (by positivity) ip).mpr
  linarith only [mul_le_mul_of_nonneg_right l ip.le,mul_le_mul_of_nonneg_left le' (by positivity : 0≤2*weight i)]

/-- The same O(N/log N) estimate counts every index having a bad comparison at any distance. -/
theorem dyadic_bound {ε : ℝ} (ep : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ E : Finset ℕ, E ⊆ Ico N (2*N) → (∀ x ∈ E, Exceptional ε x) →
    ε*log N*E.card ≤ (48*log 64)*N := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.mp (localization ep)
  filter_upwards [local_variation,eventually_ge_atTop (max K 2)] with N var hn E inside bad
  let w := ε*(log N/(6*N))
  have np : 0<N := by omega
  have ln : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have wp : 0≤w := by dsimp [w]; positivity
  let F := E.filter fun i => ∃ j, i < j ∧ Steep ε i j
  let R := E.filter fun j => ∃ i, i < j ∧ Steep ε i j
  have cover : E ⊆ F∪R := fun x hx => (bad x hx).elim
    (fun a => mem_union_left _ (mem_filter.mpr ⟨hx,a⟩))
    (fun b => mem_union_right _ (mem_filter.mpr ⟨hx,b⟩))
  have boundary : N/2 ≤ 4*N := by omega
  have left := forward_count weight weight_mono wp F (a:=N/2) (b:=4*N) boundary
    (fun i hi => by have := (mem_Ico.mp (inside (mem_filter.mp hi).1)).1; omega) (by
      intro i hi
      obtain ⟨mem,j,lt,steep⟩ := mem_filter.mp hi
      obtain ⟨low,high⟩ := mem_Ico.mp (inside mem)
      have cap := hK j (by omega) i steep
      have slope := mul_le_mul_of_nonneg_left (slope_lower np (by omega : N≤2*i)
        (by omega : i≤2*N)) ep.le
      have pos : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast lt.le)
      exact ⟨j,lt,by omega,(mul_le_mul_of_nonneg_right slope pos).trans steep⟩)
  have right := backward_count weight weight_mono wp R (a:=N/2) (b:=4*N) boundary
    (fun j hj => by have := (mem_Ico.mp (inside (mem_filter.mp hj).1)).2; omega) (by
      intro j hj
      obtain ⟨mem,i,lt,steep⟩ := mem_filter.mp hj
      obtain ⟨low,high⟩ := mem_Ico.mp (inside mem)
      have cap := hK j (by omega) i steep
      have slope := mul_le_mul_of_nonneg_left (slope_lower np (by omega : N≤2*i)
        (by omega : i≤2*N)) ep.le
      have pos : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast lt.le)
      exact ⟨i,by omega,lt,(mul_le_mul_of_nonneg_right slope pos).trans steep⟩)
  have both : E.card ≤ F.card+R.card := (card_le_card cover).trans (card_union_le ..)
  have total : w*E.card ≤ 8*log 64 := by
    have bc : (E.card:ℝ) ≤ F.card+R.card := by exact_mod_cast both
    linarith only [left,right,var,mul_le_mul_of_nonneg_left bc wp]
  have nr : (0:ℝ)<N := by exact_mod_cast np
  have total' : ε*log N*E.card/(6*N) ≤ 8*log 64 := by
    convert total using 1
    dsimp [w]
    ring
  linarith only [(div_le_iff₀ (by positivity)).mp total']

#print axioms Firoozbakht.GlobalInversions.dyadic_bound
end Firoozbakht.GlobalInversions
