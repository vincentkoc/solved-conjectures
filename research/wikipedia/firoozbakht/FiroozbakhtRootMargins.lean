import FormalConjectures.Wikipedia.Firoozbakht
import FiroozbakhtDyadicExceptions
import FiroozbakhtDyadicSummation

/-! All-partner separation for the original sequence of prime roots. -/

open Finset Filter Real
open scoped Topology
namespace Firoozbakht.GlobalInversions

/-- The required log separation holds for every chord touching the specified rank. -/
def Margin (ε : ℝ) (x : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → (x = i ∨ x = j) →
    (1-ε)*((j:ℝ)-i)*log (firoozbakhtSeq i) <
      (j+1)*(log (firoozbakhtSeq i)-log (firoozbakhtSeq j))

/-- Strict comparison with every earlier and every later prime root. -/
def Ordered (x : ℕ) : Prop :=
  (∀ i < x, firoozbakhtSeq x < firoozbakhtSeq i) ∧
    ∀ j > x, firoozbakhtSeq j < firoozbakhtSeq x

private theorem prime_predicate : (Prime : ℕ → Prop) = Nat.Prime :=
  funext fun _ => propext Nat.prime_iff.symm

private theorem root_pos (i : ℕ) : 0 < firoozbakhtSeq i := by
  rw [firoozbakhtSeq,prime_predicate]
  exact rpow_pos_of_pos (by exact_mod_cast (Nat.prime_nth_prime i).pos) _

private theorem log_root (i : ℕ) : log (firoozbakhtSeq i) = score i := by
  unfold firoozbakhtSeq score weight primeAt
  rw [prime_predicate,log_rpow (by exact_mod_cast (Nat.prime_nth_prime i).pos)]
  ring

private theorem score_weight (i : ℕ) : ((i:ℝ)+1)*score i = weight i := by
  unfold score
  field_simp

private theorem chord {ε : ℝ} {i j : ℕ} :
    ((1-ε)*((j:ℝ)-i)*log (firoozbakhtSeq i) <
      (j+1)*(log (firoozbakhtSeq i)-log (firoozbakhtSeq j))) ↔ ¬Steep ε i j := by
  rw [log_root,log_root,Steep,not_le]
  constructor <;> intro h <;> linarith only [h,score_weight i,score_weight j]

theorem margin_iff (ε : ℝ) (x : ℕ) : Margin ε x ↔ ¬ Exceptional ε x := by
  constructor
  · intro h bad
    rcases bad with ⟨j,lt,hj⟩ | ⟨i,lt,hi⟩
    · exact chord.mp (h _ _ lt (Or.inl rfl)) hj
    · exact chord.mp (h _ _ lt (Or.inr rfl)) hi
  · intro h i j lt side
    apply chord.mpr
    rcases side with rfl | rfl
    · exact fun hi => h (Or.inl ⟨j,lt,hi⟩)
    · exact fun hj => h (Or.inr ⟨i,lt,hj⟩)

theorem margin_one (x : ℕ) : Margin 1 x ↔ Ordered x := by
  have test (i j : ℕ) : ((1-(1:ℝ))*((j:ℝ)-i)*log (firoozbakhtSeq i) <
      (j+1)*(log (firoozbakhtSeq i)-log (firoozbakhtSeq j))) ↔
      firoozbakhtSeq j < firoozbakhtSeq i := by
    simp only [sub_self,zero_mul]
    rw [mul_pos_iff_of_pos_left (by positivity),sub_pos,log_lt_log_iff (root_pos j) (root_pos i)]
  constructor
  · intro h
    exact ⟨fun i hi => (test i x).mp (h _ _ hi (Or.inr rfl)),
      fun j hj => (test x j).mp (h _ _ hj (Or.inl rfl))⟩
  · rintro ⟨earlier,later⟩ i j hij (rfl|rfl)
    · exact (test _ _).mpr (later _ hij)
    · exact (test _ _).mpr (earlier _ hij)

/-- The universal conjecture in the frozen source is precisely the disappearance of all exceptions. -/
theorem canonical_iff : (type_of% Firoozbakht.firoozbakht_conjecture) ↔ ∀ x, Ordered x := by
  constructor
  · intro h
    have decreasing := strictAnti_nat_of_succ_lt h
    exact fun x => ⟨fun _ hi => decreasing hi, fun _ hj => decreasing hj⟩
  · exact fun h n => (h n).2 (n+1) (by omega)

noncomputable def failures (P : ℕ → Prop) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun i => ¬P i

/-- For any tolerance, the number of indices failing even one comparison is O(N/log N). -/
theorem margin_count {ε : ℝ} (ep : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    log N*(failures (Margin ε) N).card ≤ C*N := by
  classical
  have bd := prefix_of_dyadic (Exceptional ε) (D:=48*log 64/ε) (by positivity) (by
    filter_upwards [dyadic_bound ep] with N hn E sub bad
    have bound := hn E sub bad
    calc log (N:ℝ)*E.card ≤ (48*log 64*N)/ε := (le_div_iff₀ ep).mpr (by linarith only [bound])
         _ = _ := by ring)
  obtain ⟨C,cp,count⟩ := bd
  refine ⟨C,cp,fun N => count N _ (filter_subset _ _) ?_⟩
  intro x hx
  exact not_not.mp (fun hn => (mem_filter.mp hx).2 ((margin_iff ε x).mpr hn))

theorem order_count : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    log N*(failures Ordered N).card ≤ C*N := by
  simpa only [show Margin 1 = Ordered from funext fun x => propext (margin_one x)] using
    margin_count (by norm_num : (0:ℝ)<1)

theorem margin_density {ε : ℝ} (ep : 0 < ε) :
    Tendsto (fun N : ℕ => ((failures (Margin ε) N).card:ℝ)/N) atTop (𝓝 0) := by
  obtain ⟨C,cp,hC⟩ := margin_count ep
  have grow := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity)
    (g := fun N : ℕ => C/log N)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with N hn
    have p : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
    exact (div_le_div_iff₀ p lp).mpr (by linarith only [hC N])
  · exact tendsto_const_nhds.div_atTop grow

theorem order_density : Tendsto (fun N : ℕ => ((failures Ordered N).card:ℝ)/N) atTop (𝓝 0) := by
  simpa only [show Margin 1 = Ordered from funext fun x => propext (margin_one x)] using
    margin_density (by norm_num : (0:ℝ)<1)

#print axioms Firoozbakht.GlobalInversions.margin_iff
#print axioms Firoozbakht.GlobalInversions.margin_one
#print axioms Firoozbakht.GlobalInversions.canonical_iff
#print axioms Firoozbakht.GlobalInversions.margin_count
#print axioms Firoozbakht.GlobalInversions.order_count
#print axioms Firoozbakht.GlobalInversions.margin_density
#print axioms Firoozbakht.GlobalInversions.order_density
end Firoozbakht.GlobalInversions
