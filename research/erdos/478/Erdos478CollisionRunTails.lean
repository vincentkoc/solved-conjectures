import Erdos478RunIndicatorProducts

/-! Finite tail bounds for the longest occupied and the longest empty run. -/
namespace Erdos478.CollisionRuns
open Finset StoppedGaps FrobeniusCounts
open scoped Classical
noncomputable section
variable {G : Type*} [Fintype G] (w : G → ℝ) (Z : G → History)

def runError (T r s : ℕ) : ℝ := (1-(1/2 : ℝ)^r)^(T/r)+(T+1-s : ℕ)*(1/2 : ℝ)^s

theorem mass_true : mass w Z (fun _ ↦ True)=uniform G w := by simp [mass]
theorem mass_false : mass w Z (fun _ ↦ False)=0 := by
  simp only [mass,if_false]
  exact map_zero (uniform G)

theorem union_mass (wn : ∀ g,0≤w g) (P Q : History → Prop) :
    mass w Z (fun x ↦ P x ∨ Q x)≤mass w Z P+mass w Z Q := by
  unfold mass
  rw [←map_add]
  apply uniform_mono
  intro g
  by_cases p : P (Z g) <;> by_cases q : Q (Z g) <;> simp [p,q,wn]

theorem finite_union_mass (wn : ∀ g,0≤w g) (P : ℕ → History → Prop) (n : ℕ) :
    mass w Z (fun x ↦ ∃ i<n,P i x)≤∑ i∈range n,mass w Z (P i) := by
  induction n with
  | zero => simpa only [not_lt_zero,false_and,exists_false,sum_range_zero] using (mass_false w Z).le
  | succ n ih =>
    have eq := mass_congr w Z (P:=fun x ↦ ∃ i<n+1,P i x) (Q:=fun x ↦ (∃ i<n,P i x) ∨ P n x)
      (fun x ↦ ⟨fun ⟨i,hi,h⟩ ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
        (fun lt ↦ Or.inl ⟨i,lt,h⟩) (fun eq ↦ Or.inr (eq ▸ h)),
        fun h ↦ h.elim (fun ⟨i,hi,v⟩ ↦ ⟨i,by omega,v⟩) (fun v ↦ ⟨n,by omega,v⟩)⟩)
    rw [eq,sum_range_succ]
    exact (union_mass w Z wn _ _).trans (add_le_add ih le_rfl)

theorem empty_run_upper (wn : ∀ g,0≤w g) {T : ℕ} (h : halfGivenPast w Z T) (r : ℕ) :
    mass w Z (hasRun false T r)≤(T+1-r : ℕ)*(uniform G w*(1/2 : ℝ)^r) := by
  let n := T+1-r
  have eq := mass_congr w Z (P:=hasRun false T r) (Q:=fun x ↦ ∃ i<n,runAt false i r x)
    (fun x ↦ ⟨fun ⟨i,hi,v⟩ ↦ ⟨i,by dsimp [n];omega,v⟩,fun ⟨i,hi,v⟩ ↦ ⟨i,by dsimp [n] at hi;omega,v⟩⟩)
  rw [eq]
  apply (finite_union_mass w Z wn _ n).trans
  have row (a : ℕ) (ha : a∈range n) : mass w Z (runAt false a r)≤uniform G w*(1/2 : ℝ)^r := by
    have lt := mem_range.mp ha
    have le : a+r≤T := by dsimp [n] at lt;omega
    have v := window_miss_upper w Z h le (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
    simpa only [true_and,mass_true] using v
  exact (sum_le_sum row).trans_eq (by simp [n])

theorem no_aligned_upper {T r m : ℕ} (half : halfGivenPast w Z T) (hm : m*r≤T) :
    mass w Z (noAlignedHits r m)≤uniform G w*(1-(1/2 : ℝ)^r)^m := by
  induction m with
  | zero =>
    rw [pow_zero,mul_one,←mass_true w Z]
    exact le_of_eq (mass_congr w Z (fun _ ↦ by simp [noAlignedHits]))
  | succ m ih =>
    have le : m*r+r≤T := by simpa only [Nat.succ_mul] using hm
    let Q := noAlignedHits r m
    let P := runAt true (m*r) r
    have low := window_hit_lower w Z half le Q (aligned_prefix r m)
    have split := split_mass w Z Q P
    have eq := mass_congr w Z (P:=noAlignedHits r (m+1)) (Q:=fun x ↦ Q x ∧ ¬P x)
      (fun x ↦ ⟨fun h ↦ ⟨fun i hi ↦ h i (by omega),h m (by omega)⟩,
        fun ⟨h,k⟩ i hi ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (fun lt ↦ h i lt) (fun z ↦ z ▸ k)⟩)
    have nn : 0≤1-(1/2 : ℝ)^r := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    rw [eq,pow_succ,←mul_assoc]
    calc
      _≤mass w Z Q*(1-(1/2 : ℝ)^r) := by dsimp only [P] at split ⊢;linarith
      _≤_ := mul_le_mul_of_nonneg_right (ih (by omega)) nn

theorem no_hit_run_upper (wn : ∀ g,0≤w g) {T : ℕ} (half : halfGivenPast w Z T) (r : ℕ) :
    mass w Z (fun x ↦ ¬hasRun true T r x)≤uniform G w*(1-(1/2 : ℝ)^r)^(T/r) :=
  (mass_mono w Z wn (fun x ↦ no_run_implies_no_aligned (Nat.div_mul_le_self T r) x)).trans
    (no_aligned_upper w Z half (Nat.div_mul_le_self T r))

#print axioms runError
#print axioms mass_true
#print axioms mass_false
#print axioms union_mass
#print axioms finite_union_mass
#print axioms empty_run_upper
#print axioms no_aligned_upper
#print axioms no_hit_run_upper
end
end Erdos478.CollisionRuns
