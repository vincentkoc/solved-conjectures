import Erdos478CollisionRunEvents

/-! A conditional lower bound on the chance of a hit gives lower bounds
for all-hit windows and upper bounds for empty windows. The observed
lengths may be dependent. -/
namespace Erdos478.CollisionRuns
open Finset FrobeniusCounts StoppedGaps
open scoped Classical
noncomputable section
variable {G : Type*} [Fintype G] (w : G → ℝ) (Z : G → History)

def mass (P : History → Prop) : ℝ := uniform G (fun g ↦ if P (Z g) then w g else 0)

theorem mass_congr {P Q : History → Prop} (h : ∀ x,P x ↔ Q x) : mass w Z P=mass w Z Q := by
  simp only [mass,h]

theorem mass_mono (wn : ∀ g,0≤w g) {P Q : History → Prop} (h : ∀ x,P x → Q x) :
    mass w Z P≤mass w Z Q := by
  apply uniform_mono
  intro g
  split_ifs <;> simp_all

theorem split_mass (P Q : History → Prop) : mass w Z P=
    mass w Z (fun x ↦ P x ∧ Q x)+mass w Z (fun x ↦ P x ∧ ¬Q x) := by
  unfold mass
  rw [←map_add]
  congr 1
  funext g
  by_cases hp : P (Z g) <;> by_cases hq : Q (Z g) <;> simp [hp,hq]

def halfGivenPast (T : ℕ) : Prop :=
  ∀ i<T,∀ P : History → Prop,prefixEvent i P →
    mass w Z P/2≤mass w Z (fun x ↦ P x ∧ 0<x i)

theorem next_window_prefix {a r : ℕ} {P : History → Prop} (h : prefixEvent a P) (hit : Bool) :
    prefixEvent (a+r) (fun x ↦ P x ∧ runAt hit a r x) :=
  fun x y eq ↦ and_congr (h x y (fun i hi ↦ eq i (by omega))) (run_prefix hit le_rfl x y eq)

theorem window_hit_lower {T a r : ℕ} (half : halfGivenPast w Z T) (enough : a+r≤T)
    (P : History → Prop) (hp : prefixEvent a P) :
    mass w Z P*(1/2 : ℝ)^r≤mass w Z (fun x ↦ P x ∧ runAt true a r x) := by
  induction r with
  | zero =>
    rw [pow_zero,mul_one]
    exact le_of_eq (mass_congr w Z (fun _ ↦ by simp [runAt]))
  | succ r ih =>
    have step := half (a+r) (by omega) _ (next_window_prefix hp true (r:=r))
    have eq := mass_congr w Z (P:=fun x ↦ (P x ∧ runAt true a r x) ∧ 0<x (a+r))
      (Q:=fun x ↦ P x ∧ runAt true a (r+1) x) (fun _ ↦ by simp [run_succ,and_assoc])
    rw [eq] at step
    rw [pow_succ,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : 0≤(1/2 : ℝ))).trans (by linarith)

theorem window_miss_upper {T a r : ℕ} (half : halfGivenPast w Z T) (enough : a+r≤T)
    (P : History → Prop) (hp : prefixEvent a P) :
    mass w Z (fun x ↦ P x ∧ runAt false a r x)≤mass w Z P*(1/2 : ℝ)^r := by
  induction r with
  | zero =>
    rw [pow_zero,mul_one]
    exact le_of_eq (mass_congr w Z (fun _ ↦ by simp [runAt]))
  | succ r ih =>
    let Q (x : History) := P x ∧ runAt false a r x
    have step := half (a+r) (by omega) Q (next_window_prefix hp false)
    have total := split_mass w Z Q (fun x ↦ 0<x (a+r))
    have eq := mass_congr w Z (P:=fun x ↦ P x ∧ runAt false a (r+1) x)
      (Q:=fun x ↦ Q x ∧ ¬0<x (a+r)) (fun _ ↦ by simp [Q,run_succ,and_assoc])
    rw [eq,pow_succ,←mul_assoc]
    calc
      _≤mass w Z Q*(1/2) := by linarith
      _≤_ := mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)

#print axioms mass
#print axioms mass_congr
#print axioms mass_mono
#print axioms split_mass
#print axioms halfGivenPast
#print axioms next_window_prefix
#print axioms window_hit_lower
#print axioms window_miss_upper
end
end Erdos478.CollisionRuns
