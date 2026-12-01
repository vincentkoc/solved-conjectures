import CurlingGeometricApproximation

/-! Exponential convergence for each first-hit frequency and every finite curling-number history. -/

set_option pp.fullNames true

namespace Arxiv.«0912.2382».PrefixLaws

open Filter
open scoped Topology

theorem uniform_history {A : Finset ℤ} (hq : 2 ≤ A.card) (T : ℕ) (P : (Fin T → ℕ) → Prop) :
    ∃ a : ℝ, Tendsto (fun n => eventProbability A n T P) atTop (𝓝 a) ∧
      ∀ n j : ℕ, T+2+2*j ≤ n → |eventProbability A n T P-a| ≤ 10/(2:ℝ)^j := by
  obtain ⟨a,even⟩ := even_limit hq T P
  have bound (n j : ℕ) (hn : T+2+2*j ≤ n) : |eventProbability A n T P-a| ≤ 10/(2:ℝ)^j := by
    let m := (n-(T+2))/2
    have jm : j ≤ m := by dsimp [m];omega
    have eq : n = T+2+2*m ∨ n = T+2+2*m+1 := by dsimp [m];omega
    have mono : (2:ℝ)^j ≤ 2^m := pow_le_pow_right₀ (by norm_num) jm
    have err := even m
    have scale : 10/(2:ℝ)^m ≤ 10/(2:ℝ)^j := by gcongr
    apply le_trans _ scale
    rcases eq with eq | eq
    · rw [eq]
      exact err.trans (by gcongr; norm_num)
    · rw [eq]
      have dif := probability_step hq (n:=T+2+2*m) (j:=m) (by omega) (by omega) P
      have tri := abs_sub_le (eventProbability A (T+2+2*m+1) T P) (eventProbability A (T+2+2*m) T P) a
      linarith [show 10/(2:ℝ)^m = 2/2^m + 8/2^m by ring]
  refine ⟨a,Metric.tendsto_atTop.mpr ?_,bound⟩
  intro ε he
  have decay : Tendsto (fun j : ℕ => 10/(2:ℝ)^j) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num))
  obtain ⟨j,hj⟩ := (decay.eventually_lt_const he).exists
  exact ⟨T+2+2*j,fun n hn => (bound n j hn).trans_lt hj⟩

theorem two_sizes {A : Finset ℤ} (hq : 2 ≤ A.card) (T : ℕ) (P : (Fin T → ℕ) → Prop)
    {n m j : ℕ} (hn : T+2+2*j ≤ n) (hm : T+2+2*j ≤ m) :
    |eventProbability A n T P - eventProbability A m T P| ≤ 20/(2:ℝ)^j := by
  obtain ⟨a,_,bound⟩ := uniform_history hq T P
  have tri := abs_sub_le (eventProbability A n T P) a (eventProbability A m T P)
  rw [abs_sub_comm a (eventProbability A m T P)] at tri
  linarith [bound n j hn,bound m j hm,show 20/(2:ℝ)^j = 10/2^j+10/2^j by ring]

def firstAt (t : ℕ) (v : Fin (t+1) → ℕ) : Prop :=
  v (Fin.last t) = 1 ∧ ∀ j : Fin t, v j.castSucc ≠ 1

noncomputable def firstHitWords (A : Finset ℤ) (n t : ℕ) : Finset (List ℤ) := by
  classical exact (words A n).filter fun L => k (S L t) = 1 ∧ ∀ j < t, k (S L j) ≠ 1

theorem first_event (A : Finset ℤ) (n t : ℕ) :
    eventWords A n (t+1) (firstAt t) = firstHitWords A n t := by
  classical
  apply Finset.filter_congr
  intro L _
  change (k (S L t) = 1 ∧ ∀ j : Fin t, k (S L j.val) ≠ 1) ↔ _
  simp [Fin.forall_iff]

theorem original {A : Finset ℤ} (hq : 2 ≤ A.card) (t : ℕ) :
    ∃ a : ℝ, Tendsto (fun n => ((firstHitWords A n t).card : ℝ)/(A.card:ℝ)^n) atTop (𝓝 a) ∧
      ∀ n j : ℕ, t+3+2*j ≤ n →
        |((firstHitWords A n t).card : ℝ)/(A.card:ℝ)^n-a| ≤ 10/(2:ℝ)^j := by
  simpa [eventProbability,first_event] using uniform_history hq (t+1) (firstAt t)

#print axioms Arxiv.«0912.2382».PrefixLaws.uniform_history
#print axioms Arxiv.«0912.2382».PrefixLaws.two_sizes
#print axioms Arxiv.«0912.2382».PrefixLaws.first_event
#print axioms Arxiv.«0912.2382».PrefixLaws.original

end Arxiv.«0912.2382».PrefixLaws
