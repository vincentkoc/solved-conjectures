import Green91AdaptiveQueryCylinder
import Green91QueryTranscriptSupport

/-! # Average a uniform conditional estimate over the leaves of an adaptive tree -/

open Finset Green91FairTranscriptBudget Green91AdaptiveQueryCylinder Green91QueryTranscriptSupport

namespace Green91TreeLeafComparison

variable {E O : Type*} [DecidableEq E]

theorem compare (base : Finset E) (q : ℕ)
    (f : List (E × Bool) → O → Finset E → ℝ) (g : List (E × Bool) → O → ℝ)
    (bound : ∀ h o, valid h → queried h ⊆ base → h.length ≤ q →
      cube (base \ queried h) (positive h) (f h o) ≤ g h o)
    (T : Tree E O) (h : List (E × Bool)) (hv : valid h) (hq : queried h ⊆ base)
    (hf : fresh T (base \ queried h)) (hd : h.length + depth T ≤ q) :
    leafAverage f T (base \ queried h) (positive h) h ≤ avg T g h := by
  induction T generalizing h with
  | leaf o => exact bound h o hv hq (by simpa [depth] using hd)
  | ask e no yes ih₀ ih₁ =>
    obtain ⟨he,hn,hy⟩ := hf
    obtain ⟨heb,heq⟩ := mem_sdiff.1 he
    have known (b : Bool) : queried ((e,b)::h) = insert e (queried h) := by simp [queried]
    have good (b : Bool) : valid ((e,b)::h) := by
      apply List.nodup_cons.2
      exact ⟨by simpa [queried] using heq,hv⟩
    have sub (b : Bool) : queried ((e,b)::h) ⊆ base := by
      rw [known,Finset.insert_subset_iff];exact ⟨heb,hq⟩
    have remn (b : Bool) : base \ queried ((e,b)::h) = (base \ queried h).erase e := by
      rw [known]; ext x; simp; tauto
    have dn : depth no ≤ max (depth no) (depth yes) := le_max_left _ _
    have dy : depth yes ≤ max (depth no) (depth yes) := le_max_right _ _
    simp only [depth] at hd
    have x := ih₀ ((e,false)::h) (good _) (sub _) (by rwa [remn])
      (by simp only [List.length_cons];omega)
    have y := ih₁ ((e,true)::h) (good _) (sub _) (by rwa [remn])
      (by simp only [List.length_cons];omega)
    rw [remn,positive] at x
    rw [remn,positive] at y
    dsimp only [leafAverage,avg]
    exact div_le_div_of_nonneg_right (add_le_add x y) (by norm_num)

theorem root (base : Finset E) (T : Tree E O) (hf : fresh T base)
    (f : List (E × Bool) → O → Finset E → ℝ) (g : List (E × Bool) → O → ℝ)
    (bound : ∀ h o, valid h → queried h ⊆ base → h.length ≤ depth T →
      cube (base \ queried h) (positive h) (f h o) ≤ g h o) :
    cube base ∅ (fun s => f (run s T []).1 (run s T []).2 s) ≤ avg T g [] := by
  rw [residual_law T base ∅ (by simp) hf]
  simpa [queried,positive] using compare base (depth T) f g bound T [] (by simp [valid])
    (by simp [queried]) (by simpa [queried] using hf) (by simp)

#print axioms root
end Green91TreeLeafComparison
