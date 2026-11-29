import Erdos478TwoEndpointWindowLoss

/-! The largest excess above one missing value, measured relative to the span. -/
namespace Erdos478.MaximalWindows
open Finset LocalSpacing WindowAverage
open scoped Classical
noncomputable section

def excess (p a H : ℕ) : ℝ := ((H-(windowValues p a H).card:ℕ):ℝ)/H

def windows (p B : ℕ) := ((Icc 1 B) ×ˢ (Icc 1 p)).filter fun z => z.2+z.1<p

theorem mem_windows {p B H a : ℕ} : (H,a)∈windows p B ↔ 0<H ∧ H≤B ∧ 0<a ∧ a+H<p := by
  simp only [windows,mem_filter,mem_product,mem_Icc]
  omega

private def scores (p B : ℕ) := insert (0:ℝ) ((windows p B).image fun z => excess p z.2 z.1)

def maximalLoss (p B : ℕ) := (scores p B).max' (insert_nonempty ..)

theorem maximal_nonneg (p B : ℕ) : 0≤maximalLoss p B := le_max' _ 0 (mem_insert_self ..)

theorem excess_le_maximal {p B H a : ℕ} (hh : 0<H) (bound : H≤B) (ha : 0<a) (endpt : a+H<p) :
    excess p a H≤maximalLoss p B :=
  by
  apply le_max' (scores p B)
  exact mem_insert_of_mem (mem_image.mpr ⟨(H,a),mem_windows.mpr ⟨hh,bound,ha,endpt⟩,rfl⟩)

theorem maximal_le {p B : ℕ} {c : ℝ} (pos : 0≤c)
    (all : ∀ H a,0<H → H≤B → 0<a → a+H<p → excess p a H≤c) : maximalLoss p B≤c := by
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | h
  · exact pos
  obtain ⟨⟨H,a⟩,hw,rfl⟩ := mem_image.mp h
  obtain ⟨hh,b,ha,e⟩ := mem_windows.mp hw
  exact all H a hh b ha e

theorem maximal_le_one (p B : ℕ) : maximalLoss p B≤1 := by
  apply maximal_le (by norm_num)
  intro H a h _ _ _
  rw [excess,div_le_one (Nat.cast_pos.mpr h)]
  exact_mod_cast Nat.sub_le H (windowValues p a H).card

theorem maximal_mono (p : ℕ) : Monotone (maximalLoss p) := by
  intro B C bc
  exact maximal_le (maximal_nonneg ..) (fun _ _ h b a e => excess_le_maximal h (b.trans bc) a e)

#print axioms excess
#print axioms windows
#print axioms mem_windows
#print axioms maximalLoss
#print axioms maximal_nonneg
#print axioms excess_le_maximal
#print axioms maximal_le
#print axioms maximal_le_one
#print axioms maximal_mono
end
end Erdos478.MaximalWindows