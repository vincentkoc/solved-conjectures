import Green51FibreCosts
import Green51FibreSingletonCounts

/-! # Exact change in the singleton fraction at one binary extension -/

open Finset
open scoped Classical
namespace Green51FibreLaws

noncomputable def raw (b : ℕ → Bool) (i : ℕ) : ℝ := (single (stages b i):ℝ) / targets b i
noncomputable def weight (b : ℕ → Bool) (i : ℕ) := cost (slots b i) (fieldSize b i)
noncomputable def budget (b : ℕ → Bool) (i : ℕ) := allowance (slots b i)

theorem raw_start (b : ℕ → Bool) : raw b 0=1 := by
  simp [raw,stages,single_start,targets,bits]

theorem budget_eq (b : ℕ → Bool) (i : ℕ) : budget b i=1/(targets b i:ℝ) := by
  have e : (4:ℝ)*targets b i=(slots b i:ℝ)^2 := by exact_mod_cast targets_quad b i
  have pos : 0 < (targets b i:ℝ) := by unfold targets;positivity
  unfold budget allowance
  rw [←e];field_simp

theorem weight_bounds (b : ℕ → Bool) (i : ℕ) :
    0 < weight b i ∧ weight b i ≤ budget b i-budget b (i+1) := by
  obtain ⟨hk,hq,_⟩ := field_range b i
  simpa only [weight,budget,slots_succ,Nat.cast_mul] using
    (cost_bounds (k:=(slots b i:ℝ)) (q:=(fieldSize b i:ℝ)) (by exact_mod_cast hk) (by exact_mod_cast hq))

theorem raw_step (b : ℕ → Bool) (i : ℕ) : raw b (i+1)=raw b i-weight b i := by
  obtain ⟨hk,hq,_⟩ := field_range b i
  have qbig : 1 ≤ fieldSize b i := by omega
  have kp : 0 < (slots b i:ℝ) := by exact_mod_cast (show 0 < slots b i by omega)
  have qp : 0 < (fieldSize b i:ℝ) := by exact_mod_cast (show 0 < fieldSize b i by omega)
  have np : 0 < (targets b i:ℝ) := by unfold targets; positivity
  have counts : (single (stages b (i+1)):ℝ)+(slots b i:ℝ)*(fieldSize b i-1) =
      (fieldSize b i:ℝ)^2*single (stages b i) := by
    have h := congrArg ((↑):ℕ→ℝ) (single_next b i)
    push_cast [Nat.cast_sub qbig] at h
    exact h
  have N : (targets b i:ℝ)=(slots b i:ℝ)^2/4 := by
    have e : (4:ℝ)*targets b i=(slots b i:ℝ)^2 := by exact_mod_cast targets_quad b i
    linarith
  have e := eq_sub_of_add_eq counts
  simp only [raw,targets_succ,Nat.cast_mul,Nat.cast_pow,e,weight,cost,N]
  field_simp [kp.ne',qp.ne']

end Green51FibreLaws
#print axioms Green51FibreLaws.raw_step
