import Green51FibreCantorEmbedding
import Green51FibreHausdorffDimension

/-! # A Cantor set of singleton frequencies for full Green 51 quotients -/

open Set Filter Topology
namespace Green51FibreLaws

/-- Every real in this embedded copy of binary Cantor space is the limit of
singleton-fibre frequencies for actual capacity-attaining graph sumsets. -/
theorem attained_cantor :
    IsClosedEmbedding singletonLimit ∧ dimH (Set.range singletonLimit)=0 ∧
    ∀ b, ∃ graphs : (i : ℕ) → Graph (bits b (i+2)),
      StrictMono (fun i => bits b (i+2)) ∧ Monotone (fun i => frequency (graphs i)) ∧
      (∀ i, frequency (graphs i) ≤ singletonLimit b ∧
        singletonLimit b ≤ frequency (graphs i)+1/(targets b (i+2):ℝ)) ∧
      Tendsto (fun i => frequency (graphs i)) atTop (𝓝 (singletonLimit b)) := by
  refine ⟨cantor_embedding,dimension_zero,?_⟩
  intro b
  obtain ⟨g,_,bounds,mono,lim⟩ := graph_frequencies b
  refine ⟨g,(bits_grow b).comp (strictMono_nat_of_lt_succ (f:=fun i:ℕ => i+2) (fun i => by omega)),mono,?_,lim⟩
  simpa only [budget_eq] using bounds

theorem first_intervals (b : ℕ → Bool) :
    (b 0=false → 1/4 ≤ singletonLimit b ∧ singletonLimit b ≤ 1/2) ∧
    (b 0=true → 9/16 ≤ singletonLimit b ∧ singletonLimit b ≤ 5/8) := by
  have start := limit_error b 1
  have rr := raw_step b 0
  rw [raw_start] at rr
  constructor <;> intro bit <;>
    norm_num [bits,width,weight,cost,budget,allowance,slots,fieldSize,bit] at start rr <;> constructor <;> linarith

end Green51FibreLaws
#print axioms Green51FibreLaws.attained_cantor
#print axioms Green51FibreLaws.first_intervals
