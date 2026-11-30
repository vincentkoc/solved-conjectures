import PittelMatchingBudget

/-! # A necessary occupancy inequality at the right endpoint of Pittel's arc -/

open Finset StableMarriage MeasureTheory
namespace Arxiv.«2406.10319».RankCollisions

theorem endpoint_budget {n : ℕ} {p : unitInterval} {ε : ℝ} {ω : Profile n × Admissibility n}
    (h : ω ∈ hyperbolaEvent n p ε) :
    (3/2-ε)*Real.sqrt ((p:ℝ)*(n:ℝ)^3) + (activeRows ω.2).card ≤
      (edgeCount ω.2:ℝ)+(lastColumns ω.1 ω.2).card := by
  rcases h with ⟨hn,hp,_,arc⟩
  obtain ⟨M,stable,dist⟩ := arc (3/2) (by constructor <;> norm_num)
  have left := (le_max_left _ _).trans dist
  have lower := (abs_le.mp left).1
  let s := Real.sqrt ((p:ℝ)*(n:ℝ)^3)
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have spos : 0 < s := by dsimp [s]; positivity
  change -ε ≤ (totalWifeRank ω.1 ω.2 M:ℝ)/s-3/2 at lower
  have q := (le_div_iff₀ spos).mp (show 3/2-ε ≤ (totalWifeRank ω.1 ω.2 M:ℝ)/s by linarith)
  have bound := matching_budget ω.1 ω.2 M stable.1
  have rb : (totalWifeRank ω.1 ω.2 M:ℝ)+(activeRows ω.2).card ≤
      (edgeCount ω.2:ℝ)+(lastColumns ω.1 ω.2).card := by exact_mod_cast bound
  change (3/2-ε)*s + (activeRows ω.2).card ≤ _
  linarith only [q,rb]

theorem probability_le_budget (n : ℕ) (p : unitInterval) (ε : ℝ) :
    marketLaw n p (hyperbolaEvent n p ε) ≤ marketLaw n p
      {ω | (3/2-ε)*Real.sqrt ((p:ℝ)*(n:ℝ)^3)+(activeRows ω.2).card ≤
        (edgeCount ω.2:ℝ)+(lastColumns ω.1 ω.2).card} :=
  measure_mono (fun _ h => endpoint_budget h)

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.endpoint_budget
#print axioms Arxiv.«2406.10319».RankCollisions.probability_le_budget
