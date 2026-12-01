import Green51UniformPrefixStopping
import Green51CubicPrefixTailBounds

/-! # the original uniform graph sample and its mean capped stopping time -/

open scoped Pointwise

open Finset Green51FibreBalance Green51EvenRelationCovers Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51CubicStoppingTimes

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem covered_iff {I : Type*} [Fintype I] (z : I → K) (e : ℕ) (w : I → Kˣ×K) :
    w∈allCovers z e ↔ Covers (fun i => ((w i).1:K)) (fun i => (w i).2) z e := by
  simp only [allCovers,mem_filter,mem_univ,true_and]

theorem probability_denominator {I : Type*} [Fintype I] (z : I → K) (e : ℕ) :
    coverProbability z e=((allCovers z e).card:ℝ)/(Fintype.card (Kˣ×K):ℝ)^Fintype.card I := by
  simp only [coverProbability,Fintype.card_fun,Nat.cast_pow]

noncomputable def prefixChance (z : ℕ → K) (e n : ℕ) : ℝ :=
  coverProbability (fun i : Fin n => z i) e

def succeeds (z : ℕ → K) (e : ℕ) (w : ℕ → Kˣ×K) (n : ℕ) : Prop :=
  (fun i : Fin n => w i)∈allCovers (fun i : Fin n => z i) e

theorem succeeds_mono (z : ℕ → K) (e : ℕ) (w : ℕ → Kˣ×K) : Monotone (succeeds z e w) := by
  intro n N le success
  have cover := (covered_iff _ _ _).mp success
  apply (covered_iff _ _ _).mpr
  intro p hp
  obtain ⟨i,hi⟩ := cover p hp
  exact ⟨Fin.castLE le i,hi⟩

def extendPrefix {N : ℕ} (w : Fin N → Kˣ×K) (n : ℕ) : Kˣ×K :=
  if h : n < N then w ⟨n,h⟩ else (1,0)

noncomputable def cappedTime (z : ℕ → K) (e N : ℕ) (w : Fin N → Kˣ×K) : ℕ :=
  firstBy N (succeeds z e (extendPrefix w))

theorem first_prefix_rate (z : ℕ → K) (e : ℕ) {N k : ℕ} (hk : k < N) :
    ((univ.filter (fun w : Fin N → Kˣ×K => k < cappedTime z e N w)).card:ℝ)/
      Fintype.card (Fin N → Kˣ×K)=1-prefixChance z e k := by
  let S := allCovers (fun i : Fin k => z i) e
  let good (w : Fin N → Kˣ×K) := (fun i : Fin k => w (Fin.castLE hk.le i))∈S
  have test (w : Fin N → Kˣ×K) : succeeds z e (extendPrefix w) k ↔ good w := by
    have eq : (fun i : Fin k => extendPrefix w i)=(fun i : Fin k => w (Fin.castLE hk.le i)) := by
      funext i
      exact dif_pos (i.isLt.trans hk)
    unfold succeeds
    rw [eq]
  let D := univ.filter (fun w : Fin N → Kˣ×K => k < cappedTime z e N w)
  have pass (w : Fin N → Kˣ×K) : w∈D ↔ ¬good w := by
    simp only [D,mem_filter,mem_univ,true_and,cappedTime,before_first _ _ (succeeds_mono _ _ _) hk,test]
  have pr := complement_prefix hk.le S D pass
  simpa only [prefixChance,probability_denominator,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,D,S] using pr

theorem expected_capped (z : ℕ → K) (e N : ℕ) :
    (∑ w : Fin N → Kˣ×K,(cappedTime z e N w:ℝ))/Fintype.card (Fin N → Kˣ×K)=
      ∑ k∈range N,(1-prefixChance z e k) := by
  have norm (w : Fin N → Kˣ×K) : (cappedTime z e N w:ℝ)=
      ∑ k∈range N,if k < cappedTime z e N w then (1:ℝ) else 0 := by
    rw [sum_boole]
    have ss : (range N).filter (fun k => k < cappedTime z e N w)=range (cappedTime z e N w) := by
      ext k
      simp only [mem_filter,mem_range]
      exact ⟨And.right, fun h => ⟨h.trans_le (first_le _ _),h⟩⟩
    rw [ss,card_range]
  simp_rw [norm]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro k hk
  rw [sum_boole]
  exact first_prefix_rate z e (mem_range.mp hk)

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.covered_iff
#print axioms Green51CubicStoppingTimes.probability_denominator
#print axioms Green51CubicStoppingTimes.prefixChance
#print axioms Green51CubicStoppingTimes.succeeds
#print axioms Green51CubicStoppingTimes.succeeds_mono
#print axioms Green51CubicStoppingTimes.extendPrefix
#print axioms Green51CubicStoppingTimes.cappedTime
#print axioms Green51CubicStoppingTimes.first_prefix_rate
#print axioms Green51CubicStoppingTimes.expected_capped
