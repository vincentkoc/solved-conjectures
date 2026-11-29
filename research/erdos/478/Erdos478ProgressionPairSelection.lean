import Erdos478BoundedProgressionTriples
import Erdos478FrequentSeparatedBands

/-! Pick one collision from each populated band inside either open factorial
half. An arbitrary progression can hit at most two of the selected pairs
unless its prime divides the bounded coefficient certificate. -/
namespace Erdos478.ProgressionErasures
open Finset Filter Topology LocalSpacing PrimeSpacing RobustHalves HalfDeficitDensity
open scoped Classical
noncomputable section

def bandCap (S : List (ℕ × ℕ)) := S.toFinset.sup Prod.snd

theorem select_pairs {S : List (ℕ × ℕ)} {lo p : ℕ} [Fact p.Prime] (bands : Bands lo S)
    (active : Active S p) (apart : ¬Cluster p (bandCap S) (bandCap S))
    (cut : ∀ k≤bandCap S, SplittingDensity.cutoff k<p) (J : Finset ℕ)
    (half : J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ))) :
    ∃ x k : Fin S.length → ℕ,
      (∀ i,Collision p (x i) (k i) ∧ k i≤bandCap S ∧ x i∈J ∧ x i+k i∈J) ∧
      StrictMono k ∧ ∀ i j l,i<j → j<l → k j*k i<k l := by
  have pick (i : Fin S.length) := active (S.get i) (List.get_mem S i)
  choose r pos low high many using pick
  let k (i : Fin S.length) := 2*r i
  have cap (i) : k i≤bandCap S :=
    (high i).trans (le_sup (f:=Prod.snd) (List.mem_toFinset.mpr (List.get_mem S i)))
  have each (i) : ∃ x,Collision p x (k i) ∧ x∈J ∧ x+k i∈J := by
    have non := nonsplit_halves (pos i) (cap i) (cut _ (cap i)) apart J half
    have h := many i
    rw [←non] at h
    obtain ⟨x,mem⟩ := card_pos.mp h
    obtain ⟨st,ends⟩ := mem_filter.mp mem
    exact ⟨x,mem_starts.mp st,ends⟩
  choose x witnesses using each
  have sq (i j : Fin S.length) (lt : i<j) : (k i)^2 < k j := by
    have gap : (S.get i).2^2≤(S.get j).1 :=
      List.pairwise_iff_getElem.mp bands.2 i.val j.val i.isLt j.isLt lt
    exact (Nat.pow_le_pow_left (high i) 2).trans_lt (gap.trans_lt (low j))
  have inc : StrictMono k := by
    intro i j lt
    exact (Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans_lt (sq i j lt)
  refine ⟨x,k,fun i => ⟨(witnesses i).1,cap i,(witnesses i).2⟩,inc,?_⟩
  intro i j l ij jl
  simpa only [pow_two] using
    (Nat.mul_le_mul_left (k j) (inc ij).le).trans_lt (by simpa only [pow_two] using sq j l jl)

theorem at_most_two {n p K H : ℕ} [Fact p.Prime] (x k : Fin n → ℕ)
    (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i≤K) (inc : StrictMono k)
    (separated : ∀ i j l,i<j → j<l → k j*k i<k l) (large : (0+2*K+2)^(K*K)<p)
    (good : ¬Obstructed (commonForm K) p H) (w : Finset ℕ) (ap : InProgression p H w) :
    (univ.filter (fun i => x i∈w ∨ x i+k i∈w)).card≤2 := by
  let E := univ.filter (fun i => x i∈w ∨ x i+k i∈w)
  by_contra! bad
  have size : 3≤E.card := bad
  let f (t : Fin 3) := E.orderEmbOfFin rfl (t.castLE size)
  have mono : StrictMono f := fun i j lt => (E.orderEmbOfFin rfl).strictMono
    (by exact lt : i.castLE size<j.castLE size)
  have hit (t) : x (f t)∈w ∨ x (f t)+k (f t)∈w :=
    (mem_filter.mp (E.orderEmbOfFin_mem rfl (t.castLE size))).2
  have ij := mono (show (0 : Fin 3)<1 by decide)
  have jl := mono (show (1 : Fin 3)<2 by decide)
  exact good (triple_loss ap large (pairs _) (pairs _) (pairs _) (cap _) (cap _) (cap _)
    (inc ij).ne (separated _ _ _ ij jl) (hit 0) (hit 1) (hit 2))

#print axioms select_pairs
#print axioms at_most_two
end
end Erdos478.ProgressionErasures
