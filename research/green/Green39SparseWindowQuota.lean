import Green39DisjointWindowProbability
import Green39NaturalOffsetModel
import Green39BernoulliSliceComparison
import Green39CatalogueTails
import Green39TypicalDifferenceSet

/-! # A finite covering estimate uniform over the heavy offset bins -/

open Finset Real Green39NaturalOffsetModel Green39CyclicWindowCharts Green39SparseWindowMass
open Green39WeightedSubsetAverage Green39IndependentSliceProbability Green39IndependentHitting
open Green39LightOffsetIncidence Green39HeavyOffsetShadow
open scoped Classical Pointwise

namespace Green39SparseWindowQuota

def passes {p : ℕ} (m w r : ℕ) (H : Finset ℕ) (A : Finset (ZMod p)) : Prop :=
  ∀ j : Fin (p/(m+w-1)), ¬sparse (allowed p (j.val*(m+w-1)) m w H) r
    (A ∩ window p (j.val*(m+w-1)) (m+w-1))

theorem one_mask {p m w r B k : ℕ} [NeZero p] (H : Finset ℕ) (limit : H.card ≤ 2*r*B)
    {s t η : ℝ} (sp : 0 < s) (tp : 0 < t) (norm : s+t=1)
    (mean : (p:ℝ)*s=k) (fit : k ≤ p) (ep : η ≤ 1)
    (low : η ≤ (((m+w-1-2*r*B*(2*w)).choose r:ℕ):ℝ)*s^r*t^(m+w-1-r)) :
    chance (passes (p:=p) m w r H) k ≤ ((p:ℝ)+1)*exp (-((p/(m+w-1):ℕ):ℝ)*η) := by
  let l := m+w-1
  let W := fun j : Fin (p/l) => window p (j.val*l) l
  let F := fun j : Fin (p/l) => allowed p (j.val*l) m w H
  have raw := Green39DisjointWindowProbability.upper (univ : Finset (ZMod p)) W F
    (fun _ _ ne => disjoint ne) (fun _ => subset_univ _) (fun _ => contained ..) sp tp norm r η (by
      intro j
      have cap := Nat.mul_le_mul_right (2*w) limit
      have cmp := Nat.choose_le_choose r ((Nat.sub_le_sub_left cap l).trans (population (align j) H))
      have sizeW : (W j).card=l := size (align j)
      rw [sizeW]
      refine low.trans ?_
      gcongr)
  have cmp := Green39BernoulliSliceComparison.compare (passes (p:=p) m w r H) (p:=s) (q:=t) sp tp norm
    (by simpa only [ZMod.card] using mean) (by simpa only [ZMod.card] using fit)
  rw [ZMod.card] at cmp
  refine cmp.trans (mul_le_mul_of_nonneg_left (raw.trans ?_) (by positivity))
  rw [Fintype.card_fin]
  have step : 1-η ≤ exp (-η) := by linarith only [add_one_le_exp (-η)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr ep) step _).trans_eq ?_
  rw [←exp_nat_mul]
  congr 1
  ring

def direction {p : ℕ} [NeZero p] (d : ZMod p) (m b : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ T ⊆ Green39DirectedGapMarks.progression d m, T.card ≤ b ∧ A+T=univ

theorem one_direction {p m w r B k : ℕ} [NeZero p] (short : m ≤ p) (wp : 0 < w) (rp : 0 < r)
    {s t η : ℝ} (sp : 0 < s) (tp : 0 < t) (norm : s+t=1)
    (mean : (p:ℝ)*s=k) (fit : k ≤ p) (ep : η ≤ 1)
    (low : η ≤ (((m+w-1-2*r*B*(2*w)).choose r:ℕ):ℝ)*s^r*t^(m+w-1-r)) :
    chance (direction (1:ZMod p) m (B*w)) k ≤
      (2:ℝ)^(m/w+2)*(((p:ℝ)+1)*exp (-((p/(m+w-1):ℕ):ℝ)*η)) := by
  let D := range (m/w+2)
  let family := D.powerset.filter fun H => H.card ≤ 2*r*B
  have cov := Green39TypicalDifferenceSet.chance_mono (P:=direction (1:ZMod p) m (B*w))
    (Q:=fun A => ∃ H∈family, passes m w r H A) k (by
      rintro A ⟨T,sub,small,full⟩
      obtain ⟨U,off,card,image⟩ := lift_template short T sub
      let H := heavy D (bin w) U r w
      have cc : H.card ≤ 2*r*B := by
        apply (Nat.mul_le_mul_right_iff wp).mp
        have c := heavy_cost D (bin w) U (bins_disjoint w D) r w
        rw [card] at c
        exact c.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*r) small)
      refine ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),cc⟩,?_⟩
      intro j
      exact necessary wp rp (align j) A U off (image ▸ full))
  refine (cov.trans (Green39CatalogueTails.chance_catalogue family _ k)).trans ?_
  let cap := ((p:ℝ)+1)*exp (-((p/(m+w-1):ℕ):ℝ)*η)
  have lim := sum_le_sum (s:=family) (fun H h => one_mask H (mem_filter.mp h).2 sp tp norm mean fit ep low)
  have count := card_le_card (s:=family) (t:=D.powerset) (filter_subset ..)
  simp only [card_powerset,D,card_range] at count
  calc
    _ ≤ ∑ _H ∈ family, cap := lim
    _ = (family.card:ℝ)*cap := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by dsimp [cap];positivity)

#print axioms one_mask
#print axioms one_direction

end Green39SparseWindowQuota
