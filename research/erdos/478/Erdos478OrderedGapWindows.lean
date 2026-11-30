import Erdos478PrimePrefixCrossings
import Erdos478AdaptiveStakeProducts
import Erdos478DistinctBandEndpoints

/-! Outside one finite set of observation primes, every predictably chosen
subfamily and every prefix counts distinct upper factorial endpoints. -/

namespace Erdos478.StoppedGaps
open Finset ConditionalGaps GapBands GapVariance SplittingDensity FrobeniusCounts
open scoped Classical
noncomputable section

local instance : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {n : ℕ // n.Prime})

def enumerate (s : Finset Nat.Primes) : Schedule := fun i =>
  if h : i<s.card then s.orderEmbOfFin rfl ⟨i,h⟩ else ⟨2,Nat.prime_two⟩

theorem enumerate_at (s : Finset Nat.Primes) {i : ℕ} (hi : i<s.card) :
    enumerate s i = s.orderEmbOfFin rfl ⟨i,hi⟩ := by
  exact dif_pos hi

theorem enumerate_mem (s : Finset Nat.Primes) {i : ℕ} (hi : i<s.card) : enumerate s i∈s := by
  rw [enumerate_at s hi]
  exact s.orderEmbOfFin_mem rfl ⟨i,hi⟩

theorem enumerate_ordered (s : Finset Nat.Primes) : ordered (enumerate s) s.card := by
  intro i j hij hj
  have hi := hij.trans hj
  rw [enumerate_at s hi,enumerate_at s hj]
  exact (s.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin s.card)<⟨j,hj⟩ from hij)

theorem ordered_injective {f : Schedule} {T : ℕ} (ord : ordered f T) {n : ℕ} (hn : n≤T) :
    Set.InjOn f (range n : Finset ℕ) := by
  intro i hi j hj eq
  have ip := mem_range.mp hi
  have jp := mem_range.mp hj
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact (ord i j h (jp.trans_le hn)).ne (congrArg Subtype.val eq)
  · exact (ord j i h (ip.trans_le hn)).ne (congrArg Subtype.val eq.symm)

theorem enumerate_window (s : Finset Nat.Primes) : window (enumerate s) s.card=s := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact enumerate_mem s (mem_range.mp hj)
  · rw [window,card_image_of_injOn (ordered_injective (enumerate_ordered s) le_rfl),card_range]

def chosenSteps (q : Selection) (x : History) (n : ℕ) :=
  (range n).filter fun i => q i x=true

def chosenLengths (f : Schedule) (q : Selection) (x : History) (n : ℕ) :=
  (chosenSteps q x n).image f

theorem chosen_sum (q : Selection) (x : History) (n : ℕ) :
    selectedTotal q x n = ∑ i ∈ chosenSteps q x n, x i := by
  induction n with
  | zero => simp [selectedTotal,chosenSteps]
  | succ n ih =>
    cases h : q n x <;> simp [selectedTotal,chosenSteps,range_add_one,filter_insert,h,
      show n ∉ (range n).filter (fun i => q i x=true) by simp,ih,add_comm]

private theorem one_family_exact (s : Finset Nat.Primes) :
    ∃ B : ℕ, ∀ p>B, p.Prime → (joined s p).card=∑ i∈s,(endpoints i.val p).card := by
  obtain ⟨B,h⟩ := eventual_endpoint_sum s
  refine ⟨max B (s.sup fun i => cutoff i.val),fun p hp pp => ?_⟩
  have eq : ((joined s p).card : ℝ) = ∑ i∈s, ((endpoints i.val p).card : ℝ) := by
    rw [h p ((le_max_left ..).trans_lt hp) pp]
    apply sum_congr rfl
    intro i hi
    rw [endpoint_roots i.prop.two_le pp
      ((le_sup (f:=fun j : Nat.Primes => cutoff j.val) hi).trans_lt ((le_max_right ..).trans_lt hp))]
    rfl
  exact_mod_cast eq

theorem all_subfamilies_exact (s : Finset Nat.Primes) :
    ∃ B : ℕ, ∀ p>B, p.Prime → ∀ a⊆s, (joined a p).card=∑ i∈a,(endpoints i.val p).card := by
  choose cutoff bound using one_family_exact
  refine ⟨s.powerset.sup cutoff,fun p hp pp a ha =>
    bound a p ((le_sup (mem_powerset.mpr ha)).trans_lt hp) pp⟩

theorem every_prefix_exact (f : Schedule) (T : ℕ) (ord : ordered f T) :
    ∃ B : ℕ, ∀ p>B, p.Prime → ∀ (q : Selection) (n : ℕ), n≤T →
      let x := endpointHistory f p
      let s := chosenLengths f q x n
      (joined s p).card=selectedTotal q x n ∧
        ((Ico 1 p).image (fun j => j.factorial%p)).card+selectedTotal q x n≤p-1 := by
  obtain ⟨B,exactCount⟩ := all_subfamilies_exact (window f T)
  refine ⟨B,?_⟩
  intro p hp pp q n hn
  let x := endpointHistory f p
  let s := chosenLengths f q x n
  have st : chosenSteps q x n ⊆ range n := filter_subset ..
  have sub : s ⊆ window f T := image_subset_image (st.trans (range_mono hn))
  have eq : (joined s p).card=selectedTotal q x n := by
    rw [exactCount p hp pp s sub,chosen_sum]
    exact sum_image (fun i hi j hj e => ordered_injective ord hn (st hi) (st hj) e)
  exact ⟨eq,eq ▸ joined_deficit s p⟩

#print axioms enumerate
#print axioms enumerate_at
#print axioms enumerate_mem
#print axioms enumerate_ordered
#print axioms ordered_injective
#print axioms enumerate_window
#print axioms chosenSteps
#print axioms chosenLengths
#print axioms chosen_sum
#print axioms all_subfamilies_exact
#print axioms every_prefix_exact
end
end Erdos478.StoppedGaps
