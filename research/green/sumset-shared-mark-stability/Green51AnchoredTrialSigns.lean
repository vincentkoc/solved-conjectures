import Green51AnchoredMatchingTrials

/-! # Detection of a shared coordinate by two marked blocks -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51SharedMarkStability Green51PrivateMatchingMixing
open scoped BigOperators
namespace Green51MatchingCycleProbes

def meanSign (H : Finset Edge) (m : Test) : ℚ := 𝔼 j : Fin 6,sampleSign H (alternatives m j)

theorem absolute_mean (H : Finset Edge) (m : Test) : |meanSign H m|≤1 := by
  have finite_bound : ∀ f : Fin 6 → Bool, |𝔼 j : Fin 6,if f j then (-1:ℚ) else 1|≤1 := by decide +kernel
  exact finite_bound (fun j => sees H (alternatives m j))

theorem star_alternatives (v : Site) (m : Test) (ok : Sound m) :
    |meanSign (starAt v) m|≤2/3 ∨ (meanSign (starAt v) m=-1 ∧ focusSet m=∅) := by
  have finite_bound : ∀ f : Fin 6 → Bool, f 0=true → (∃ j,f j=false) →
      |𝔼 j : Fin 6,if f j then (-1:ℚ) else 1|≤2/3 := by decide +kernel
  cases m with
  | triple u => exact Or.inl (star_trial_sign v u)
  | anchored s =>
    let f (j : Fin 6) := sees (starAt v) (alternatives (.anchored s) j)
    have first : f 0=true := by change sees (starAt v) (matching 0)=true;simp [sees,star_on_perfect]
    by_cases missing : ∃ j,f j=false
    · exact Or.inl (finite_bound f first missing)
    · have every (j : Fin 6) : f j=true := by cases eq : f j <;> simp_all
      have total : meanSign (starAt v) (.anchored s)=-1 := by
        change (𝔼 j : Fin 6,if f j then (-1:ℚ) else 1)=-1
        simp [every,Fintype.expect_const]
      refine Or.inr ⟨total,?_⟩
      cases s with
      | fixed M => rfl
      | cycle w =>
        obtain ⟨i,clear⟩ := cycle_varies w ok (starAt v)
        exact (missing ⟨i.succ,clear⟩).elim

theorem marked_mean (m : Test) (H : Finset Edge) (hit : sampleSign H (focusSet m)=-1) :
    meanSign H m≤2/3 := by
  rcases probe_slot m with empty|⟨j,eq⟩
  · norm_num [empty,sampleSign,sees] at hit
  · have yes : sees H (alternatives m j)=true := by
      cases h : sees H (alternatives m j) <;> norm_num [eq,sampleSign,h] at *
    have finite_bound : ∀ f : Fin 6 → Bool, (∃ i,f i=true) →
        (𝔼 i : Fin 6,if f i then (-1:ℚ) else 1)≤2/3 := by decide +kernel
    exact finite_bound (fun i => sees H (alternatives m i)) ⟨j,yes⟩

theorem pair_floor (a b : Test) (ha : Sound a) (H J : Finset Edge) (full : FullStar H)
    (touch : sampleSign H (focusSet a)*sampleSign J (focusSet b)=-1) :
    -(2/3:ℚ)≤ meanSign H a*meanSign J b := by
  obtain ⟨v,rfl⟩ := full
  rcases star_alternatives v a ha with bound|⟨eq,empty⟩
  · have h := mul_le_mul bound (absolute_mean J b) (abs_nonneg _) (by norm_num : (0:ℚ)≤2/3)
    rw [←abs_mul,mul_one] at h
    exact (abs_le.mp h).1
  · have unit : sampleSign (starAt v) (focusSet a)=1 := by simp [empty,sampleSign,sees]
    rw [unit,one_mul] at touch
    rw [eq]
    linarith [marked_mean b J touch]

theorem special_floor {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → Finset Edge)
    (m : ι → Test) (admitTest : ∀ b,Sound (m b)) (special : Special H)
    (touch : (∏ i,sampleSign (H i) (focusSet (m i)))=-1) :
    -(2/3:ℚ)≤∏ i,meanSign (H i) (m i) := by
  obtain ⟨i,j,ij,_,_,full,other⟩ := special
  have reduce (f : ι → ℚ) (one : ∀ b,b≠i → b≠j → f b=1) : (∏ b,f b)=f i*f j := by
    rw [←mul_prod_erase univ _ (mem_univ i)]
    congr 1
    exact prod_eq_single j (fun b hb n => one b (mem_erase.mp hb).1 n) (by simp [ij.symm])
  rw [reduce _ (fun b bi bj => by simp [other b bi bj,sampleSign,sees])] at touch
  rw [reduce _ (fun b bi bj => by simp [other b bi bj,meanSign,sampleSign,sees,Fintype.expect_const])]
  rcases full with h|h
  · exact pair_floor _ _ (admitTest i) _ _ h touch
  · rw [mul_comm] at touch ⊢
    exact pair_floor _ _ (admitTest j) _ _ h touch

end Green51MatchingCycleProbes

#print axioms Green51MatchingCycleProbes.absolute_mean
#print axioms Green51MatchingCycleProbes.star_alternatives
#print axioms Green51MatchingCycleProbes.marked_mean
#print axioms Green51MatchingCycleProbes.pair_floor
#print axioms Green51MatchingCycleProbes.special_floor
