import Green39ProgressionSliceSandwich

/-!
# Transferring a threshold for a monotone statistic to the exact sample size

The costs are a second-moment deviation of the statistic and a second-moment deviation of
the number of sampled sites. The two bounds use the low and high sampling densities respectively.
-/

open Finset Real Green39WeightedSubsetAverage Green39ForcedBernoulliSampling
open Green39SampleSizeDeviation Green39IndependentHitting Green39IndependentSliceProbability
open Green39ProgressionSliceSandwich
open scoped Classical

namespace Green39SliceTailTransfer

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem tail (f : Finset X → ℝ) {p q : ℝ} (pp : 0≤p) (qp : 0≤q) (g d : ℝ)
    (dp : 0<d) (P : Finset X → Prop) (hit : ∀ A,P A → d^2≤(f A-g)^2) :
    avg p q univ (fun A => mark (P A)) ≤ avg p q univ (fun A => (f A-g)^2)/d^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos dp)).mpr
  have eq := linear p q (d^2) 0 univ (fun A => mark (P A)) (fun _ => (0:ℝ))
  rw [mul_comm]
  simp only [zero_mul,add_zero] at eq
  rw [←eq]
  apply avg_mono pp qp;intro A _
  by_cases yes : P A
  · simpa [mark,yes] using hit A yes
  · simp [mark,yes,sq_nonneg]

private theorem comp (P : Finset X → Prop) {p q : ℝ} (norm : p+q=1) :
    avg p q univ (fun A => mark (P A))+avg p q univ (fun A => mark (¬P A))=1 := by
  have eq := linear p q 1 1 univ (fun A => mark (P A)) (fun A => mark (¬P A))
  simp only [one_mul] at eq
  rw [←eq,←constant norm (univ : Finset X) 1]
  apply congr_avg
  intro A _;by_cases h : P A <;> simp [mark,h]

theorem below (f : Finset X → ℝ) (incr : ∀ A B,A⊆B → f A≤f B) {k : ℕ} (fit : k≤Fintype.card X)
    {p q : ℝ} (pp : 0≤p) (qp : 0≤q) (norm : p+q=1) {x g : ℝ} (gap : x<g)
    (lower : (Fintype.card X:ℝ)*p<k) :
    let n : ℝ := Fintype.card X
    1-chance (fun A => x≤f A) k ≤ avg p q univ (fun A => (f A-g)^2)/(g-x)^2+n*p*q/(k-n*p)^2 := by
  intro n
  let P := fun A => x≤f A
  have mix := (sandwich P (fun A B ab h => h.trans (incr A B ab)) fit norm pp qp).1
  have t := tail f pp qp g (g-x) (sub_pos.mpr gap) (fun A => ¬P A) (fun A miss => by
    have lt : f A<x := lt_of_not_ge miss
    have m := pow_le_pow_left₀ (sub_pos.mpr gap).le (by linarith only [lt] : g-x≤g-f A) 2
    nlinarith only [m])
  have npos : 0<(k:ℝ)-n*p := sub_pos.mpr lower
  have z := squared_tail norm pp qp (univ : Finset X) (fun A => k<A.card) ((k:ℝ)-n*p) (by
    intro A _ h
    rw [card_univ]
    exact pow_le_pow_left₀ npos.le (sub_le_sub_right (Nat.cast_le.mpr h.le) _) _)
  rw [card_univ] at z
  have z' : avg p q univ (fun A : Finset X => mark (k<A.card))≤n*p*q/(k-n*p)^2 :=
    (le_div_iff₀ (sq_pos_of_pos npos)).mpr (by rw [mul_comm];exact z)
  have c := comp P norm
  change 1-chance P k ≤ _
  linarith only [mix,c,t,z']

theorem above (f : Finset X → ℝ) (incr : ∀ A B,A⊆B → f A≤f B) {k : ℕ} (fit : k≤Fintype.card X)
    {p q : ℝ} (pp : 0≤p) (qp : 0≤q) (norm : p+q=1) {x g : ℝ} (gap : g<x)
    (upper : (k:ℝ)<(Fintype.card X:ℝ)*p) :
    let n : ℝ := Fintype.card X
    chance (fun A => x≤f A) k ≤ avg p q univ (fun A => (f A-g)^2)/(x-g)^2+n*p*q/(n*p-k)^2 := by
  intro n
  let P := fun A => x≤f A
  have mix := (sandwich P (fun A B ab h => h.trans (incr A B ab)) fit norm pp qp).2
  have t := tail f pp qp g (x-g) (sub_pos.mpr gap) P (fun A yes =>
    pow_le_pow_left₀ (sub_pos.mpr gap).le (sub_le_sub_right yes _) _)
  have npos : 0<n*p-(k:ℝ) := sub_pos.mpr upper
  have z := squared_tail norm pp qp (univ : Finset X) (fun A => A.card<k) (n*p-(k:ℝ)) (by
    intro A _ h;rw [card_univ]
    have m := pow_le_pow_left₀ npos.le (sub_le_sub_left (Nat.cast_le.mpr h.le) (n*p)) 2
    dsimp [n] at *;nlinarith only [m])
  rw [card_univ] at z
  have z' : avg p q univ (fun A : Finset X => mark (A.card<k))≤n*p*q/(n*p-k)^2 :=
    (le_div_iff₀ (sq_pos_of_pos npos)).mpr (by rw [mul_comm];exact z)
  exact mix.trans (add_le_add t z')

#print axioms below
#print axioms above

end Green39SliceTailTransfer
