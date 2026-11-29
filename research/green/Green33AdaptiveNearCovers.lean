import Green33UniformDefectCount
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Uniform samples, adaptive inputs and disjoint pools
-/

/-! A binomial lower bound from extending the alphabet of an arbitrary word. -/
open Finset
namespace Green33AbsoluteCounting

/-- Every length-k word lies in at least one k-letter alphabet. -/
theorem words_le_choose (G : Type*) [Fintype G] [DecidableEq G] (k : ℕ) (kn : k≤Fintype.card G) :
    (Fintype.card G)^k ≤ (Fintype.card G).choose k*k^k := by
  classical
  let F := (univ : Finset G).powersetCard k
  let W (A : Finset G) := Fintype.piFinset (fun _ : Fin k => A)
  have all : (univ : Finset (Fin k→G)) ⊆ F.biUnion W := by
    intro f _
    let S := (univ : Finset (Fin k)).image f
    have size : S.card≤k := by simpa [S] using (card_image_le (s:=(univ:Finset (Fin k))) (f:=f))
    obtain ⟨A,inc,cap,sz⟩ := exists_subsuperset_card_eq (subset_univ S) size (by simpa using kn)
    exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨cap,sz⟩,Fintype.mem_piFinset.mpr fun i => inc (mem_image_of_mem f (mem_univ i))⟩
  have row (A : Finset G) (ha : A∈F) : (W A).card=k^k := by
    simp [W,Fintype.card_piFinset,(mem_powersetCard.mp ha).2]
  have h := (card_le_card all).trans card_biUnion_le
  simpa [sum_congr rfl row,F] using h

#print axioms words_le_choose
end Green33AbsoluteCounting

/-! A finite rate for the probability that a uniform k-set misses at most h sums. -/
open Finset Green33CoverCounting
open scoped Pointwise
namespace Green33AbsoluteCounting
universe v

/-- The constant is independent of the group, the order, the size budget and
the hole allowance. At critical size the numerator measures the larger of
the missing residues and the available excess, with an additive O(k) term. -/
theorem uniform_hole_probability : ∃ K : ℝ, 0<K ∧ ∀ k h : ℕ,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G], 0<k →
    let N := Fintype.card G
    let D := max h (surplus N k h)
    fraction G k h≤(K*((D:ℝ)+2*k)/N)^k := by
  obtain ⟨K,kp,count⟩ := uniform_hole_count.{v}
  refine ⟨K,kp,?_⟩
  intro k h G _ _ _ pos N D
  have kr : (0:ℝ)<k := by exact_mod_cast pos
  have np : (0:ℝ)<N := by exact_mod_cast Fintype.card_pos (α:=G)
  by_cases kn : k≤N
  · have den : (0:ℝ)<N.choose k := by exact_mod_cast Nat.choose_pos kn
    have w : (N:ℝ)^k≤(N.choose k:ℝ)*(k:ℝ)^k := by exact_mod_cast words_le_choose G k kn
    have inv : 1/(N.choose k:ℝ)≤((k:ℝ)/N)^k := by
      rw [div_pow]
      apply (div_le_div_iff₀ den (pow_pos np k)).mpr
      simpa only [one_mul,mul_one,mul_comm] using w
    change ((eligible G k h).card:ℝ)/(N.choose k:ℝ)≤_
    calc
      _ = ((eligible G k h).card:ℝ)*(1/(N.choose k:ℝ)) := by ring
      _ ≤ (K*((D:ℝ)/k+2))^k*((k:ℝ)/N)^k :=
        mul_le_mul (count k h G pos) inv (by positivity) (by positivity)
      _ = _ := by rw [←mul_pow];congr 1;field_simp
  · change ((eligible G k h).card:ℝ)/(N.choose k:ℝ)≤_
    rw [Nat.choose_eq_zero_of_lt (by omega : N<k),Nat.cast_zero,div_zero]
    positivity

#print axioms uniform_hole_probability
end Green33AbsoluteCounting

/-! Near-covering ordered samples, allowing repetitions and nonuniform laws. -/
open Finset Green33CoverCounting
open scoped Pointwise
namespace Green33AbsoluteCounting
universe v

/-- Words of k labels whose range misses at most h ordinary sums. -/
def nearWords (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k h : ℕ) :
    Finset (Fin k→G) := univ.filter fun f => let S := univ.image f; (S+S)ᶜ.card≤h

/-- An arbitrary word can repeat a label. Its range still extends to a
qualifying k-set at the same modulus. -/
theorem near_words_le (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k h : ℕ) (kn : k≤Fintype.card G) : (nearWords G k h).card≤(eligible G k h).card*k^k := by
  classical
  let F := eligible G k h
  let W (A : Finset G) := Fintype.piFinset (fun _ : Fin k => A)
  have all : nearWords G k h ⊆ F.biUnion W := by
    intro f hf
    let S := (univ : Finset (Fin k)).image f
    have near : (S+S)ᶜ.card≤h := (mem_filter.mp hf).2
    have size : S.card≤k := by simpa [S] using (card_image_le (s:=(univ:Finset (Fin k))) (f:=f))
    obtain ⟨A,inc,cap,sz⟩ := exists_subsuperset_card_eq (subset_univ S) size (by simpa using kn)
    have comp : (A+A)ᶜ⊆(S+S)ᶜ := by
      intro x hx
      exact mem_compl.mpr fun hit => (mem_compl.mp hx) ((add_subset_add inc inc) hit)
    exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨cap,sz⟩,(card_le_card comp).trans near⟩,
      Fintype.mem_piFinset.mpr fun i => inc (mem_image_of_mem f (mem_univ i))⟩
  have row (A : Finset G) (ha : A∈F) : (W A).card=k^k := by
    simp [W,Fintype.card_piFinset,(mem_powersetCard.mp (mem_filter.mp ha).1).2]
  simpa only [sum_congr rfl row,sum_const,nsmul_eq_mul,Nat.cast_id,F] using (card_le_card all).trans card_biUnion_le

/-- For any nonnegative product of k weights, even when each weight depends
on the word, a pointwise cap a on each factor bounds the entire near-covering
mass. This applies to normalized adaptive transition probabilities. -/
theorem bounded_input_mass : ∃ K : ℝ,0<K ∧ ∀ k h : ℕ,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G], 0<k → k≤Fintype.card G →
    ∀ (p : Fin k→(Fin k→G)→ℝ) (a : ℝ), 0≤a → (∀ i f,0≤p i f ∧ p i f≤a) →
    let D := max h (surplus (Fintype.card G) k h)
    ∑ f∈nearWords G k h, ∏ i,p i f ≤ (K*((D:ℝ)+2*k)*a)^k := by
  obtain ⟨K,kp,count⟩ := uniform_hole_count.{v}
  refine ⟨K,kp,?_⟩
  intro k h G _ _ _ pos kn p a ap factors D
  have kr : (0:ℝ)<k := by exact_mod_cast pos
  have rows (f : Fin k→G) : ∏ i,p i f≤a^k := by
    simpa using prod_le_prod (s:=univ) (g:=fun _ : Fin k => a) (fun i _ => (factors i f).1) (fun i _ => (factors i f).2)
  have words : ((nearWords G k h).card:ℝ) ≤ (eligible G k h).card*(k:ℝ)^k := by exact_mod_cast near_words_le G k h kn
  calc
    _ ≤ ∑ _f∈nearWords G k h,a^k := sum_le_sum fun f _ => rows f
    _ = ((nearWords G k h).card:ℝ)*a^k := by simp
    _ ≤ ((K*((D:ℝ)/k+2))^k*(k:ℝ)^k)*a^k :=
      mul_le_mul_of_nonneg_right (words.trans (mul_le_mul_of_nonneg_right (count k h G pos) (by positivity))) (pow_nonneg ap _)
    _ = _ := by rw [←mul_pow,←mul_pow];congr 1;field_simp

#print axioms near_words_le
#print axioms bounded_input_mass
end Green33AbsoluteCounting

/-! One label per disjoint pool gives an injective encoding by the output set. -/
open Finset Green33CoverCounting
open scoped Pointwise
namespace Green33AbsoluteCounting
universe v

/-- For disjoint labelled pools there is no permutation cost in passing from
words to sets. Both the pools and the modulus are arbitrary. -/
theorem pool_words_le (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k h : ℕ)
    (pool : Fin k→Finset G) (disj : ∀ i j,i≠j → Disjoint (pool i) (pool j)) :
    ((nearWords G k h)∩Fintype.piFinset pool).card≤(eligible G k h).card := by
  classical
  let W := (nearWords G k h)∩Fintype.piFinset pool
  have loc {f : Fin k→G} (hf : f∈W) (i : Fin k) : f i∈pool i :=
    Fintype.mem_piFinset.mp (mem_inter.mp hf).2 i
  have site {i j : Fin k} {x : G} (hi : x∈pool i) (hj : x∈pool j) : i=j := by
    by_contra ne
    exact disjoint_left.mp (disj i j ne) hi hj
  apply card_le_card_of_injOn (fun f : Fin k→G => univ.image f)
  · intro f hf
    have inj : Function.Injective f := fun i j eq => site (loc hf i) (eq ▸ loc hf j)
    have size : (univ.image f).card=k := by simp [card_image_of_injective _ inj]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,(mem_filter.mp (mem_inter.mp hf).1).2⟩
  · intro f hf g hg same
    funext i
    change univ.image f=univ.image g at same
    have hit : f i∈univ.image g := by rw [←same]; exact mem_image_of_mem f (mem_univ i)
    obtain ⟨j,_,eq⟩ := mem_image.mp hit
    have ij : i=j := site (loc hf i) (eq ▸ loc hg j)
    simpa only [←ij] using eq.symm

/-- Under a uniform draw from each nonempty pool, division by the product
of their cardinalities gives the exact success probability and this bound. -/
theorem disjoint_pool_frequency : ∃ K : ℝ,0<K ∧ ∀ k h : ℕ,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G],0<k →
    ∀ (pool : Fin k→Finset G) (b : ℝ),0<b → (∀ i,b≤(pool i).card) →
    (∀ i j,i≠j → Disjoint (pool i) (pool j)) →
    let D := max h (surplus (Fintype.card G) k h)
    (((nearWords G k h)∩Fintype.piFinset pool).card:ℝ)/(∏ i,(pool i).card:ℝ) ≤
      (K*((D:ℝ)/k+2)/b)^k := by
  obtain ⟨K,kp,count⟩ := uniform_hole_count.{v}
  refine ⟨K,kp,?_⟩
  intro k h G _ _ _ pos pool b bp large disj D
  have den : b^k≤(∏ i,(pool i).card:ℝ) := by
    simpa using prod_le_prod (s:=univ) (f:=fun _ : Fin k => b) (g:=fun i => (pool i).card) (fun _ _ => bp.le) (fun i _ => large i)
  have bound := (show (((nearWords G k h)∩Fintype.piFinset pool).card:ℝ)≤(eligible G k h).card by exact_mod_cast pool_words_le G k h pool disj).trans (count k h G pos)
  rw [div_pow]
  exact div_le_div₀ (by positivity) bound (pow_pos bp k) den

/-- An injectively parameterized construction with b independent choices at
each of k positions forces a budget of order bk if every output qualifies.
The encoding itself can be arbitrary. -/
theorem construction_width : ∃ K : ℝ,0<K ∧ ∀ k h b : ℕ,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G],0<k →
    ∀ enc : (Fin k→Fin b)→Finset G, Function.Injective enc →
    (∀ x,enc x∈eligible G k h) →
    let D := max h (surplus (Fintype.card G) k h)
    (b:ℝ)≤K*((D:ℝ)/k+2) := by
  obtain ⟨K,kp,count⟩ := uniform_hole_count.{v}
  refine ⟨K,kp,?_⟩
  intro k h b G _ _ _ pos enc inj good D
  let code (x : Fin k→Fin b) : eligible G k h := ⟨enc x,good x⟩
  have hi : Function.Injective code := fun _ _ eq => inj (congrArg Subtype.val eq)
  have size : b^k≤(eligible G k h).card := by simpa using Fintype.card_le_of_injective code hi
  exact le_of_pow_le_pow_left₀ pos.ne' (by positivity)
    ((show (b:ℝ)^k≤(eligible G k h).card by exact_mod_cast size).trans (count k h G pos))

#print axioms construction_width
#print axioms pool_words_le
#print axioms disjoint_pool_frequency
end Green33AbsoluteCounting
