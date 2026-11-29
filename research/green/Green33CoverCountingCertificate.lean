import Green33CoverCountingGeometry
import Green33CoverCountingWords

/-! Finite certificates for two halves of an ordering of a near-covering seed. -/
open Finset Green33TranslateOverlap
open scoped Pointwise
namespace Green33CoverCounting
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A uniform upper bound for the surplus of unordered representations of any
k-set missing at most h elements in a group of order N. -/
def surplus (N k h : ℕ) := (k+1).choose 2+h-N

noncomputable def costBound (N k h t : ℕ) : ℝ :=
  256*((k:ℝ)^2+2*k-2*N+4*h)/(k:ℝ)^2 + (15/16:ℝ)^t + 2*t*(surplus N k h:ℝ)/(k:ℝ)^2

private theorem surplus_bound (A : Finset G) (h : ℕ) (near : (A+A)ᶜ.card≤h) :
    sumExcess A ≤ surplus (Fintype.card G) A.card h := by
  unfold sumExcess surplus
  rw [card_compl] at near
  omega

def seedSet {s : ℕ} (u : Fin s → G) := univ.image u

def candidate {s t : ℕ} (u : Fin s→G) (p : Fin t→G) :=
  unseen (seedSet u+seedSet u) p

omit [AddCommGroup G] [Fintype G] in
private theorem suffix_count {s r : ℕ} {A : Finset G} (e : (Fin s⊕Fin r)≃A) (X : Finset G) :
    let u (i : Fin s) : G := e (.inl i)
    let v (j : Fin r) : G := e (.inr j)
    (((A\seedSet u)\X).card + (inside X v).card) = r := by
  classical
  intro u v
  have vi : Function.Injective v := fun i j h => Sum.inr.inj (e.injective (Subtype.ext h))
  have suffix : (univ\inside X v).image v=(A\seedSet u)\X := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(e (.inr j)).property,?_⟩,?_⟩
      · intro overlap
        obtain ⟨i,_,same⟩ := mem_image.mp overlap
        have imp : (.inl i : Fin s⊕Fin r)=.inr j := e.injective (Subtype.ext same)
        cases imp
      · exact fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    · intro hx
      obtain ⟨ha,outX⟩ := mem_sdiff.mp hx
      obtain ⟨inA,outS⟩ := mem_sdiff.mp ha
      obtain ⟨z,eq⟩ := e.surjective ⟨x,inA⟩
      cases z with
      | inl i => exact False.elim (outS (mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩))
      | inr j =>
        have val : v j=x := congrArg Subtype.val eq
        refine mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun h => outX (val ▸ (mem_filter.mp h).2)⟩,val⟩
  have sc := card_sdiff_add_card_eq_card (subset_univ (inside X v))
  rw [←suffix,card_image_of_injective _ vi]
  simpa using sc

/-- Every ordering of a qualifying set gives an admissible suffix in the
weighted counting certificate. The prefix and the anchors determine the container. -/
theorem ordered_certificate {s r t m q h : ℕ} (A : Finset G) (size : A.card=s+r)
    (near : (A+A)ᶜ.card≤h) (e : (Fin s⊕Fin r)≃A)
    (apos : 0<s+r) (q4 : 4≤q) (mr : m≤r) (gap : s+r≤4*(r-m))
    (dense : Fintype.card G ≤ 8*((s+1).choose 2-surplus (Fintype.card G) (s+r) h))
    (fit : costBound (Fintype.card G) (s+r) h t ≤ 1/(q:ℝ)) :
    (fun j => (e (.inr j)).val) ∈ possible (r:=r) q m (candidate (t:=t)) (fun i => (e (.inl i)).val) := by
  classical
  let u (i : Fin s) : G := e (.inl i)
  let v (j : Fin r) : G := e (.inr j)
  let S := seedSet u
  have ui : Function.Injective u := fun i j h => Sum.inl.inj (e.injective (Subtype.ext h))
  have sz : S.card=s := by simp [S,seedSet,card_image_of_injective _ ui]
  have sub : S⊆A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e (.inl i)).property
  have excess := surplus_bound A h near
  rw [size] at excess
  have ss := subsum_loss sub
  rw [sz] at ss
  have eight : Fintype.card G ≤ 8*(S+S).card := by omega
  have np : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have d : 1/8 ≤ ((S+S).card:ℝ)/Fintype.card G := by
    apply (le_div_iff₀ np).2
    have e' : (Fintype.card G:ℝ) ≤ 8*(S+S).card := by exact_mod_cast eight
    linarith
  obtain ⟨p,_,cost⟩ := exists_seed_container sub (size ▸ apos) d t
  let X := candidate u p
  have bud : deviationBudget A ≤ ((s+r:ℕ):ℝ)^2+2*(s+r:ℕ)-2*Fintype.card G+4*h := by
    unfold deviationBudget
    rw [size]
    linarith [show ((A+A)ᶜ.card:ℝ)≤h by exact_mod_cast near]
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have kp : (0:ℝ)<(s+r:ℕ) := by exact_mod_cast apos
  rw [size] at cost
  have price : (X.card:ℝ)/Fintype.card G + (((A\S)\X).card:ℝ)/(s+r:ℕ) ≤ 1/(q:ℝ) := by
    apply le_trans cost
    apply le_trans _ fit
    unfold costBound
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bud (by norm_num)) (sq_nonneg _)) (le_refl _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast excess) (by positivity)) (sq_nonneg _))
  have small : q*X.card≤Fintype.card G := by
    have p₁ : (X.card:ℝ)/Fintype.card G ≤ 1/(q:ℝ) := (le_add_of_nonneg_right (by positivity)).trans price
    have p' := (div_le_div_iff₀ np qp).mp p₁
    exact_mod_cast (show (q:ℝ)*X.card ≤ Fintype.card G by linarith)
  have outside : 4*((A\S)\X).card ≤ s+r := by
    have p₂ : (((A\S)\X).card:ℝ)/(s+r:ℕ) ≤ 1/(q:ℝ) := (le_add_of_nonneg_left (by positivity)).trans price
    have p' := (div_le_div_iff₀ kp qp).mp p₂
    have qb : (4:ℝ)≤q := by exact_mod_cast q4
    have := mul_le_mul_of_nonneg_right qb (Nat.cast_nonneg ((A\S)\X).card (α:=ℝ))
    exact_mod_cast (show 4*(((A\S)\X).card:ℝ) ≤ (s+r:ℕ) by linarith)
  have cnt : ((A\S)\X).card+(inside X v).card=r := suffix_count e X
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,small⟩,mem_filter.mpr ⟨mem_univ _, show m≤(inside X v).card by omega⟩⟩

#print axioms ordered_certificate
end Green33CoverCounting
