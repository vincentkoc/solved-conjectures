import HosoyaOddPrimaryTruncations

/-! Passing finite odd auxiliary prime sets to the one-sided infinite Euler bound. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Filter Topology
open scoped Classical
noncomputable section

abbrev OddPrime := {l : Nat.Primes // Odd l.val}

private theorem factor_bounds (l : Nat.Primes) : 0≤1-fullMass l.val ∧ 1-fullMass l.val≤1 := by
  have two : (2:ℝ)≤l.val := by exact_mod_cast l.property.two_le
  have sq : (2:ℝ)≤(l.val:ℝ)^2 := by nlinarith [sq_nonneg ((l.val:ℝ)-2)]
  have size : (l.val:ℝ)≤(l.val:ℝ)^3-1 := by
    nlinarith [mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤l.val by positivity)]
  have den : 0<(l.val:ℝ)^3-1 := by linarith
  unfold fullMass
  exact ⟨sub_nonneg.mpr ((div_le_one den).mpr size),sub_le_self _ (div_nonneg (by positivity) den.le)⟩

/-- The finite survival products converge as the set ranges over all finite sets of odd primes. -/
theorem odd_product_converges :
    HasProd (fun l : OddPrime => 1-fullMass l.val.val) (∏' l : OddPrime, (1-fullMass l.val.val)) := by
  let f := fun s : Finset OddPrime => ∏ l∈s, (1-fullMass l.val.val)
  have anti : Antitone f := fun s t sub => prod_le_prod_of_subset_of_le_one sub
    (fun l _ => (factor_bounds l.val).1) (fun l _ _ => (factor_bounds l.val).2)
  have bounded : BddBelow (Set.range f) :=
    ⟨0,fun _ ⟨s,eq⟩ => eq ▸ prod_nonneg (fun l _ => (factor_bounds l.val).1)⟩
  have h : HasProd (fun l : OddPrime => 1-fullMass l.val.val) (⨅ s, f s) := tendsto_atTop_ciInf anti bounded
  rw [h.tprod_eq]; exact h

theorem finite_set_above {c : ℝ} (hc : c<1-∏' l : OddPrime, (1-fullMass l.val.val)) :
    ∃ s : Finset Nat.Primes, (∀ l∈s, Odd l.val) ∧ c<1-∏ l∈s, (1-fullMass l.val) := by
  have lim : Tendsto (fun s : Finset OddPrime => ∏ l∈s,(1-fullMass l.val.val)) atTop
      (𝓝 (∏' l : OddPrime, (1-fullMass l.val.val))) := odd_product_converges
  obtain ⟨s,hs⟩ := (((tendsto_const_nhds (x:=(1:ℝ))).sub lim).eventually_const_lt hc).exists
  let emb : OddPrime ↪ Nat.Primes := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨s.map emb,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    exact i.property
  · rw [prod_map]
    exact hs


/-- The odd-prime survival product is seven fifths of the usual Stephens constant. -/
theorem odd_euler_stephens :
    (∏' l : OddPrime, (1-fullMass l.val.val))=(7/5:ℝ)*(∏' p : Nat.Primes, (1-fullMass p.val)) := by
  let F := fun p : Nat.Primes => 1-fullMass p.val
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  let S := {p : Nat.Primes | Odd p.val}
  have eq : Sᶜ={two} := by
    ext p
    change ¬Odd p.val ↔ p=two
    constructor
    · intro no
      apply Subtype.ext
      by_contra ne
      exact no (p.property.odd_of_ne_two ne)
    · rintro rfl
      decide
  have odds : HasProd (F ∘ (↑) : S → ℝ) (∏' l : OddPrime, (1-fullMass l.val.val)) := odd_product_converges
  have even : HasProd (F ∘ (↑) : (Sᶜ : Set Nat.Primes) → ℝ) (F two) := by
    rw [eq]; exact hasProd_singleton two F
  have both := (odds.mul_compl even).tprod_eq
  have val : F two=5/7 := by norm_num [F,two,fullMass]
  rw [val] at both
  change _ = (7/5:ℝ)*∏' p, F p
  rw [both]; ring

#print axioms odd_euler_stephens

#print axioms odd_product_converges
#print axioms finite_set_above
end
end Arxiv.«2211.10788».OddHosoyaAction
