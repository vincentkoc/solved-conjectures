import Green51RootedOmissionMoments
import Green51OmissionMomentScales

/-! # Uniform inclusion probabilities for a finite set of growing sites -/

open scoped Pointwise

open Finset Filter Real
open scoped Classical BigOperators Topology
namespace Green51BalancedOmissions

def uniform_inclusions {X ι : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (ι n)]
    (U : ∀ n,Finset (ι n)) (D : ∀ n,X n → Finset (ι n)) (lam : ℝ) : Prop :=
  ∀ r : ℕ,∃ lo hi : ℕ → ℝ,Tendsto lo atTop (𝓝 (lam^r)) ∧ Tendsto hi atTop (𝓝 (lam^r)) ∧
    ∀ᶠ n in atTop,∀ J∈(U n).powersetCard r,
      lo n ≤ ((U n).card:ℝ)^r*event_mean (fun x => J⊆D n x) ∧
      ((U n).card:ℝ)^r*event_mean (fun x => J⊆D n x) ≤ hi n

theorem shifted_choose (b j : ℕ) :
    Tendsto (fun m : ℕ => ((m-b).choose j:ℝ)/(m:ℝ)^j) atTop (𝓝 (1/(j.factorial:ℝ))) := by
  have top : Tendsto (fun m : ℕ => m-b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    exact (eventually_ge_atTop (c+b)).mono (fun _ h => by omega)
  have frac : Tendsto (fun m : ℕ => ((m-b:ℕ):ℝ)/(m:ℝ)) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x:=(b:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub z
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (b+1)] with m hm
    rw [Nat.cast_sub (show b≤ m by omega)]
    have nz : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
    field_simp
  have lim := ((choose_normalized j).comp top).mul (frac.pow j)
  rw [one_pow,mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (b+1)] with m hm
  have hz : ((m-b:ℕ):ℝ)≠0 := by exact_mod_cast (show m-b≠0 by omega)
  dsimp
  rw [div_pow]
  field_simp

theorem rooted_terms_bounds {X ι : Type*} [Fintype X] [DecidableEq ι]
    (U S : Finset ι) (D : X → Finset ι) (sub : S⊆U) (j : ℕ) (lo hi : ℝ)
    (bound : ∀ J∈U.powersetCard (S.card+j),lo ≤ (U.card:ℝ)^(S.card+j)*event_mean (fun x => J⊆D x) ∧
      (U.card:ℝ)^(S.card+j)*event_mean (fun x => J⊆D x) ≤ hi) :
    (((U.card-S.card).choose j:ℕ):ℝ)*lo ≤ (U.card:ℝ)^(S.card+j)*rooted_moment U S D j ∧
    (U.card:ℝ)^(S.card+j)*rooted_moment U S D j ≤ (((U.card-S.card).choose j:ℕ):ℝ)*hi := by
  classical
  let F := (U\S).powersetCard j
  have each (J : Finset ι) (mem : J∈F) : S∪J∈U.powersetCard (S.card+j) := by
    obtain ⟨js,sz⟩ := mem_powersetCard.mp mem
    have dis : Disjoint S J := disjoint_left.mpr (fun x hx hj => (mem_sdiff.mp (js hj)).2 hx)
    exact mem_powersetCard.mpr ⟨union_subset sub (fun x hx => (mem_sdiff.mp (js hx)).1),
      (card_union_of_disjoint dis).trans (by rw [sz])⟩
  have l := sum_le_sum (s:=F) (fun J h => (bound _ (each J h)).1)
  have u := sum_le_sum (s:=F) (fun J h => (bound _ (each J h)).2)
  unfold rooted_moment
  rw [mul_sum]
  simpa only [F,sum_const,nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset sub] using And.intro l u

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.uniform_inclusions
#print axioms Green51BalancedOmissions.shifted_choose
#print axioms Green51BalancedOmissions.rooted_terms_bounds
