import Green51PopularProfileLimits

/-! # The dimension profile at every polynomial representation threshold -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51TypicalGraphDoubles Green51PopularGraphDimensions
namespace Green51PolynomialPopularFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

noncomputable def polynomial_failures {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (h : ℕ) (γ ε : ℝ) :
    Finset (Cube x→Cube m) := univ.filter fun f =>
      ε≤|(popular_rank E.toAddEquiv f h:ℝ)/(Nat.log 2 n:ℝ)-max 0 (1-γ)|

theorem polynomial_thresholds (n x h : ℕ→ℕ) (E : ∀ m, Cube (n m) ≃ₗ[F] Cube (x m)×Cube m)
    (dim : ∀ m, n m=x m+m) (shapes : ∀ m, m≤x m ∧ x m≤ m+1) (hp : ∀ᶠ m in atTop, 0<h m)
    {γ ε : ℝ} (growth : Tendsto (fun m => (Nat.log 2 (h m):ℝ)/(Nat.log 2 (n m):ℝ)) atTop (𝓝 γ))
    (he : 0<ε) : Tendsto (fun m => fraction (polynomial_failures (E m) (h m) γ ε)) atTop (𝓝 0) := by
  have cent : Tendsto (fun m => max 0 (1-(Nat.log 2 (h m):ℝ)/(Nat.log 2 (n m):ℝ))) atTop (𝓝 (max 0 (1-γ))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.sub growth)
  have half := half_pos he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (normalized_profile n x E dim shapes half)
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [hp,(Metric.tendsto_nhds.mp cent) (ε/2) half] with m pos close
  apply fraction_mono
  intro f hf
  have fail := (mem_filter.mp hf).2
  let a : ℝ := (popular_rank (E m).toAddEquiv f (h m):ℝ)/(Nat.log 2 (n m):ℝ)
  let v : ℝ := max 0 (1-(Nat.log 2 (h m):ℝ)/(Nat.log 2 (n m):ℝ))
  change ε≤|a-max 0 (1-γ)| at fail
  rw [Real.dist_eq] at close
  change |v-max 0 (1-γ)|<ε/2 at close
  refine mem_filter.mpr ⟨mem_univ _,h m,pos,?_⟩
  change ε/2≤|a-v|
  linarith only [abs_sub_le a v (max 0 (1-γ)),fail,close]

theorem all_thresholds {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (dim : n=x+m)
    (large : 2^40≤n) (left : m≤x) (right : x≤ m+1) :
    ∃ B : Finset (Cube x→Cube m), fraction B≤10*((Nat.log 2 n:ℝ)+1)/(2:ℝ)^(m/2) ∧
    ∀ f∉B, ∀ h, 0<h →
      profile_value n h≤popular_rank E.toAddEquiv f h+profile_error n ∧
      popular_rank E.toAddEquiv f h≤profile_value n h+profile_error n := by
  refine ⟨all_failures E,uniform_tail E dim large left right,?_⟩
  intro f hf h hp
  have ok : ¬(profile_error n+popular_rank E.toAddEquiv f h<profile_value n h ∨
      profile_value n h+profile_error n<popular_rank E.toAddEquiv f h) := fun bad =>
    hf (mem_filter.mpr ⟨mem_univ _,h,hp,bad⟩)
  omega

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.polynomial_failures
#print axioms Green51PolynomialPopularFlats.polynomial_thresholds
#print axioms Green51PolynomialPopularFlats.all_thresholds
