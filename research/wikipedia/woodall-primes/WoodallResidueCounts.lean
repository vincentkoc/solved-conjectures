import WoodallCompleteDistribution

/-! # Finite interval bounds and density for sets of residues -/

open Finset Filter
open scoped Topology
namespace WoodallPrimes.ResidueDistribution

def hits (m a b g N : ℕ) (S : Finset (ZMod m)) : ℕ :=
  ((range N).filter (fun n => (value a b g n:ZMod m) ∈ S)).card

theorem hits_blocks {m a b g : ℕ} [NeZero m] (ha : a.Coprime m) (hg : g.Coprime m)
    (S : Finset (ZMod m)) (k : ℕ) :
    hits m a b g ((m.totient*m)*k) S = k*(S.card*m.totient) := by
  let P := m.totient*m
  let f := fun n => (value a b g n:ZMod m)
  have hone : hits m a b g P S=S.card*m.totient := by
    rw [hits,← sum_card_fiberwise_eq_card_filter (range P) S f]
    exact sum_const_nat fun r _ => complete_count ha hg r
  have hind (N : ℕ) : hits m a b g N S =
      ∑ n ∈ range N, if f n ∈ S then 1 else 0 := by
    simp [hits,f]
  rw [hind,rectangular_sum]
  change (∑ j ∈ range k, ∑ u ∈ range P, if f (u+P*j) ∈ S then 1 else 0) = _
  have hper (u j) : f (u+P*j) = f u := block_period hg u j
  simp_rw [hper,← hind,hone]
  simp

theorem hits_mono (m a b g : ℕ) (S : Finset (ZMod m)) : Monotone (fun N => hits m a b g N S) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (range_mono h))

theorem hits_error {m a b g : ℕ} [NeZero m] (ha : a.Coprime m) (hg : g.Coprime m)
    (S : Finset (ZMod m)) (N : ℕ) :
    |(hits m a b g N S:ℝ) - (N:ℝ)*S.card/m| ≤ (S.card:ℝ)*m.totient := by
  let P := m.totient*m
  let q := N/P
  have hP : 0 < P := Nat.mul_pos (Nat.totient_pos.mpr (NeZero.pos m)) (NeZero.pos m)
  have hl : P*q ≤ N := Nat.mul_div_le N P
  have hu : N ≤ P*(q+1) := by
    have h := Nat.mod_add_div N P
    have hlt := Nat.mod_lt N hP
    change N ≤ P*(N/P+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h1 := hits_mono m a b g S hl
  have h2 := hits_mono m a b g S hu
  change hits m a b g (P*q) S ≤ hits m a b g N S at h1
  change hits m a b g N S ≤ hits m a b g (P*(q+1)) S at h2
  rw [hits_blocks ha hg] at h1 h2
  have h1r : (q:ℝ)*(S.card*m.totient) ≤ hits m a b g N S := by exact_mod_cast h1
  have h2r : (hits m a b g N S:ℝ) ≤ ((q:ℝ)+1)*(S.card*m.totient) := by exact_mod_cast h2
  have hlr : ((m.totient:ℝ)*m*q)*S.card ≤ (N:ℝ)*S.card := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hl
  have hur : (N:ℝ)*S.card ≤ ((m.totient:ℝ)*m*(q+1))*S.card := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hu
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hl' : (q:ℝ)*(S.card*m.totient) ≤ (N:ℝ)*S.card/m := by
    apply (le_div_iff₀ hm).mpr; linarith only [hlr]
  have hu' : (N:ℝ)*S.card/m ≤ ((q:ℝ)+1)*(S.card*m.totient) := by
    apply (div_le_iff₀ hm).mpr; linarith only [hur]
  exact abs_le.mpr ⟨by linarith only [h1r,hu'],by linarith only [h2r,hl']⟩

theorem hit_density {m a b g : ℕ} [NeZero m] (ha : a.Coprime m) (hg : g.Coprime m)
    (S : Finset (ZMod m)) :
    Tendsto (fun N : ℕ => (hits m a b g N S:ℝ)/N) atTop (𝓝 ((S.card:ℝ)/m)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)) :
      Tendsto (fun N : ℕ => ((S.card:ℝ)*m.totient)/N) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Real.dist_eq]
  have he : (hits m a b g N S:ℝ)/N - (S.card:ℝ)/m =
      ((hits m a b g N S:ℝ)-(N:ℝ)*S.card/m)/N := by
    have hN : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  exact div_le_div_of_nonneg_right (hits_error ha hg S N) (Nat.cast_nonneg _)

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.hits_blocks
#print axioms WoodallPrimes.ResidueDistribution.hits_mono
#print axioms WoodallPrimes.ResidueDistribution.hits_error
#print axioms WoodallPrimes.ResidueDistribution.hit_density
