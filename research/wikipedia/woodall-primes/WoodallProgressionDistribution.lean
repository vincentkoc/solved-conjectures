import WoodallResidueCounts

/-! # Equidistribution on translated positive progressions of original Woodall indices -/

open Finset Filter
open scoped Topology
namespace WoodallPrimes.ResidueDistribution

def woodall (n : ℕ) := n*2^n-1

def progressionHits (m D A N : ℕ) (S : Finset (ZMod m)) :=
  ((range N).filter (fun i => (woodall (D*i+A):ZMod m) ∈ S)).card

theorem progression_value (D A i : ℕ) :
    value (D*2^A) (A*2^A) (2^D) i = (D*i+A)*2^(D*i+A) := by
  unfold value
  rw [pow_add,pow_mul]
  ring

theorem progression_error {m D : ℕ} [NeZero m] (hD : D.Coprime m) (h2 : Nat.Coprime 2 m)
    {A : ℕ} (hA : 0 < A) (N : ℕ) (S : Finset (ZMod m)) :
    |(progressionHits m D A N S:ℝ)-(N:ℝ)*S.card/m| ≤ (S.card:ℝ)*m.totient := by
  let T := S.map (Equiv.addRight (1:ZMod m)).toEmbedding
  have hc : T.card=S.card := Finset.card_map _
  have he : progressionHits m D A N S = hits m (D*2^A) (A*2^A) (2^D) N T := by
    unfold progressionHits hits
    congr 1
    apply filter_congr
    intro i _
    let n := D*i+A
    have hn : 0 < n := by dsimp [n]; omega
    have hp : 1 ≤ n*2^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [progression_value]
    change (↑(n*2^n-1):ZMod m) ∈ S ↔ (↑(n*2^n):ZMod m) ∈ T
    rw [Nat.cast_sub hp,Nat.cast_one]
    change _ ↔ _ ∈ S.map (Equiv.addRight (1:ZMod m)).toEmbedding
    simp only [Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · intro hh
      exact ⟨_,hh,sub_add_cancel _ _⟩
    · rintro ⟨z,hz,he⟩
      change z + 1 = _ at he
      rw [← he,add_sub_cancel_right]
      exact hz
  have h := hits_error (b:=A*2^A) (hD.mul_left (h2.pow_left A)) (h2.pow_left D) T N
  simpa only [← he,hc] using h

theorem uniform_progression_density {m D : ℕ} [NeZero m] (hD : D.Coprime m)
    (h2 : Nat.Coprime 2 m) (S : Finset (ZMod m)) (A : ℕ → ℕ) (hA : ∀ N, 0 < A N) :
    Tendsto (fun N : ℕ => (progressionHits m D (A N) N S:ℝ)/N) atTop (𝓝 ((S.card:ℝ)/m)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)) :
      Tendsto (fun N : ℕ => ((S.card:ℝ)*m.totient)/N) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Real.dist_eq]
  have he : (progressionHits m D (A N) N S:ℝ)/N - (S.card:ℝ)/m =
      ((progressionHits m D (A N) N S:ℝ)-(N:ℝ)*S.card/m)/N := by
    have hN : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  exact div_le_div_of_nonneg_right (progression_error hD h2 (hA N) N S) (Nat.cast_nonneg _)

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.progression_value
#print axioms WoodallPrimes.ResidueDistribution.progression_error
#print axioms WoodallPrimes.ResidueDistribution.uniform_progression_density
