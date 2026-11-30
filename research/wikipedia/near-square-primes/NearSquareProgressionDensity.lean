import NearSquareTailCount

/-! # Natural density of the squarefree near-square values in every progression -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

theorem localMass_bounds (d a : ℕ) (p : Nat.Primes) : 0 ≤ localMass d a p ∧ localMass d a p ≤ 1 := by
  let : NeZero (p:ℕ) := ⟨p.prop.ne_zero⟩
  have hp : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
  have hc : (goodResidues d a p).card ≤ (p:ℕ)^2 := (Finset.card_le_univ _).trans_eq (ZMod.card _)
  exact ⟨by unfold localMass; positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hc)⟩

noncomputable def density (d a : ℕ) : ℝ := ⨅ K : ℕ, mass d a (cutoff K)

theorem mass_nonneg (d a : ℕ) (P : Finset Nat.Primes) : 0 ≤ mass d a P :=
  Finset.prod_nonneg fun p _ => (localMass_bounds d a p).1

theorem mass_limit (d a : ℕ) : Tendsto (fun K => mass d a (cutoff K)) atTop (𝓝 (density d a)) := by
  apply tendsto_atTop_ciInf
  · intro i j hij
    have hsub : cutoff i ⊆ cutoff j := fun p hp => (mem_cutoff _ _).mpr (((mem_cutoff _ _).mp hp).trans hij)
    have hprod := Finset.prod_sdiff hsub (f := localMass d a)
    have hle : mass d a (cutoff j \ cutoff i) ≤ 1 :=
      Finset.prod_le_one (fun p _ => (localMass_bounds d a p).1) (fun p _ => (localMass_bounds d a p).2)
    change mass d a (cutoff j \ cutoff i) * mass d a (cutoff i) = mass d a (cutoff j) at hprod
    change mass d a (cutoff j) ≤ mass d a (cutoff i)
    rw [← hprod]
    simpa using mul_le_mul_of_nonneg_right hle (mass_nonneg d a (cutoff i))
  · exact ⟨0,fun _ ⟨k,h⟩ => h ▸ mass_nonneg d a (cutoff k)⟩

theorem dilation_ratios {d : ℕ} (hd : 0<d) (a : ℕ) :
    Tendsto (fun N : ℕ => ((d*N+a:ℕ):ℝ)/N) atTop (𝓝 (d:ℝ)) ∧
    Tendsto (fun N : ℕ => (((d*N+a).primeCounting):ℝ)/N) atTop (𝓝 0) := by
  have hratio : Tendsto (fun N : ℕ => ((d*N+a:ℕ):ℝ)/N) atTop (𝓝 (d:ℝ)) := by
    have hh := (tendsto_const_nhds (x := (d:ℝ))).add ((tendsto_const_nhds (x := (a:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    push_cast
    field_simp
  refine ⟨hratio,?_⟩
  have hinf : Tendsto (fun N : ℕ => d*N+a) atTop atTop := by
    apply tendsto_atTop_mono' _ (Eventually.of_forall (fun n => ?_)) tendsto_id
    change n ≤ d*n+a
    nlinarith [Nat.mul_le_mul_right n hd]
  have hh := (prime_fraction_zero.comp hinf).mul hratio
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hpos : (0:ℝ) < ((d*N+a:ℕ):ℝ) := by exact_mod_cast (show 0<d*N+a by positivity)
  change _ / ((d*N+a:ℕ):ℝ) * (((d*N+a:ℕ):ℝ)/N) = _
  field_simp

/-- The limit here counts the actual natural inputs in the indicated progression. -/
theorem progression_density {d : ℕ} (hd : 0<d) (a : ℕ) :
    Tendsto (fun N : ℕ => ((exactSet d a N).card : ℝ)/N) atTop (𝓝 (density d a)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have herr : Tendsto (fun K : ℕ => 2*(d:ℝ)/K) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hcut := (mass_limit d a).sub herr
    rw [sub_zero] at hcut
    obtain ⟨K,hK,hK0⟩ := (((tendsto_order.mp hcut).1 b hb).and (eventually_gt_atTop 0)).exists
    obtain ⟨hB,hpi⟩ := dilation_ratios hd a
    have he := ((hB.const_mul 2).div_const (K:ℝ)).add (hpi.const_mul 2)
    have ht := (finite_density d a (cutoff K)).sub he
    simp only [mul_zero,add_zero] at ht
    have hlow := (tendsto_order.mp ht).1 b hK
    filter_upwards [hlow] with N hn
    apply lt_of_lt_of_le hn
    have h := div_le_div_of_nonneg_right (truncation_error hd a N hK0) (Nat.cast_nonneg N)
    change _ - (2*(((d*N+a:ℕ):ℝ)/N)/K + 2*(((d*N+a).primeCounting:ℝ)/N)) ≤ _
    exact sub_le_iff_le_add.mpr (h.trans_eq (by ring))
  · intro b hb
    obtain ⟨K,hK⟩ := ((tendsto_order.mp (mass_limit d a)).2 b hb).exists
    filter_upwards [(tendsto_order.mp (finite_density d a (cutoff K))).2 b hK] with N hN
    apply lt_of_le_of_lt _ hN
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (exact_subset d a N (cutoff K))

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.localMass_bounds
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mass_nonneg
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mass_limit
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.dilation_ratios
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.progression_density
