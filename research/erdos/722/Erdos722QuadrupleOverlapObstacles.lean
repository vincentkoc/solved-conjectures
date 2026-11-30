import Erdos722SubcriticalPackingConverse
import Erdos722NormalizedSubsetCounts
import Erdos722RefinementBlockCounts
import Erdos722QuadrupleSpectrum

/-! Optimal overlap exponent, complete prescribed systems, unconditional
dense partial systems, and the exact Steiner quadruple spectrum. -/
namespace Erdos722.UnavoidableOverlap
open Finset Equiv Filter BlockRefinements CriticalOrbitPacking
open scoped Classical Topology
noncomputable section

theorem choose_lower_scale (j : ℕ) :
    ∀ᶠ v : ℕ in atTop,(v:ℝ)^j≤(2*(j.factorial:ℝ))*v.choose j := by
  have pos : 0<(j.factorial:ℝ) := by positivity
  have lim := HigherRegularPacking.normalized_shifted_choose 0 j
  have bound := lim.eventually_const_lt (show 1/(2*(j.factorial:ℝ))<1/(j.factorial:ℝ) by
    exact one_div_lt_one_div_of_lt pos (by linarith))
  filter_upwards [bound,eventually_gt_atTop 0] with v h hv
  simp only [Nat.sub_zero] at h
  have pv : 0<(v:ℝ)^j := by positivity
  have z := (div_lt_div_iff₀ (show 0<2*(j.factorial:ℝ) by positivity) pv).mp h
  linarith

theorem packing_point_bound {v k r : ℕ} {D : Finset (Finset (Fin v))} (p : packing r k D) (rk : r≤k) :
    D.card≤v^r := by
  have compat : compatible (rankConflict r) D := fun A ha B hb ne => (p.2 A ha B hb ne).not_ge
  have all : D.filter (fun A => rankConflict r A univ)=D := by
    apply filter_true_of_mem
    intro A ha
    simpa [rankConflict,p.1 A ha] using rk
  have bound := target_degree D compat univ
  rw [all,card_univ,Fintype.card_fin] at bound
  exact bound.trans (Nat.choose_le_pow v r)

theorem minimum_overlap_upper {r k : ℕ} (rk : r≤k) (kr : k≤2*r) :
    ∀ᶠ v : ℕ in atTop,∀ D E : Finset (Finset (Fin v)),packing r k D → packing r k E →
    ∃ g : Perm (Fin v),((E∩transport g.toEmbedding D).card:ℝ)≤
      2*(k.factorial:ℝ)*(v:ℝ)^(2*r-k) := by
  filter_upwards [choose_lower_scale k,eventually_ge_atTop k] with v denom fit
  intro D E p e
  let f (g : Perm (Fin v)) : ℝ := (E∩transport g.toEmbedding D).card
  obtain ⟨g,lower⟩ := Finite.exists_min f
  obtain ⟨h,upper⟩ := Finite.exists_max f
  have pc := Nat.choose_pos fit
  have avg := (mean_interval E D e.1 p.1 (by simpa using pc) (fun i => ⟨lower i,upper i⟩)).1
  simp only [Fintype.card_fin,meanIntersection] at avg
  refine ⟨g,avg.trans ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast pc)).mpr
  have cd : (D.card:ℝ)≤(v:ℝ)^r := by exact_mod_cast packing_point_bound p rk
  have ce : (E.card:ℝ)≤(v:ℝ)^r := by exact_mod_cast packing_point_bound e rk
  calc
    (D.card:ℝ)*E.card ≤ (v:ℝ)^r*(v:ℝ)^r := by gcongr
    _ = (v:ℝ)^(2*r-k)*(v:ℝ)^k := by rw [←pow_add,←pow_add];congr 1;omega
    _ ≤ (v:ℝ)^(2*r-k)*(2*(k.factorial:ℝ)*v.choose k) := by gcongr
    _ = _ := by ring

theorem complete_prescribed_converse {r k : ℕ} (rk : r≤k) (range : k+2≤2*r) {ε : ℝ} (he : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r k →
      ∃ E,overlapBarrier (r:=r) (k:=k) D E c ε := by
  let L : ℝ := 2*(r.factorial:ℝ)*k.choose r
  have pL : 0<L := by dsimp [L];exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos rk)
  obtain ⟨c,pos,h⟩ := subcritical_packing_converse rk range (inv_pos.mpr pL) he
  refine ⟨c,pos,?_⟩
  filter_upwards [choose_lower_scale r,h] with v lb hh
  intro D design
  have size := design_size design
  simp only [Fintype.card_fin] at size
  have cast : (D.card:ℝ)*k.choose r=v.choose r := by exact_mod_cast size
  have pack : packing r k D := ⟨design.1,fun A ha B hb ne => lt_of_not_ge
    (fun h => ne (unique_carrier design h ha hb inter_subset_left inter_subset_right))⟩
  apply hh D pack
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ pL).mpr
  dsimp [L]
  rw [←cast] at lb
  linarith

theorem extend_prescribed_seed {r k : ℕ} (rk : r≤k) (range : k+2≤2*r) {ε : ℝ} (he : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∀ S : Finset (Finset (Fin v)),packing r k S →
      ∃ D E,S⊆D ∧ packing r k D ∧ c*(v:ℝ)^r≤D.card ∧ overlapBarrier (r:=r) (k:=k) D E c ε := by
  let L : ℝ := 2*(r.factorial:ℝ)*(k.choose r:ℝ)^2
  have pc : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have pL : 0<L := by dsimp [L];positivity
  obtain ⟨c,pos,h⟩ := subcritical_packing_converse rk range (inv_pos.mpr pL) he
  refine ⟨min c L⁻¹,lt_min pos (inv_pos.mpr pL),?_⟩
  filter_upwards [choose_lower_scale r,eventually_ge_atTop k,h] with v lb fit hh
  intro S seed
  obtain ⟨D,sub,pack,count⟩ := dense_extension rk (by simpa using fit) seed
  simp only [Fintype.card_fin] at count
  have ct : (v.choose r:ℝ)≤D.card*(k.choose r:ℝ)^2 := by exact_mod_cast count
  have ld : L⁻¹*(v:ℝ)^r≤D.card := by
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ pL).mpr
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_left ct (show 0≤2*(r.factorial:ℝ) by positivity)]
  obtain ⟨E,ep,es,all⟩ := hh D pack ld
  refine ⟨D,E,sub,pack,(mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ld,ep,
    (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans es,?_⟩
  intro g
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (all g).1,(all g).2⟩

theorem quadruple_overlap_obstacles {ε : ℝ} (he : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,(v%6=2 ∨ v%6=4) →
      (∃ D : Finset (Finset (Fin v)),D.IsBlockDesign 3 4) ∧
      ∀ D : Finset (Finset (Fin v)),D.IsBlockDesign 3 4 →
        ∃ E,overlapBarrier (r:=3) (k:=4) D E c ε := by
  obtain ⟨c,pos,h⟩ := complete_prescribed_converse (r:=3) (k:=4) (by decide) (by decide) he
  refine ⟨c,pos,?_⟩
  filter_upwards [h] with v hh hv
  exact ⟨Fourfold.admissible_quadruples v hv,hh⟩

#print axioms choose_lower_scale
#print axioms minimum_overlap_upper
#print axioms complete_prescribed_converse
#print axioms extend_prescribed_seed
#print axioms quadruple_overlap_obstacles
end
end Erdos722.UnavoidableOverlap
