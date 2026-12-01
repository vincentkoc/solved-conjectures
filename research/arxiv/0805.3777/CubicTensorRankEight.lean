import CubicExteriorRankLower
import CubicExteriorEightProducts

/-! The exterior algebra on two generators realizes rank eight in complex cubic format four. -/

set_option pp.fullNames true

namespace Arxiv.«0805.3777».ExteriorRank

theorem exterior_rank_eight : exteriorHolor.cprank = 8 := by
  have h := presented_cprank exteriorHolor
  have he : entries exteriorHolor = exterior := funext fun i => funext fun j => funext (exterior_entries i j)
  rw [he] at h
  exact Nat.le_antisymm exterior_upper (exterior_lower h)

theorem rank_eight_witness : ∃ T : Holor ℂ [4,4,4], T.cprank = 8 :=
  ⟨exteriorHolor, exterior_rank_eight⟩

theorem cube_four_lower {R : ℕ} (hR : IsMaxRank [4,4,4] R) : 8 ≤ R := by
  rw [← exterior_rank_eight]
  exact hR.2 (Set.mem_range_self exteriorHolor)

theorem maximum_exists : ∃ R : ℕ, IsMaxRank [4,4,4] R ∧ 8 ≤ R := by
  let S := Set.range fun T : Holor ℂ [4,4,4] => T.cprank
  have hne : S.Nonempty := ⟨_,Set.mem_range_self exteriorHolor⟩
  have hb : S ⊆ Set.Iic 64 := by
    rintro _ ⟨T,rfl⟩
    exact Holor.cprank_upper_bound T
  have hbd : BddAbove S := ⟨64,hb⟩
  have hR : IsGreatest S (sSup S) := ⟨Nat.sSup_mem hne hbd,fun _ hx => le_csSup hbd hx⟩
  exact ⟨sSup S,hR,cube_four_lower hR⟩

#print axioms Arxiv.«0805.3777».ExteriorRank.exterior_rank_eight
#print axioms Arxiv.«0805.3777».ExteriorRank.rank_eight_witness
#print axioms Arxiv.«0805.3777».ExteriorRank.cube_four_lower
#print axioms Arxiv.«0805.3777».ExteriorRank.maximum_exists

end Arxiv.«0805.3777».ExteriorRank
