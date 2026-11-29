import Erdos722ProjectiveSublines
import Erdos722RefinementDistancePacking

/-! # Independent refinement models from nested Witt subline parameters -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section

/-- Take two levels of the projective subline construction over the same prime field. -/
theorem subline_model (p a e d : ℕ) [Fact p.Prime] (ha : 0<a) (he : 0<e) (hd : 0<d)
    (q : 2≤p^a) : Nonempty (Model (Fin (((p^a)^e)^d+1)) 3 (p^a+1) ((p^a)^e+1)) := by
  obtain ⟨D,localDesign⟩ := Sublines.exists_prime_power_subline_design p a e ha he
  have master := Sublines.exists_prime_power_subline_design p (a*e) d (Nat.mul_pos ha he) hd
  rw [pow_mul] at master
  obtain ⟨M,masterDesign⟩ := master
  exact ⟨⟨M,masterDesign,D,localDesign,by omega⟩⟩

theorem five_point_model (d : ℕ) (hd : 0<d) :
    ∃ M : Model (Fin (16^d+1)) 3 5 17,
      M.pattern.card=68 ∧ M.master.card*680=(16^d+1).choose 3 ∧ M.fraction=1/91 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨M⟩ := subline_model 2 2 2 d (by decide) (by decide) hd (by decide)
  change Model (Fin (16^d+1)) 3 5 17 at M
  have size := design_size M.inner
  norm_num [Nat.choose] at size
  have b : M.pattern.card=68 := by omega
  refine ⟨M,b,?_,?_⟩
  · simpa only [Fintype.card_fin,show (17:ℕ).choose 3=680 by decide] using design_size M.design
  · norm_num [Model.fraction,b,Nat.choose]

#print axioms subline_model
#print axioms five_point_model
end
end Erdos722.BlockRefinements
