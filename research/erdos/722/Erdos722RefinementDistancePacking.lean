import Erdos722CanonicalRefinementTail
import Erdos722RefinementOrbitCover

/-! # A finite packing bound after every relabelling of the full point set -/
namespace Erdos722.BlockRefinements.Model
open Finset Real Erdos722.RefinementPacking
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

private theorem weighted_union {I A : Type*} [DecidableEq A] (S : Finset I) (F : I → Finset A)
    {α B : ℝ} (pos : 0≤α) (cap : ∀ i∈S,((F i).card:ℝ)*α≤B) :
    ((S.biUnion F).card:ℝ)*α≤(S.card:ℝ)*B := by
  have h : ((S.biUnion F).card:ℝ)≤∑ i∈S,((F i).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=S) (t:=F))
  calc _ ≤ (∑ i∈S,((F i).card:ℝ))*α := mul_le_mul_of_nonneg_right h pos
       _ = ∑ i∈S,((F i).card:ℝ)*α := sum_mul _ _ _
       _ ≤ ∑ _i∈S,B := sum_le_sum cap
       _ = _ := by simp

def near (θ : ℝ) (T : Finset (Finset V)) : Finset M.Word := by
  classical
  exact univ.filter fun w => θ*((M.master.card:ℝ)*M.pattern.card) ≤ (M.blocks w ∩ T).card

def orbitBall (θ : ℝ) (w : M.Word) := (univ : Finset (Equiv.Perm V)).biUnion
  (fun g => M.near θ (relabel g (M.blocks w)))

theorem mem_ball (θ : ℝ) (u w : M.Word) :
    u∈M.orbitBall θ w ↔ ∃ g : Equiv.Perm V,
      θ*((M.master.card:ℝ)*M.pattern.card)≤(M.blocks u ∩ relabel g (M.blocks w)).card := by
  classical
  simp [orbitBall,near]

theorem orbit_volume {θ s : ℝ} (hs : 0≤s) (b : 0<M.pattern.card) (km : k≤m) (w : M.Word) :
    ((M.orbitBall θ w).card:ℝ)*exp (s*(θ*M.master.card)) ≤
       Fintype.card (Equiv.Perm V)*(Fintype.card (Equiv.Perm (Fin m))*(1+(exp s-1)*M.fraction))^M.master.card := by
  classical
  unfold orbitBall
  rw [←card_univ (α:=Equiv.Perm V)]
  apply weighted_union _ _ (exp_pos _).le
  intro g _
  apply M.target_tail (relabel_design (M.ordinary w) g) b km hs
  intro u hu
  exact (mem_filter.mp hu).2

/-- The packed words give actual Steiner systems; distinct words in the pack remain separated under every point permutation. -/
theorem distance_packing {θ s : ℝ} (hs : 0≤s) (θle : θ≤1) (b : 0<M.pattern.card) (km : k≤m) :
    ∃ W : Finset M.Word,
      (∀ u∈W,(M.blocks u).IsBlockDesign t k) ∧
      (∀ u∈W,∀ w∈W,u≠w → ∀ g : Equiv.Perm V,
        ((M.blocks u ∩ relabel g (M.blocks w)).card:ℝ)<θ*((M.master.card:ℝ)*M.pattern.card)) ∧
      (Fintype.card M.Word:ℝ)*exp (s*(θ*M.master.card)) ≤
       (W.card:ℝ)*(Fintype.card (Equiv.Perm V)*
         (Fintype.card (Equiv.Perm (Fin m))*(1+(exp s-1)*M.fraction))^M.master.card) := by
  classical
  have self (w : M.Word) : w∈M.orbitBall θ w := by
    apply (M.mem_ball θ w w).mpr
    refine ⟨Equiv.refl _,?_⟩
    have e : relabel (Equiv.refl V) (M.blocks w)=M.blocks w := by ext C; simp [relabel]
    rw [e,inter_self,M.size,Nat.cast_mul]
    exact mul_le_of_le_one_left (by positivity) θle
  have symm (u w : M.Word) (h : u∈M.orbitBall θ w) : w∈M.orbitBall θ u := by
    obtain ⟨g,le⟩ := (M.mem_ball θ u w).mp h
    exact (M.mem_ball θ w u).mpr ⟨g.symm,by simpa only [←common_relabel (M.blocks u) (M.blocks w) g] using le⟩
  obtain ⟨W,far,cover⟩ := maximal_cover (M.orbitBall θ) self symm
  refine ⟨W,fun w _ => M.ordinary w,?_,?_⟩
  · intro u hu w hw ne g
    exact lt_of_not_ge fun h => far u hu w hw ne ((M.mem_ball θ u w).mpr ⟨g,h⟩)
  · have bound := weighted_union W (M.orbitBall θ) (exp_pos (s*(θ*M.master.card))).le
        (fun w _ => M.orbit_volume hs b km w)
    simpa only [cover,card_univ] using bound

#print axioms distance_packing
end
end Erdos722.BlockRefinements.Model
