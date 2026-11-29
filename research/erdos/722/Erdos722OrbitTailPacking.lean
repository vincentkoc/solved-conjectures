import Erdos722SeparatedRefinementFamilies
import Erdos722PartitionTail

/-! # Converting a matching-based orbit tail into a family of canonical designs -/
namespace Erdos722.BlockRefinements.Model
open Finset Equiv Real Erdos722.RefinementPacking
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

private theorem cover_cost {I X : Type*} [DecidableEq X] (S : Finset I) (F : I → Finset X)
    {a K : ℝ} (ha : 0≤a) (cap : ∀ i∈S,((F i).card:ℝ)*a≤K) :
    ((S.biUnion F).card:ℝ)*a≤S.card*K := by
  have sumCap := sum_le_sum cap
  rw [←sum_mul] at sumCap
  simp only [sum_const,nsmul_eq_mul] at sumCap
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_biUnion_le (s:=S) (t:=F))) ha).trans sumCap

/-- A generic orbit-volume estimate can be used with the same maximal packing on actual designs. -/
theorem family_of_ball_bound {θ a K : ℝ} (θle : θ≤1) (ha : 0≤a)
    (cap : ∀ w : M.Word,((M.orbitBall θ w).card:ℝ)*a≤K) :
    ∃ F,M.Separated θ F ∧ (Fintype.card M.Word:ℝ)*a≤F.card*K := by
  classical
  have self (w : M.Word) : w∈M.orbitBall θ w := by
    apply (M.mem_ball θ w w).mpr
    refine ⟨Equiv.refl _,?_⟩
    have identity : relabel (Equiv.refl V) (M.blocks w)=M.blocks w := by ext B;simp [relabel]
    rw [identity,inter_self,M.size,Nat.cast_mul]
    exact mul_le_of_le_one_left (by positivity) θle
  have symm (u w : M.Word) (h : u∈M.orbitBall θ w) : w∈M.orbitBall θ u := by
    obtain ⟨g,le⟩ := (M.mem_ball θ u w).mp h
    exact (M.mem_ball θ w u).mpr ⟨g.symm,by simpa only [←common_relabel (M.blocks u) (M.blocks w) g] using le⟩
  obtain ⟨W,far,cover⟩ := maximal_cover (M.orbitBall θ) self symm
  have inj : Set.InjOn M.blocks W := by
    intro u hu w hw eq
    by_contra ne
    apply far u hu w hw ne
    apply (M.mem_ball θ u w).mpr
    simpa only [eq] using (M.mem_ball θ w w).mp (self w)
  refine ⟨W.image M.blocks,⟨?_,?_⟩,?_⟩
  · intro H hH
    obtain ⟨w,_,rfl⟩ := mem_image.mp hH
    exact ⟨M.ordinary w,⟨w,rfl⟩⟩
  · intro H hH K hK ne g
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hH
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hK
    exact lt_of_not_ge fun le => far u hu w hw (fun eq => ne (congrArg M.blocks eq)) ((M.mem_ball θ u w).mpr ⟨g,le⟩)
  · have bound := cover_cost W (M.orbitBall θ) ha (fun w _ => cap w)
    simpa only [cover,card_univ,card_image_of_injOn inj] using bound

/-- An absolute overlap threshold and an integer matching partition yield a labelled packing bound. -/
theorem matched_family {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (c : Finset (Fin m) → C) {s u L : ℕ} (ks : k≤s) (room : k*u+s≤m)
    (shape : ∀ i,let S := M.pattern.filter fun B => c B=i
                 S.card≤u ∧ (S:Set (Finset (Fin m))).PairwiseDisjoint id)
    {θ z : ℝ} (hz : 0≤z) (θle : θ≤1)
    (threshold : (Fintype.card C:ℝ)*L≤θ*((M.master.card:ℝ)*M.pattern.card)) :
    ∃ F,M.Separated θ F ∧ (1+z)^L ≤
      (F.card:ℝ)*(Fintype.card V).factorial*Fintype.card C*
          (1+z/((s-t).choose (k-t):ℝ))^(u*M.master.card) := by
  classical
  let A := (Fintype.card (Perm (Fin m)):ℝ)
  let B := (1+z/((s-t).choose (k-t):ℝ))
  let b := (Fintype.card C:ℝ)*(A*B^u)^M.master.card
  have pos : 0≤(1+z)^L := pow_nonneg (by linarith) _
  have cap (w : M.Word) : ((M.orbitBall θ w).card:ℝ)*(1+z)^L≤Fintype.card (Perm V)*b := by
    unfold orbitBall
    rw [←card_univ (α:=Perm V)]
    apply cover_cost _ _ pos
    intro g _
    apply M.partition_tail c ks room shape (relabel_design (M.ordinary w) g) hz
    intro v hv
    exact_mod_cast (threshold.trans (mem_filter.mp hv).2)
  obtain ⟨F,sep,bound⟩ := M.family_of_ball_bound θle pos cap
  refine ⟨F,sep,?_⟩
  have words : (Fintype.card M.Word:ℝ)=A^M.master.card := by simp [Word,A]
  rw [words,Fintype.card_perm] at bound
  dsimp only [b] at bound
  rw [mul_pow,←pow_mul] at bound
  apply le_of_mul_le_mul_left (a:=A^M.master.card) _ (pow_pos (by dsimp [A];exact_mod_cast Fintype.card_pos) _)
  change A^M.master.card*(1+z)^L≤A^M.master.card*(_*B^_)
  linarith only [bound]

#print axioms family_of_ball_bound
#print axioms matched_family
end
end Erdos722.BlockRefinements.Model
