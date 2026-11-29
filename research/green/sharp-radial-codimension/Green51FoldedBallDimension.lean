import Green51ParallelFlatExtension
import Green51RadialSumsets

/-! # An upper dimension bound for a ball of even words together with its antipodes -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Green53ParityThreshold Green50Sharp Green51SymmetricLayers
open scoped Pointwise Classical

def Envelope {n : ℕ} (s : ℕ) (D : Finset (𝔽₂ n)) : Prop := ∀ z ∈ D,
  (2 ∣ (supp z).card ∧ (supp z).card ≤ 2*s) ∨ (¬2 ∣ (supp z).card ∧ n-(supp z).card ≤ 2*s)

theorem envelope_rank {n s : ℕ} {D : Finset (𝔽₂ n)} (env : Envelope s D) :
    maxCosetDim F (𝔽₂ n) (D : Set (𝔽₂ n)) ≤ 2*s+1 := by
  refine csSup_le ⟨0,⊥,by simp,by simp⟩ ?_
  rintro _ ⟨S,inside,rfl⟩
  by_cases bot : S=⊥
  · rw [bot, AffineSubspace.direction_bot]; simp
  obtain ⟨p,hp⟩ := (AffineSubspace.nonempty_iff_ne_bot S).mpr bot
  let f := parityMap n
  let K := S.direction ⊓ f.ker
  have bound := Submodule.finrank_sup_add_finrank_inf_eq S.direction f.ker
  have sup_le := Submodule.finrank_le (S.direction ⊔ f.ker)
  have eq := f.finrank_range_add_finrank_ker
  have range_le := Submodule.finrank_le (LinearMap.range f)
  simp only [Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at sup_le eq range_le
  have small : Module.finrank F K ≤ 2*s := by
    let a : 𝔽₂ n := fun _ => 1
    let q := if f p = 0 then p else p+a
    obtain ⟨z,mem,rank⟩ := max_weight K q
    obtain ⟨w,hw,hz⟩ := mem
    have dir := (show w ∈ S.direction ∧ w ∈ f.ker from hw).1
    have zero := LinearMap.mem_ker.mp (show w ∈ S.direction ∧ w ∈ f.ker from hw).2
    have add : w+p ∈ D := inside (AffineSubspace.vadd_mem_of_mem_direction dir hp)
    have same : f (w+p)=f p := by rw [map_add,zero,zero_add]
    have norm : f p = 0 ↔ 2 ∣ (supp (w+p)).card := by
      rw [← same]
      change parityMap n (w+p) = 0 ↔ _
      rw [parity_weight,ZMod.natCast_eq_zero_iff]
    rcases env _ add with ⟨even,low⟩|⟨odd,high⟩
    · have pq : q=p := if_pos (norm.mpr even)
      have zval : z=w+p := by simpa [vadd_eq_add,pq,add_comm] using hz.symm
      rw [zval] at rank
      exact rank.trans low
    · have pq : q=p+a := if_neg (fun e => odd (norm.mp e))
      have zval : z=(w+p)+a := by simpa only [vadd_eq_add,pq,add_assoc,add_comm,add_left_comm] using hz.symm
      rw [zval,show supp (w+p+a)=(supp (w+p))ᶜ from antipode_support _,card_compl,Fintype.card_fin] at rank
      exact rank.trans high
  change _ + Module.finrank F K = _ at bound
  omega

theorem alternating_envelope {n s : ℕ} (odd : n%2=1) (room : 2*(s+1) ≤ n)
    (i j d : ℕ) (hi : i ∈ reflectedTail n (alternating (s+1)))
    (hj : j ∈ reflectedTail n (alternating (s+1))) (ok : Feasible n d i j) :
    (2 ∣ d ∧ d ≤ 2*s) ∨ (¬2 ∣ d ∧ n-d ≤ 2*s) := by
  have info {x : ℕ} (h : x ∈ alternating (s+1)) : x ≤ s ∧ x%2=s%2 := by
    have p := (mem_filter.mp h).2
    have r := mem_range.mp (mem_filter.mp h).1
    omega
  have b := shellBounds ok
  obtain ⟨a,q,c,ii,jj,ww,fit⟩ := ok
  rcases mem_union.mp hi with l|l <;> rcases mem_union.mp hj with r|r
  · have := info l; have := info r; omega
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp r
    have := info l; have := info hx; omega
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp l
    have := info hx; have := info r; omega
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp l
    obtain ⟨y,hy,rfl⟩ := mem_image.mp r
    have := info hx; have := info hy; omega

theorem alternating_family {m s : ℕ} (room : s < m) :
    ∃ A : Finset (𝔽₂ (2*m+1)), PermutationInvariant A ∧ A.card = 2*ballSum (2*m) (s+1) ∧
      maxCosetDim F (𝔽₂ (2*m+1)) (↑(A+A) : Set (𝔽₂ (2*m+1))) ≤ 2*s+1 := by
  let T := alternating (s+1)
  let S := reflectedTail (2*m+1) T
  let A := radial (2*m+1) S
  refine ⟨A,(invariant_iff _).mpr (radial_symm _ _),?_,?_⟩
  · rw [radial_card]
    exact (mirror_mass (s:=s+1) (by omega) (filter_subset ..)).trans (congrArg (2*·) (alternating_sum _ _))
  · apply envelope_rank
    intro z hz
    obtain ⟨i,hi,j,hj,ok⟩ := (sum_iff_compatible S z).mp hz
    exact alternating_envelope (by omega) (by omega) i j _ hi hj ok

end Green51RadialBoundary

#print axioms Green51RadialBoundary.Envelope
#print axioms Green51RadialBoundary.envelope_rank
#print axioms Green51RadialBoundary.alternating_envelope
#print axioms Green51RadialBoundary.alternating_family
