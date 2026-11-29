import Green51MultiplicityIncrements

/-! # Even multiplicities and exact one-point increments -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Module
open scoped Classical Pointwise
namespace Green51AffineMultiplicity

theorem matched_halves {n : ℕ} (A : Finset (Cube n)) (z : Cube n) (i : Fin n) (zi : z i=1) :
    2*((representatives A z).filter (fun x => x i=0)).card = (representatives A z).card := by
  let T := representatives A z
  let lo := T.filter (fun x => x i=0)
  let hi := T.filter (fun x => x i≠0)
  have invol (x : Cube n) : x ∈ T ↔ z+x ∈ T := by
    simp only [T,representatives,mem_filter,←add_assoc,ZModModule.add_self,zero_add,and_comm]
  have side : lo.card=hi.card := by
    apply card_equiv (Equiv.addLeft z)
    intro x
    change x ∈ lo ↔ z+x ∈ hi
    simp only [lo,hi,mem_filter,Pi.add_apply,zi]
    exact and_congr (invol x) ((show ∀ u:ZMod 2, u=0 ↔ 1+u≠0 by decide) _)
  have partition : lo.card+hi.card=T.card := by
    simpa only [lo,hi] using card_filter_add_card_filter_not (s:=T) (p:=fun x => x i=0)
  change 2*lo.card=T.card
  rw [←partition,←side,two_mul]

theorem paired {n : ℕ} (A : Finset (Cube n)) (z : Cube n) (nz : z ≠ 0) :
    Even (representatives A z).card := by
  obtain ⟨i,ne⟩ : ∃ i, z i ≠ 0 := by
    by_contra! none
    exact nz (funext none)
  have zi : z i=1 := (show ∀ x:ZMod 2, x ≠ 0 → x=1 by decide) _ ne
  obtain eq := matched_halves A z i zi
  exact ⟨_,eq.symm.trans (two_mul _)⟩

theorem flat_nonzero {n b : ℕ} (hb : b < n) (S : AffineSubspace (ZMod 2) (Cube n))
    (dim : n ≤ finrank (ZMod 2) S.direction+b) : ∃ z∈S,z ≠ 0 := by
  by_contra! allzero
  have sub : S ≤ (⊥ : Submodule (ZMod 2) (Cube n)).toAffineSubspace := by
    intro z hz
    change z ∈ (⊥ : Submodule (ZMod 2) (Cube n))
    simpa using allzero z hz
  have subs := AffineSubspace.direction_le sub
  rw [Submodule.toAffineSubspace_direction] at subs
  have trivial : S.direction=⊥ := le_bot_iff.mp subs
  rw [trivial] at dim
  simp at dim
  omega

theorem even_capacity {n k b : ℕ} (hk : k ≤ 2^n) (hb : b < n) : Even (capacity n k b) := by
  let v := capacity n k b
  by_contra odd
  have up : guarantees n k b (v+1) := by
    intro A size
    obtain ⟨S,live,dim,rich⟩ := attained n k b A size
    have strict (z : Cube n) (hz : z∈S) (nz : z≠0) : v < (representatives A z).card := by
      have low := rich z hz
      have neq : v ≠ (representatives A z).card := by
        intro eq
        apply odd
        change Even v
        rw [eq]
        exact paired A z nz
      exact lt_of_le_of_ne low neq
    obtain ⟨y,hy,ny⟩ := flat_nonzero hb S dim
    have kbig : v < A.card := (strict y hy ny).trans_le (card_filter_le ..)
    refine ⟨S,live,dim,fun z hz => ?_⟩
    by_cases nz : z=0
    · subst z
      simpa [representatives] using kbig
    · exact strict z hz nz
  have h := (iff_le hk).mp up
  change v+1 ≤ v at h
  omega

theorem step_zero_or_two {n k b : ℕ} (hk : k < 2^n) (hb : b < n) :
    capacity n (k+1) b = capacity n k b ∨ capacity n (k+1) b = capacity n k b+2 := by
  have l := monotone_size (b:=b) (Nat.le_succ k) hk
  have h := change_size (b:=b) (Nat.le_succ k) hk
  obtain ⟨v,vh⟩ := even_capacity (k:=k) hk.le hb
  obtain ⟨w,wh⟩ := even_capacity (k:=k+1) hk hb
  rw [vh,wh] at l h ⊢
  omega

end Green51AffineMultiplicity

#print axioms Green51AffineMultiplicity.matched_halves
#print axioms Green51AffineMultiplicity.paired
#print axioms Green51AffineMultiplicity.flat_nonzero
#print axioms Green51AffineMultiplicity.even_capacity
#print axioms Green51AffineMultiplicity.step_zero_or_two
