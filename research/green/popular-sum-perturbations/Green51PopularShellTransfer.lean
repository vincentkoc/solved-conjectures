import Green51ShellRepresentationCount
import Green51CentralPairMass
import Green51CoordinateOrbits

/-! # Persistence of central shell sums after arbitrary deletions -/

open scoped Pointwise

namespace Green51PopularLayers

open Finset Green50Downsets Green50Sharp Green51SymmetricLayers
open scoped Classical Pointwise

def Central (n w i : ℕ) : Prop := n ≤ 2*i+w ∧ 2*i ≤ n+w

instance (n w i : ℕ) : Decidable (Central n w i) := inferInstanceAs (Decidable (_ ∧ _))

def trim {n : ℕ} (w : ℕ) (D : Finset (Cube n)) : Finset (Cube n) :=
  D.filter fun x => Central n w (supp x).card

theorem trim_invariant {n : ℕ} (w : ℕ) {D : Finset (Cube n)} (inv : PermutationInvariant D) :
    PermutationInvariant (trim w D) := by
  intro σ x
  simp only [trim,mem_filter,reindex_weight,inv σ x]

theorem robust_mass {n w : ℕ} {D : Finset (Cube n)} (inv : PermutationInvariant D)
    {z : Cube n} (mem : z ∈ trim w D + trim w D) :
    2^(n-w) ≤ (n+1)^2 * (representatives D z).card := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp mem
  obtain ⟨dx,lx,ux⟩ := mem_filter.mp hx
  obtain ⟨dy,ly,uy⟩ := mem_filter.mp hy
  obtain ⟨a,b,c,hi,hj,hd,room⟩ := pair_feasible x y
  have rad := (invariant_iff D).mp inv
  obtain ⟨Lx,Ux⟩ := (show Central n w (supp x).card from ⟨lx,ux⟩)
  obtain ⟨Ly,Uy⟩ := (show Central n w (supp y).card from ⟨ly,uy⟩)
  rw [hi] at Lx Ux
  rw [hj] at Ly Uy
  have lower := central_product room Lx Ux Ly Uy
  apply lower.trans
  apply Nat.mul_le_mul_left
  apply layer_count hd
  · intro v hv
    exact (rad x v (hi.trans hv.symm)).mp dx
  · intro v hv
    exact (rad y v (hj.trans hv.symm)).mp dy

theorem deletion_loss {n : ℕ} (D A : Finset (Cube n)) (z : Cube n) :
    (representatives D z).card ≤ (representatives A z).card + 2*(D\A).card := by
  let E := D\A
  have sub : representatives D z ⊆ (representatives A z ∪ E) ∪ E.image (fun v => z+v) := by
    intro x hx
    obtain ⟨dx,dy⟩ := mem_filter.mp hx
    by_cases ax : x ∈ A
    · by_cases ay : z+x ∈ A
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ax,ay⟩))
      · apply mem_union_right
        have cancel : z+(z+x)=x := by ext i; simp [Pi.add_apply,← add_assoc,ZModModule.add_self]
        exact mem_image.mpr ⟨z+x,mem_sdiff.mpr ⟨dy,ay⟩,cancel⟩
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨dx,ax⟩))
  have h := card_le_card sub
  have a := card_union_le (representatives A z ∪ E) (E.image fun v => z+v)
  have b := card_union_le (representatives A z) E
  have c := card_image_le (s:=E) (f:=fun v => z+v)
  change _ ≤ _ + 2*E.card
  omega

theorem popular_transfer {n w : ℕ} (D A : Finset (Cube n)) (inv : PermutationInvariant D)
    {z : Cube n} (mem : z ∈ trim w D + trim w D) :
    2^(n-w) ≤ (n+1)^2 * ((representatives A z).card + 2*(D\A).card) :=
  (robust_mass inv mem).trans (Nat.mul_le_mul_left _ (deletion_loss D A z))

end Green51PopularLayers

#print axioms Green51PopularLayers.Central
#print axioms Green51PopularLayers.trim
#print axioms Green51PopularLayers.trim_invariant
#print axioms Green51PopularLayers.robust_mass
#print axioms Green51PopularLayers.deletion_loss
#print axioms Green51PopularLayers.popular_transfer
