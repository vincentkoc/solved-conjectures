import Green51EvenWeightFlats

/-! # Extending an affine flat by a disjoint translate of a binary set -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Green53ParityThreshold Green50Sharp Green51SymmetricLayers
open scoped Pointwise Classical

theorem flat_extension {n d : ℕ} (live : 0 < d) (E D : Finset (𝔽₂ n)) (v : 𝔽₂ n)
    (rank : d ≤ maxCosetDim F (𝔽₂ n) (E : Set (𝔽₂ n))) (sub : E ⊆ D)
    (mate : ∀ x ∈ E, x+v ∈ D ∧ x+v ∉ E) :
    d+1 ≤ maxCosetDim F (𝔽₂ n) (D : Set (𝔽₂ n)) := by
  let R : Set ℕ := {Module.finrank F S.direction | (S : AffineSubspace F (𝔽₂ n)) (_ : (S : Set (𝔽₂ n)) ⊆ (E : Set (𝔽₂ n)))}
  have bound : BddAbove R := ⟨n,by rintro _ ⟨T,_,rfl⟩; simpa using Submodule.finrank_le T.direction⟩
  obtain ⟨S,inE,eq⟩ := Nat.sSup_mem (show R.Nonempty from ⟨0,⊥,by simp,by simp⟩) bound
  change Module.finrank F S.direction = maxCosetDim F (𝔽₂ n) ↑E at eq
  have fits := rank.trans_eq eq.symm
  have sb : S ≠ ⊥ := by
    intro h
    rw [h,AffineSubspace.direction_bot,finrank_bot] at fits
    omega
  obtain ⟨p,hp⟩ := (AffineSubspace.nonempty_iff_ne_bot S).mpr sb
  have outside : v ∉ S.direction := by
    intro hv
    apply (mate p (inE hp)).2
    apply inE
    change p+v ∈ S
    simpa only [vadd_eq_add,add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv hp
  let W := S.direction ⊔ Submodule.span F {v}
  have dim : Module.finrank F W = Module.finrank F S.direction + 1 :=
    Submodule.finrank_sup_span_singleton outside
  apply (show d+1 ≤ Module.finrank F W by omega).trans
  apply le_csSup
  · exact ⟨n,by rintro _ ⟨T,_,rfl⟩; simpa using Submodule.finrank_le T.direction⟩
  refine ⟨AffineSubspace.mk' p W,?_,by rw [AffineSubspace.direction_mk']⟩
  intro x hx
  change x ∈ D
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (AffineSubspace.mem_mk'.mp hx)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  change a+c•v = x-p at eq
  have z := eq_sub_iff_add_eq.mp eq
  have base : a+p ∈ E := inE (AffineSubspace.vadd_mem_of_mem_direction ha hp)
  rcases (show ∀ c : F, c=0 ∨ c=1 by decide) c with hc|hc
  · simpa only [← z,hc,zero_smul,add_zero] using sub base
  · rw [hc,one_smul,add_right_comm] at z
    exact z ▸ (mate (a+p) base).1

theorem antipode_support {n : ℕ} (x : 𝔽₂ n) :
    supp (x + (fun _ => 1)) = (supp x)ᶜ := by
  ext j
  rcases (show ∀ v : F, v=0 ∨ v=1 by decide) (x j) with h|h <;> simp [supp,Pi.add_apply,h] <;> decide

theorem paired_core_flat {n s : ℕ} (odd : n%2=1) (pos : 0 < s) (room : 2*s < n)
    (D : Finset (𝔽₂ n)) (low : ∀ x : 𝔽₂ n, 2 ∣ (supp x).card → (supp x).card ≤ 2*s → x ∈ D)
    (high : ∀ x : 𝔽₂ n, 2 ∣ (n-(supp x).card) → n-(supp x).card ≤ 2*s → x ∈ D) :
    2*s+1 ≤ maxCosetDim F (𝔽₂ n) (D : Set (𝔽₂ n)) := by
  let E : Finset (𝔽₂ n) := univ.filter fun x => 2 ∣ (supp x).card ∧ (supp x).card ≤ 2*s
  have rank := even_core_flat room E (fun _ d m => mem_filter.mpr ⟨mem_univ _,d,m⟩)
  apply flat_extension (by omega) E D (fun _ => 1) rank
  · intro x hx
    exact low x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
  · intro x hx
    obtain ⟨even,small⟩ := (mem_filter.mp hx).2
    have cap : (supp x).card ≤ n := by simpa using card_le_univ (supp x)
    have sym : (supp (x+(fun _ => 1))).card = n-(supp x).card := by
      rw [antipode_support,card_compl,Fintype.card_fin]
    constructor
    · apply high <;> rw [sym,Nat.sub_sub_self cap] <;> assumption
    · intro hy
      have wrong := (mem_filter.mp hy).2.1
      rw [sym] at wrong
      omega

end Green51RadialBoundary

#print axioms Green51RadialBoundary.flat_extension
#print axioms Green51RadialBoundary.antipode_support
#print axioms Green51RadialBoundary.paired_core_flat
