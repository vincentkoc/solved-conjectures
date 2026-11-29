import Green51PriorityBitFlips
import Green51NearAffineDirections
import Green51AffineRareDifferences

/-! # Bounding ordered representations on every affine flat -/

open scoped Pointwise

open Finset Green50Sharp Green50Downsets Green51PopularLayers Green51AffinePopularity Green51PriorityAddress
open scoped Classical
namespace Green51PriorityCube

variable {n m s t : ℕ}

theorem winner_touched (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m) (z x : Cube n)
    (hx : x ∈ selected e code) (hy : z+x ∈ selected e code) :
    winner e code x ∈ touched e (anti e+z) ∨ winner e code (z+x) ∈ touched e (anti e+z) := by
  by_contra! miss
  let u := anti e+z
  have keys (i : Index m) (outside : i ∉ touched e u) :
      (layout e code (z+x)).1 i = (layout e code x).1 i := by
    apply key_unchanged
    intro j
    have h := clean_row e u (.inl (.inr (i,j))) outside
    simpa [u,anti] using h
  have same : winner e code (z+x) = winner e code x :=
    stable (keys _ miss.2) (keys _ miss.1)
  have d := clean_row e u (.inl (.inl (winner e code x))) miss.1
  have a := (mem_selected e code _).mp hx
  have b := (mem_selected e code _).mp hy
  rw [same,Pi.add_apply,a,add_zero] at b
  have v : 1+z (e (.inl (.inl (winner e code x))))=0 := by simpa [u,anti] using d
  rw [b,add_zero] at v
  exact one_ne_zero v

theorem rare_translation (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m) (z : Cube n) :
    (m+1)*(representatives (selected e code) z).card ≤ 4*(supp (anti e+z)).card*2^n := by
  let U := touched e (anti e+z)
  let W := univ.filter (fun x => winner e code x ∈ U)
  have inc : representatives (selected e code) z ⊆ W ∪ W.map (Equiv.addLeft z).toEmbedding := by
    intro x hx
    obtain a|b := winner_touched e code z x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
    · exact mem_union_right _ ((mem_shift W z x).mpr (mem_filter.mpr ⟨mem_univ _,b⟩))
  have count := (card_le_card inc).trans (card_union_le ..)
  rw [card_map] at count
  have lim := winners_count e code U
  have val : (m+1)*W.card ≤ (supp (anti e+z)).card*(2*2^n) :=
    lim.trans (Nat.mul_le_mul_right _ (touch_bound e _))
  calc (m+1)*(representatives (selected e code) z).card ≤ (m+1)*(W.card+W.card) := Nat.mul_le_mul_left _ count
       _ ≤ (supp (anti e+z)).card*(2*2^n)+(supp (anti e+z)).card*(2*2^n) := by rw [Nat.mul_add];exact Nat.add_le_add val val
       _ = _ := by ring

theorem rare_on_flat (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m)
    (S : AffineSubspace (ZMod 2) (Cube n)) (live : (S:Set (Cube n)).Nonempty) {b : ℕ}
    (dim : n ≤ Module.finrank (ZMod 2) S.direction+b) :
    ∃ z∈S,(m+1)*(representatives (selected e code) z).card ≤ 4*b*2^n := by
  obtain ⟨z,hz,sz⟩ := affine_close S live (anti e)
  exact ⟨z,hz,(rare_translation e code z).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (show (supp (anti e+z)).card ≤ b by omega)))⟩

end Green51PriorityCube

#print axioms Green51PriorityCube.winner_touched
#print axioms Green51PriorityCube.rare_translation
#print axioms Green51PriorityCube.rare_on_flat
