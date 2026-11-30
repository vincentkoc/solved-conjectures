import Green39TripleContainers
import Green39CatalogueTails

/-! # A finite catalogue containing every compressed small-triple cover -/

open Finset Green39TripleContainers
open scoped Classical Pointwise

namespace Green39TripleCatalogue

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def small (h : ℕ) : Finset (Finset G) :=
  (range (h+1)).biUnion fun j => (univ : Finset G).powersetCard j

omit [AddCommGroup G] in
@[simp] theorem small_iff (T : Finset G) (h : ℕ) : T∈small h ↔ T.card≤h := by
  simp [small]

omit [AddCommGroup G] in
theorem small_count (h : ℕ) (pos : 0<Fintype.card G) :
    (small (G:=G) h).card ≤ (h+1)*(Fintype.card G)^h := by
  calc
    _ ≤ ∑ i ∈ range (h+1), ((univ : Finset G).powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (h+1), (Fintype.card G)^h := by
      apply sum_le_sum
      intro i hi
      simp only [card_powersetCard,card_univ]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right pos (by simpa using hi))
    _ = _ := by simp

noncomputable def catalogue (s h m : ℕ) : Finset (Finset G) :=
  ((small (G:=G) h ×ˢ small s).image (fun v => v.1+(v.2-v.2))).filter fun B => B.card≤ m

theorem cat_size (s h m : ℕ) :
    (catalogue (G:=G) s h m).card ≤ (h+1)*(s+1)*(Fintype.card G)^(h+s) := by
  classical
  calc
    _ ≤ ((small (G:=G) h) ×ˢ small s).card := (card_filter_le ..).trans card_image_le
    _ = (small (G:=G) h).card*(small (G:=G) s).card := card_product ..
    _ ≤ ((h+1)*(Fintype.card G)^h)*((s+1)*(Fintype.card G)^s) := Nat.mul_le_mul (small_count h Fintype.card_pos) (small_count s Fintype.card_pos)
    _ = _ := by rw [pow_add];ring

theorem contains_cover {s h m : ℕ} (A T : Finset G) (sp : 0<s) (fit : s≤T.card)
    (cap : ((T+T)-T).card≤ m) (size : m≤h*s) (all : A+T=univ) :
    ∃ B ∈ catalogue s h m, A+B=univ := by
  classical
  obtain ⟨U,usub,X,xsub,uc,xc,cover,inside⟩ := encode T sp fit (cap.trans size)
  let B := X+(U-U)
  refine ⟨B,mem_filter.mpr ⟨?_,(card_le_card inside).trans cap⟩,?_⟩
  · exact mem_image.mpr ⟨(X,U),mem_product.mpr ⟨(small_iff X h).mpr xc,(small_iff U s).mpr uc.le⟩,rfl⟩
  · apply eq_univ_of_forall
    intro x
    have hx : x∈A+T := by rw [all];exact mem_univ _
    obtain ⟨a,ha,t,ht,eq⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨a,ha,t,cover ht,eq⟩

#print axioms cat_size
#print axioms contains_cover

end Green39TripleCatalogue
