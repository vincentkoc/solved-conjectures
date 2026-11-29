import Green51SurjectiveDerivatives

/-! # Vertical and horizontal sums of a fibre union -/

namespace Green51FibreGraphs
open Finset
open scoped Pointwise Classical
variable {W G : Type*} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup G] [Module (ZMod 2) G]
variable [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G]
def rows (A : Finset (W×G)) (w : W) : Finset G := univ.filter fun b => (w, b) ∈ A
def pack (S : W → Finset G) : Finset (W×G) := univ.filter fun z => z.2 ∈ S z.1

theorem pack_mem (S : W → Finset G) (w : W) (v : G) : (w, v) ∈ pack S ↔ v ∈ S w := by simp [pack]

theorem pack_card (S : W → Finset G) : (pack S).card = ∑ w, (S w).card := by
  let i (z : Σ _ : W, G) : W×G := (z.1, z.2)
  have inj : Function.Injective i := by rintro ⟨a, b⟩ ⟨x, y⟩ h; exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
  have eq : pack S = (univ.sigma S).image i := by
    ext ⟨a, b⟩
    constructor
    · intro h
      exact mem_image.mpr ⟨⟨a, b⟩, mem_sigma.mpr ⟨mem_univ _, (pack_mem _ _ _).mp h⟩, rfl⟩
    · intro h
      obtain ⟨⟨x, y⟩, mem, h⟩ := mem_image.mp h
      cases h
      exact (pack_mem _ _ _).mpr (mem_sigma.mp mem).2
  rw [eq, card_image_of_injective _ inj, card_sigma]

theorem pack_rows (A : Finset (W×G)) : pack (rows A) = A := by ext ⟨x, y⟩; simp [pack, rows]

theorem vertical (A : Finset (W×G)) (v : G) : (0, v) ∈ A+A ↔ ∃ w, v ∈ rows A w+rows A w := by
  constructor
  · intro hit
    obtain ⟨⟨x, b⟩, hx, ⟨y, c⟩, hy, e⟩ := mem_add.mp hit
    have pair : x+y = 0 := congrArg Prod.fst e
    have eq : x = y := add_right_cancel (pair.trans (ZModModule.add_self y).symm)
    subst y
    refine ⟨x, mem_add.mpr ⟨b, ?_, c, ?_, congrArg Prod.snd e⟩⟩ <;> simpa [rows] using ‹_›
  · rintro ⟨w, hit⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hit
    refine mem_add.mpr ⟨(w, a), ?_, (w, b), ?_, Prod.ext (ZModModule.add_self w) rfl⟩
    · simpa [rows] using ha
    · simpa [rows] using hb

def shifted (f : W → G) (S : W → Finset G) (w : W) : Finset G := (S w).image fun x => f w+x

theorem translated (f : W → G) (S : W → Finset G) (w : W) :
    shifted f S w+shifted f S w = S w+S w := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    rw [add_add_add_comm, ZModModule.add_self, zero_add]
    exact add_mem_add hx hy
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, by
      rw [add_add_add_comm, ZModModule.add_self, zero_add]⟩

theorem lift_exact {f : W → G} (good : Complete f) (S : W → Finset G) (anchor : ∀ w, 0 ∈ S w)
    (w : W) (v : G) : let A := pack (shifted f S)
    (w, v) ∈ A+A ↔ w ≠ 0 ∨ ∃ z, v ∈ S z+S z := by
  dsimp only
  by_cases hw : w = 0
  · subst w
    rw [vertical]
    simp only [ne_eq, not_true_eq_false, false_or]
    have rr (z : W) : rows (pack (shifted f S)) z = shifted f S z := by ext x; simp [rows, pack]
    simp_rw [rr, translated]
  · apply iff_of_true _ (Or.inl hw)
    obtain ⟨x, e⟩ := good.2 w hw v
    have member (a : W) : (a, f a) ∈ pack (shifted f S) :=
      (pack_mem _ _ _).mpr (mem_image.mpr ⟨0, anchor a, add_zero _⟩)
    exact mem_add.mpr ⟨(x, f x), member _, (x+w, f (x+w)), member _, Prod.ext
      (by rw [show ((x, f x)+(x+w, f (x+w))).1 = x+(x+w) from rfl, ← add_assoc, ZModModule.add_self, zero_add]) e⟩
end Green51FibreGraphs

#print axioms Green51FibreGraphs.rows
#print axioms Green51FibreGraphs.pack
#print axioms Green51FibreGraphs.pack_mem
#print axioms Green51FibreGraphs.pack_card
#print axioms Green51FibreGraphs.pack_rows
#print axioms Green51FibreGraphs.vertical
#print axioms Green51FibreGraphs.shifted
#print axioms Green51FibreGraphs.translated
#print axioms Green51FibreGraphs.lift_exact
