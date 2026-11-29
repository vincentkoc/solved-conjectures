import Green51DirectionEdges
import Green51IndependentRowWeights

/-! # The second-order term and a cubic tail for a tile of dependent directions -/

open scoped Pointwise

namespace Green51PoissonRows
open Finset
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def failures (S : Finset V) : Finset (Finset V) :=
  univ.filter fun B => ∃ u∈S, u∈B+B

noncomputable def survival (S : Finset V) (p : ℝ) : ℝ :=
  mass p (univ.filter fun B : Finset V => ∀ u∈S, u∉B+B)

theorem mass_balance (S : Finset V) (p : ℝ) : mass p (failures S)+survival S p=1 := by
  classical
  have h := mass_split p (univ : Finset (Finset V)) (fun B => ∃ u∈S, u∈B+B)
  simpa [failures,survival,total_mass] using h

theorem at_least_two {S : Finset V} (nz : 0∉S) {B : Finset V} (bad : B∈failures S) : 2≤B.card := by
  obtain ⟨u,hu,miss⟩ := (mem_filter.mp bad).2
  obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp miss
  have ne : x≠y := by
    rintro rfl
    exact nz ((ZModModule.add_self x) ▸ (eq.symm ▸ hu))
  have sub : ({x,y}:Finset V)⊆B := by simpa [insert_subset_iff] using And.intro hx hy
  simpa [ne] using card_le_card sub

theorem tile_remainder (S : Finset V) (nz : 0∉S) (m : ℕ) (ord : Fintype.card V=2*m)
    {p : ℝ} (lo : 0≤p) (hi : p≤1) :
    let main := ((S.card*m:ℕ):ℝ)*p^2*(1-p)^(Fintype.card V-2)
    main ≤ 1-survival S p ∧ 1-survival S p ≤ main+2^(Fintype.card V)*p^3 := by
  classical
  let P := (failures S).filter fun B => B.card=2
  let R := (failures S).filter fun B => B.card≠2
  have eq : P = (pairs V).filter (fun B => ∃ u∈S, u∈B+B) := by
    ext B
    simp [P,failures,pairs,and_comm]
  have main : mass p P=((S.card*m:ℕ):ℝ)*p^2*(1-p)^(Fintype.card V-2) := by
    unfold mass
    calc
      _ = ∑ _B∈P, p^2*(1-p)^(Fintype.card V-2) := by
        apply sum_congr rfl
        intro B hB
        rw [rowWeight,(mem_filter.mp hB).2]
      _ = _ := by simp [eq,forbidden_pairs S nz m ord,mul_assoc]
  have small : R⊆univ.filter fun B : Finset V => 3≤B.card := by
    intro B hb
    obtain ⟨bad,ne⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_univ _,by have := at_least_two nz bad; omega⟩
  have rest := (mass_mono lo hi small).trans (large_rows_bound (V:=V) lo hi)
  have positive : 0≤mass p R := sum_nonneg fun B _ => weight_nonneg lo hi B
  have split : mass p P + mass p R=mass p (failures S) := mass_split ..
  have total := mass_balance S p
  dsimp only
  constructor <;> linarith
end Green51PoissonRows

#print axioms Green51PoissonRows.failures
#print axioms Green51PoissonRows.survival
#print axioms Green51PoissonRows.mass_balance
#print axioms Green51PoissonRows.at_least_two
#print axioms Green51PoissonRows.tile_remainder
