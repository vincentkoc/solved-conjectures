import Green9FourTermProgressions

/-! # Four-letter cubes inside a coordinate-permutation orbit -/

open Green9FourTermProgressions Combinatorics

namespace Green9PermutationOrbitCubes

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Units5 := (ZMod 5)ˣ

def scale (j : Fin 4) : Units5 :=
  Units.mk0 ((j.val : ZMod 5) + 1) (by fin_cases j <;> decide)

def turn {d : ℕ} (w : Fin d → Fin 4) : Equiv.Perm (Fin d × Units5) where
  toFun v := (v.1, scale (w v.1) * v.2)
  invFun v := (v.1, (scale (w v.1))⁻¹ * v.2)
  left_inv := by rintro ⟨j, u⟩; simp
  right_inv := by rintro ⟨j, u⟩; simp

variable {ι : Type*} [DecidableEq ι] {d : ℕ}

def cube (x : Word ι) (e : Fin d × Units5 ↪ ι) (w : Fin d → Fin 4) : Word ι :=
  x ∘ (turn w).viaFintypeEmbedding e

def Aligned (x : Word ι) (e : Fin d × Units5 ↪ ι) (b : ZMod 5) : Prop :=
  ∀ i u, x (e (i, u)) = b + (u : ZMod 5)

theorem on_block {x : Word ι} {e : Fin d × Units5 ↪ ι} {b : ZMod 5}
    (h : Aligned x e b) (w : Fin d → Fin 4) (i : Fin d) (u : Units5) :
    cube x e w (e (i, u)) = b + ((w i).val + 1 : ZMod 5) * u := by
  change x ((turn w).viaFintypeEmbedding e (e (i, u))) = _
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
  exact h i (scale (w i) * u)

theorem off_block (x : Word ι) (e : Fin d × Units5 ↪ ι)
    (w : Fin d → Fin 4) {i : ι} (hi : i ∉ Set.range e) : cube x e w i = x i := by
  simp [cube, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range, hi]

theorem line_progression {x : Word ι} {e : Fin d × Units5 ↪ ι} {b : ZMod 5}
    (h : Aligned x e b) (L : Line (Fin 4) (Fin d)) :
    ∃ a v : Word ι, v ≠ 0 ∧ ∀ j, cube x e (L j) = term a v j := by
  let a := cube x e (L 0)
  let v := cube x e (L 1) - a
  refine ⟨a, v, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := L.proper
    intro hv
    have hu := congrFun hv (e (i, 1))
    change cube x e (L 1) (e (i, 1)) - cube x e (L 0) (e (i, 1)) = 0 at hu
    rw [on_block h, on_block h] at hu
    simp [Line.coe_apply, hi] at hu
  · intro j
    funext k
    change cube x e (L j) k = cube x e (L 0) k +
      j.val • (cube x e (L 1) k - cube x e (L 0) k)
    by_cases hk : k ∈ Set.range e
    · obtain ⟨⟨i, u⟩, rfl⟩ := hk
      simp only [on_block h, nsmul_eq_mul, Line.coe_apply]
      cases hL : L.idxFun i with
      | none => simp; ring
      | some t => simp
    · simp [off_block x e _ hk]

theorem pullback_line_free {x : Word ι} {e : Fin d × Units5 ↪ ι} {b : ZMod 5}
    (h : Aligned x e b) {A : Set (Word ι)} (hA : A.IsAPOfLengthFree 4)
    (L : Line (Fin 4) (Fin d)) : ¬∀ j, cube x e (L j) ∈ A := by
  obtain ⟨a, v, hv, he⟩ := line_progression h L
  intro ht
  exact (free_iff A).mp hA a v hv (fun j ↦ he j ▸ ht j)

end Green9PermutationOrbitCubes
