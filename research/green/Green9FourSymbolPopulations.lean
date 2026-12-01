import Green9PermutationOrbitCubes

/-! # Choosing disjoint four-symbol blocks from the coordinate counts of a word -/

open Green9FourTermProgressions Green9PermutationOrbitCubes

namespace Green9FourSymbolPopulations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def freq (x : Word ι) (t : ZMod 5) : ℕ := (Finset.univ.filter fun i ↦ x i = t).card

def rich (d : ℕ) (x : Word ι) : Prop := ∃ b : ZMod 5, ∀ t ≠ b, d ≤ freq x t

omit [DecidableEq ι] in
theorem alignment {x : Word ι} {d : ℕ} (h : rich d x) :
    ∃ (b : ZMod 5) (e : Fin d × Units5 ↪ ι), Aligned x e b := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨b, hb⟩ := h
  have hc (u : Units5) : Nonempty (Fin d ↪ {i : ι // x i = b + u}) := by
    apply Function.Embedding.nonempty_of_card_le
    have h := hb (b+u) (by simp)
    simpa [Fintype.card_subtype, freq] using h
  let f (u : Units5) := Classical.choice (hc u)
  let key (v : Fin d × Units5) : ι := (f v.2 v.1).1
  have hx (v : Fin d × Units5) : x (key v) = b + v.2 := (f v.2 v.1).2
  have hi : Function.Injective key := by
    rintro ⟨i, u⟩ ⟨j, v⟩ e
    have he := congrArg x e
    rw [hx, hx] at he
    have huv : u = v := Units.ext (add_left_cancel he)
    subst v
    have hij := (f u).injective (Subtype.ext e)
    exact Prod.ext hij rfl
  exact ⟨b, ⟨key, hi⟩, fun i u ↦ hx (i, u)⟩

omit [DecidableEq ι] in
theorem two_rare {x : Word ι} {d : ℕ} (h : ¬rich d x) :
    ∃ a b : ZMod 5, a ≠ b ∧ freq x a < d ∧ freq x b < d := by
  unfold rich at h
  push Not at h
  obtain ⟨a, _, ha⟩ := h 0
  obtain ⟨b, hb, hb'⟩ := h a
  exact ⟨a, b, hb.symm, ha, hb'⟩

end Green9FourSymbolPopulations
