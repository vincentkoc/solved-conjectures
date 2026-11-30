import Green47SquareclassBudgetBlocks
import Green47BinaryBudgetDecomposition

/-! Concatenating blocks with disjoint integer labels realizes each binary
weight budget. Multiplication by a square preserves global square class. -/

namespace Green47OptimalOutlierPatterns

open Finset Green47CompletionDiscriminants Green47SquareclassBudgetBlocks
  Green47BinaryAnticodeLength Green47BinaryBudgetDecomposition

theorem scaled_nonsquare {q x : ℕ} (nz : 0 < q) (ns : ¬IsSquare x) : ¬IsSquare (q^2*x) := by
  intro s
  apply ns
  apply Rat.isSquare_natCast_iff.mp
  have h : IsSquare ((q:ℚ)^2*x) := by simpa using (Rat.isSquare_natCast_iff.mpr s)
  have qnz : (q:ℚ)≠0 := by exact_mod_cast nz.ne'
  have result := h.div (IsSquare.sq (q:ℚ))
  simpa [mul_comm,qnz] using result

theorem join {w n v m : ℕ} (first : feasible w n) (second : feasible v m) :
    feasible (w+v) (n+m) := by
  classical
  obtain ⟨E,sz,out,cap⟩ := first
  obtain ⟨F,sz',out',cap'⟩ := second
  let q := E.sup id+1
  let scale (x : ℕ) := q^2*x
  have large : 0 < q := Nat.succ_pos _
  have inj : Function.Injective scale := fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < q^2) eq
  have dis : Disjoint E (F.image scale) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have pos : 0 < a := Nat.pos_of_ne_zero (fun eq => out' a ha (eq ▸ IsSquare.zero))
    have hi : q^2 ≤ scale a := Nat.le_mul_of_pos_right _ pos
    have lo : scale a ≤ E.sup id := le_sup (f := id) hx
    have qhi : E.sup id < q := Nat.lt_succ_self _
    nlinarith
  refine ⟨E ∪ F.image scale,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,card_image_of_injective _ inj,sz,sz']
  · intro a ha
    rcases mem_union.mp ha with e|f
    · exact out a e
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp f
      exact scaled_nonsquare large (out' x hx)
  · intro p pp
    let : Fact p.Prime := ⟨pp⟩
    have sub : negative (E ∪ F.image scale) p ⊆ (negative E p) ∪ (negative F p).image scale := by
      intro x hx
      obtain ⟨mem,bad⟩ := mem_negative.mp hx
      rcases mem_union.mp mem with he|hf
      · exact mem_union_left _ (mem_negative.mpr ⟨he,bad⟩)
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
        refine mem_union_right _ (mem_image.mpr ⟨a,mem_negative.mpr ⟨ha,?_⟩,rfl⟩)
        intro sq
        exact bad (by simpa [scale] using (IsSquare.sq (q:ZMod p)).mul sq)
    have bound := (card_le_card sub).trans (card_union_le ..)
    rw [card_image_of_injective _ inj] at bound
    exact bound.trans (Nat.add_le_add (cap _ pp) (cap' _ pp))

theorem attain (w : ℕ) : feasible w (capacity w) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    rcases Nat.eq_zero_or_pos w with rfl|hw
    · refine ⟨∅,by simp [capacity_zero],by simp,?_⟩
      intro p _; simp [negative]
    · let j := Nat.log 2 w
      let r := w-2^j
      have lo : 2^j ≤ w := Nat.pow_log_le_self _ hw.ne'
      have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) w
      change w < 2^(j+1) at hi
      rw [pow_succ] at hi
      have pos : 0 < 2^j := by positivity
      have small : r < 2^j := by dsimp [r]; omega
      have lt : r < w := by dsimp [r]; omega
      have part : 2^j+r=w := by dsimp [r]; omega
      have valid := join (power_block j) (ih r lt)
      rwa [←highest_bit j r small,part] at valid

end Green47OptimalOutlierPatterns

#print axioms Green47OptimalOutlierPatterns.scaled_nonsquare
#print axioms Green47OptimalOutlierPatterns.join
#print axioms Green47OptimalOutlierPatterns.attain
