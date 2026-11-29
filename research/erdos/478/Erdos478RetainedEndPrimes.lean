import Erdos478EndDepthRanges
import Erdos478SaturatedStartHeights

/-! # Preserving growing global deficit witnesses with good two-ended images -/
namespace Erdos478.EndWindows
open Finset Real Filter Topology RationalStarts PowerIntervals
open scoped Classical
noncomputable section

abbrev Many (W : ℕ → Prop) := ∀ α : ℝ, 0<α → α<1 →
  ∀ᶠ X : ℕ in atTop, (X:ℝ)^α≤(witnesses W α X).card

private theorem witness_mem {W : ℕ → Prop} {α : ℝ} {p X : ℕ} :
    p∈witnesses W α X ↔ p∈Nat.primesLE X ∧ (X:ℝ)^α<p ∧ W p := by
  simp only [witnesses,mem_filter]

theorem retain_ends {W : ℕ → Prop} (many : Many W) {u b : ℝ}
    (hu : 0≤u) (uu : u≤1) (hb : 0≤b) (ha : 0<2*u+b) (small : 2*u+b<1) :
    Many (fun p => W p ∧ ¬Excess (powerCut u) (powerWeight b) p) := by
  intro α hα α1
  let r := (max (2*u+b) α+1)/2
  have hi : max (2*u+b) α<r := by dsimp [r];have := max_lt small α1;linarith
  have ar := (le_max_right ..).trans_lt hi
  have er := (le_max_left ..).trans_lt hi
  have r1 : r<1 := by dsimp [r];have := max_lt small α1;linarith
  have room := ((tendsto_rpow_atTop (sub_pos.mpr ar)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 2,many r (hα.trans ar) r1,power_sparse hu uu hb ha er,room]
    with X hx old few large
  let E := exceptions (powerCut u) (powerWeight b) X
  let G := witnesses (fun p => W p ∧ ¬Excess (powerCut u) (powerWeight b) p) α X
  have x1 : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have sub : witnesses W r X⊆G∪E := by
    intro p hp
    change p∈(Nat.primesLE X).filter _ at hp
    obtain ⟨mem,gt,ok⟩ := mem_filter.mp hp
    by_cases bad : Excess (powerCut u) (powerWeight b) p
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,bad⟩)
    · exact mem_union_left _ (witness_mem.mpr ⟨mem,(rpow_le_rpow_of_exponent_le x1 ar.le).trans_lt gt,ok,bad⟩)
  have counts : ((witnesses W r X).card:ℝ)≤G.card+E.card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le ..)
  have scale : 2*(X:ℝ)^α≤(X:ℝ)^r := by
    rw [show r=(r-α)+α by ring,rpow_add (zero_lt_one.trans_le x1)]
    exact mul_le_mul_of_nonneg_right large (rpow_nonneg (Nat.cast_nonneg _) _)
  change (E.card:ℝ)≤(X:ℝ)^r/2 at few
  change (X:ℝ)^α≤(G.card:ℝ)
  linarith only [old,few,scale,counts]

theorem staged_sequence {W : ℕ → ℕ → Prop} (many : ∀ n,Many (W n)) :
    ∃ P : ℕ → ℕ, StrictMono P ∧ ∀ n, (P n).Prime ∧ W n (P n) := by
  have above (n N : ℕ) : ∃ p>N, p.Prime ∧ W n p := by
    let α : ℝ := 1/2
    have ha : 0<α := by norm_num [α]
    have grow := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    obtain ⟨X,gt,sz⟩ := ((grow.eventually_gt_atTop (N+1)).and
      (many n α ha (by norm_num [α]))).exists
    change (N+1:ℝ)<(X:ℝ)^α at gt
    have pos := (show (0:ℝ)<N+1 by positivity).trans gt
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp (pos.trans_le sz))
    change p∈(Nat.primesLE X).filter _ at hp
    obtain ⟨mem,up,ok⟩ := mem_filter.mp hp
    have less : (N:ℝ)<p := by linarith
    exact ⟨p,by exact_mod_cast less,(Nat.mem_primesLE.mp mem).2,ok⟩
  let next (n N : ℕ) := Classical.choose (above n N)
  have rule (n N : ℕ) : N<next n N ∧ (next n N).Prime ∧ W n (next n N) :=
    Classical.choose_spec (above n N)
  let P : ℕ → ℕ := Nat.rec (next 0 0) (fun n p => next (n+1) p)
  refine ⟨P,strictMono_nat_of_lt_succ (fun n => (rule (n+1) (P n)).1),?_⟩
  intro n
  cases n with
  | zero => exact (rule 0 0).2
  | succ n => exact (rule (n+1) (P n)).2

#print axioms retain_ends
#print axioms staged_sequence
end
end Erdos478.EndWindows
