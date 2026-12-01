import SubprimeCycleDivisorBound
import SubprimeTwoRunPrimeStep

/-! The exact divisor word of a positive orbit segment acts by its transfer matrix. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

open TwoRun

def history (L : ℕ) : (n : ℕ) → n ≤ L → List (Fin L)
  | 0, _ => []
  | n+1, hn => ⟨n,hn⟩ :: history L n (by omega)

@[simp] theorem history_length {L n : ℕ} (h : n ≤ L) : (history L n h).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history, ih]

@[simp] theorem mem_history {L n : ℕ} (h : n ≤ L) (i : Fin L) : i ∈ history L n h ↔ i.val < n := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    simp only [history,List.mem_cons,ih,Fin.ext_iff]
    omega

theorem history_nodup {L n : ℕ} (h : n ≤ L) : (history L n h).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih => simp [history, ih]

def actualDivisor (s : ℕ × ℕ) (i : ℕ) : ℕ :=
  let z := (step^[i]) s
  divisor (z.1+z.2)

theorem actualDivisor_pos (s : ℕ × ℕ) (i : ℕ) : 0 < actualDivisor s i := by
  dsimp only [actualDivisor, divisor]
  split <;> simp [Nat.minFac_pos]

theorem actual_transfer {s : ℕ × ℕ} (hs : PositiveState s) {L n : ℕ} (hn : n ≤ L) :
    (matrixOf (fun j : Fin L => actualDivisor s j) (history L n hn)).act (liftPair s) =
      liftPair ((step^[n]) s) := by
  induction n with
  | zero => simp [history, matrixOf, paths, mass, weight, Transfer.act]
  | succ n ih =>
    have h : n ≤ L := by omega
    have hi : (⟨n,hn⟩ : Fin L) ∉ history L n h := by simp
    have e := ih h
    have ⟨hx,hy⟩ := iterate_positive s hs n
    rw [Function.iterate_succ_apply', actual_step (by omega)]
    rw [history, matrix_cons _ hi]
    rw [← e]
    apply Prod.ext <;> (simp [Transfer.act, node, actualDivisor]; try ring)

theorem actual_period_divisors {s : ℕ × ℕ} (hs : PositiveState s) {L : ℕ} (hL : 2 ≤ L)
    (ret : (step^[L]) s = s) :
    (∏ i : Fin L, actualDivisor s i) ≤ (2^(L+1)+2)^(2^L) := by
  have eq := actual_transfer hs (le_refl L)
  rw [ret] at eq
  have bound := transfer_product_bound (fun i : Fin L => actualDivisor s i)
    (fun i => actualDivisor_pos s i) (history_nodup (le_refl L)) (by simpa using hL)
    (fun i => (mem_history _ i).mpr i.isLt) (by change (s.1 : ℚ) ≠ 0; exact_mod_cast hs.1.ne' : (liftPair s).1 ≠ 0) eq
  simpa using bound

#print axioms Arxiv.«1207.5099».CycleHeight.actual_transfer
#print axioms Arxiv.«1207.5099».CycleHeight.actual_period_divisors

end Arxiv.«1207.5099».CycleHeight
