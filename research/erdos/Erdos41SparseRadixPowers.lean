import Erdos41RecognizedTripleSums

/-! Powers of a radix greater than the tuple size have unique tuple sums.
Three deterministic states recognize their digits. -/

open Finset Erdos41 Erdos41DigitCutStates Erdos41NonuniformDigitBound
  Erdos41RecognizedTripleSums

namespace Erdos41SparseRadixPowers

def powers (b : ℕ) : Set ℕ := Set.range (fun i : ℕ => b^i)

theorem sum_cap (I : Multiset ℕ) (v : ℕ) (h : ∀ x ∈ I, x ≤ v) : I.sum ≤ I.card*v := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons a I ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have tail := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simpa only [Multiset.sum_cons,Multiset.card_cons,Nat.succ_mul,add_comm a,add_comm v] using
      add_le_add tail ha

theorem max_exists {I : Multiset ℕ} (hn : 0 < I.card) :
    ∃ v ∈ I, ∀ x ∈ I, x ≤ v := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp hn
  have ne : I.toFinset.Nonempty := ⟨x, by simpa using hx⟩
  exact ⟨I.toFinset.max' ne, by simpa using max'_mem I.toFinset ne,
    fun x hx => le_max' _ _ (by simpa using hx)⟩

theorem separated {I J : Multiset ℕ} {b v u : ℕ} (hb : 1 < b) (hj : J.card < b)
    (vi : b^v ∈ I) (uj : ∀ x ∈ J, x ≤ b^u) (uv : u < v) : J.sum < I.sum := by
  obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem vi
  calc
    J.sum ≤ J.card*b^u := sum_cap _ _ uj
    _ < b*b^u := Nat.mul_lt_mul_of_pos_right hj (pow_pos (by omega) _)
    _ = b^(u+1) := (pow_succ' _ _).symm
    _ ≤ b^v := Nat.pow_le_pow_right (by omega) uv
    _ ≤ I.sum := by rw [e,Multiset.sum_cons];omega

theorem unique {b : ℕ} (hb : 1 < b) (k : ℕ) (hk : k < b) : NtupleCondition (powers b) k := by
  induction k with
  | zero =>
    intro I J _ _ ci cj _
    simp_all
  | succ k ih =>
    intro I J ai aj ci cj sums
    obtain ⟨v,vI,vmax⟩ := max_exists (by omega : 0 < I.card)
    obtain ⟨u,uJ,umax⟩ := max_exists (by omega : 0 < J.card)
    obtain ⟨iv,rfl⟩ := ai v vI
    obtain ⟨iu,rfl⟩ := aj u uJ
    have same : iv = iu := by
      rcases lt_trichotomy iv iu with h|h|h
      · exact False.elim ((ne_of_lt (separated hb (ci ▸ hk) uJ vmax h)) sums)
      · exact h
      · exact False.elim ((ne_of_lt (separated hb (cj ▸ hk) vI umax h)) sums.symm)
    subst iu
    obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem vI
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem uJ
    simp only [Multiset.card_cons, Nat.add_right_cancel_iff] at ci cj
    simp only [Multiset.sum_cons, Nat.add_left_cancel_iff] at sums
    rw [ih (by omega) T U (fun _ h => ai _ (Multiset.mem_cons_of_mem h))
      (fun _ h => aj _ (Multiset.mem_cons_of_mem h)) ci cj sums]

theorem count_window {b : ℕ} (hb : 1 < b) (L : ℕ) :
    (windowSet (powers b) b L).card = L := by
  have eqn : windowSet (powers b) b L = (range L).image (fun i : ℕ => b^i) := by
    ext x
    simp only [mem_window,mem_image,mem_range]
    constructor
    · rintro ⟨sz,i,rfl⟩
      exact ⟨i,(Nat.pow_lt_pow_iff_right hb).mp sz,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨Nat.pow_lt_pow_right hb hi,⟨i,rfl⟩⟩
  rw [eqn,card_image_of_injective _ (Nat.pow_right_injective hb),card_range]

def step (_ : ℕ) (q : Fin 3) (d : ℕ) : Fin 3 :=
  if d = 0 then q else if d = 1 ∧ q = 0 then 1 else 2

theorem power_digit {b : ℕ} (hb : 1 < b) (x : ℕ) :
    x ∈ powers b ↔ (x % b = 0 ∧ x / b ∈ powers b) ∨ x = 1 := by
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact Or.inr (by simp)
    | succ i =>
      left
      change b^(i+1)%b = 0 ∧ b^(i+1)/b ∈ powers b
      rw [pow_succ]
      simpa [Nat.pos_of_ne_zero (by omega : b ≠ 0)] using
        (show b^i ∈ powers b from ⟨i,rfl⟩)
  · rintro (⟨zero,i,hi⟩|rfl)
    · refine ⟨i+1, ?_⟩
      change b^(i+1) = x
      have e := Nat.mod_add_div x b
      simpa [pow_succ',hi,zero] using e
    · exact ⟨0,by simp⟩

theorem scan {b : ℕ} (hb : 1 < b) (L i x : ℕ) (sz : x < b^L) :
    (readDigits b step L i 0 x = 1 ↔ x ∈ powers b) ∧
    (readDigits b step L i 1 x = 1 ↔ x = 0) ∧ readDigits b step L i 2 x ≠ 1 := by
  induction L generalizing i x with
  | zero =>
    have : x=0 := by simpa using sz
    subst x
    have nz : 0 ∉ powers b := by
      rintro ⟨j,h⟩
      exact (ne_of_gt (pow_pos (by omega) j)) h
    simp [readDigits,nz]
  | succ L ih =>
    have sz' : x/b < b^L := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using sz)
    obtain ⟨h0,h1,h2⟩ := ih (i+1) (x/b) sz'
    have rep := Nat.mod_add_div x b
    by_cases d0 : x%b = 0
    · have eqzero : x/b=0 ↔ x=0 := ⟨fun h => by simpa [h,d0] using rep.symm, by rintro rfl;simp⟩
      have nx : x ≠ 1 := by rintro rfl;exact (Nat.ne_of_lt (by decide : 0<1)) (d0.symm.trans (Nat.mod_eq_of_lt hb))
      have pw : x ∈ powers b ↔ x/b ∈ powers b := by rw [power_digit hb x];simp [d0,nx]
      simpa only [readDigits,step,if_pos d0,pw,←eqzero] using And.intro h0 (And.intro h1 h2)
    · have nx : x ≠ 0 := by rintro rfl;simp at d0
      by_cases d1 : x%b = 1
      · have e : x/b=0 ↔ x=1 := ⟨fun h => by simpa [d1,h] using rep.symm,
          fun h => by subst x;exact Nat.div_eq_of_lt hb⟩
        have pw : x ∈ powers b ↔ x=1 := by rw [power_digit hb x];simp [d0]
        simp [readDigits,step,d1,h2,h1,e,pw,nx]
      · have no : x ≠ 1 := by rintro rfl;exact d1 (Nat.mod_eq_of_lt hb)
        have pw : x ∉ powers b := by rw [power_digit hb x];simp [d0,no]
        simp [readDigits,step,d0,d1,h2,pw,nx]

theorem recognized {b : ℕ} (hb : 1 < b) : Programs (powers b) b (fun _ => 3) := by
  intro L
  exact ⟨step,0,(· = 1),fun x hx => (scan hb L 0 x hx).1.symm⟩

end Erdos41SparseRadixPowers
