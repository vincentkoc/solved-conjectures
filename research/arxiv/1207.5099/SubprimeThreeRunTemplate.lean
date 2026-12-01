import SubprimeThreeRunScore

/-! The six node divisors in three successive runs and their monotone return test. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open CycleHeight

abbrev Slot := Fin 6
abbrev Divisors := Slot → ℕ
abbrev Template := List (Option Slot)

def entry (d : Divisors) : Option Slot → ℕ
  | none => 2
  | some i => d i

def runSlots (n : ℕ) (p q : Slot) : Template := List.replicate n none ++ [some q,some p]

def slots (a b c : ℕ) : Template := runSlots c 4 5 ++ runSlots b 2 3 ++ runSlots a 0 1

def evalScore (t : Template) (d : Divisors) : ℤ := score (t.map (entry d))

def evalMass (t : Template) (d : Divisors) : ℚ :=
  mass (fun i => entry d (t.get i)) (closedPaths (List.finRange t.length))

theorem map_slots (t : Template) (d : Divisors) :
    (List.finRange t.length).map (fun i => entry d (t.get i)) = t.map (entry d) := by
  change (List.finRange t.length).map (entry d ∘ t.get) = _
  rw [← List.map_map,List.map_get_finRange]

theorem eval_identity (t : Template) (d : Divisors) :
    (evalScore t d : ℚ) = (scaled (t.map (entry d))).den * (evalMass t d-1) := by
  have h := score_identity (fun i => entry d (t.get i)) (List.nodup_finRange t.length)
  rwa [map_slots] at h

theorem eval_mono (t : Template) {a b : Divisors} (h : ∀ i, Below (a i) (b i)) :
    evalMass t a ≤ evalMass t b := by
  apply mass_le
  intro i
  cases t.get i with
  | none => exact Or.inr ⟨show 0 < 2 by decide,le_rfl⟩
  | some j => exact h j

theorem eval_strict (t : Template) (ht : 2 ≤ t.length) {a b : Divisors}
    (h : ∀ i, Below (a i) (b i)) (hb : ∀ i, 0 < b i) {j : Slot}
    (hj : some j ∈ t) (hz : a j = 0) : evalMass t a < evalMass t b := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
  apply strict_lower (s:=List.finRange t.length) (by simpa using ht)
  · intro k
    cases t.get k with
    | none => exact Or.inr ⟨show 0 < 2 by decide,le_rfl⟩
    | some v => exact h v
  · intro k
    cases t.get k with
    | none => exact (show 0 < 2 by decide)
    | some v => exact hb v
  · exact List.mem_finRange i
  · rw [hi]
    exact hz

theorem eq_one_of_score_zero {t : Template} {a : Divisors} (z : evalScore t a = 0) :
    evalMass t a = 1 := by
  have e := eval_identity t a
  rw [z,Int.cast_zero] at e
  have hp : (0 : ℚ) < (scaled (t.map (entry a))).den := by exact_mod_cast scale_pos _
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hp.ne')

theorem score_upper {t : Template} {a b : Divisors} (z : evalScore t a = 0)
    (h : ∀ i, Below (a i) (b i)) : 0 ≤ evalScore t b := by
  have hb := eval_mono t h
  rw [eq_one_of_score_zero z] at hb
  have hp : (0 : ℚ) ≤ (scaled (t.map (entry b))).den := by positivity
  exact_mod_cast (show (0:ℚ) ≤ evalScore t b by rw [eval_identity]; exact mul_nonneg hp (by linarith))

theorem score_lower {t : Template} {a b : Divisors} (z : evalScore t b = 0)
    (h : ∀ i, Below (a i) (b i)) : evalScore t a ≤ 0 := by
  have ha := eval_mono t h
  rw [eq_one_of_score_zero z] at ha
  have hp : (0 : ℚ) ≤ (scaled (t.map (entry a))).den := by positivity
  exact_mod_cast (show (evalScore t a:ℚ) ≤ 0 by rw [eval_identity]; exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith))

theorem score_strict_lower {t : Template} (ht : 2 ≤ t.length) {a b : Divisors}
    (z : evalScore t b = 0) (h : ∀ i, Below (a i) (b i)) (hb : ∀ i, 0 < b i)
    {j : Slot} (hj : some j ∈ t) (hz : a j = 0) : evalScore t a < 0 := by
  have ha := eval_strict t ht h hb hj hz
  rw [eq_one_of_score_zero z] at ha
  have hp : (0 : ℚ) < (scaled (t.map (entry a))).den := by exact_mod_cast scale_pos _
  exact_mod_cast (show (evalScore t a:ℚ) < 0 by rw [eval_identity]; exact mul_neg_of_pos_of_neg hp (by linarith))

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.eval_identity
#print axioms Arxiv.«1207.5099».ThreeRun.score_strict_lower
