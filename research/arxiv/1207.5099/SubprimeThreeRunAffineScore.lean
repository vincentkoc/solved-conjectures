import SubprimeThreeRunBlockScore

/-! Affine dependence of the integer score on each positive node divisor. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

def signedMass (m : Scaled) (e : Bool) : ℤ :=
  (m.a:ℤ)+m.e+(if e then -(m.last:ℤ) else (m.last:ℤ))-m.den

theorem score_as_mass (w : List ℕ) :
    score w = signedMass (scaled w) (decide (w.length%2=0)) := by simp [score,signedMass]

theorem matrix_affine (U V : Scaled) (e : Bool) {x : ℕ} (hx : 0 < x) :
    signedMass (product U (product (scaled [x]) V)) e =
      signedMass (product U (product (scaled [1]) V)) e +
      ((x:ℤ)-1)*signedMass (product U (product (scaled [0]) V)) e := by
  cases e <;> simp [signedMass,product,scaled,Scaled.push,unitNum,unitDen,hx.ne'] <;> ring

theorem untouched (d : Divisors) {i : Slot} {t : Template} (h : some i ∉ t) (x : ℕ) :
    t.map (entry (Function.update d i x)) = t.map (entry d) := by
  apply List.map_congr_left
  intro e he
  cases e with
  | none => rfl
  | some j =>
    have ji : j≠i := fun e => h (e ▸ he)
    exact Function.update_of_ne ji _ _

theorem slot_count (a b c : ℕ) (i : Slot) : (slots a b c).count (some i) = 1 := by
  fin_cases i <;> simp [slots,runSlots,List.count_replicate]

theorem affine_update {t : Template} {i : Slot} (once : t.count (some i)=1)
    (d : Divisors) {x : ℕ} (hx : 0 < x) :
    evalScore t (Function.update d i x) = evalScore t (Function.update d i 1) +
      ((x:ℤ)-1)*evalScore t (Function.update d i 0) := by
  have mem : some i ∈ t := List.count_pos_iff.mp (by omega)
  obtain ⟨l,r,hr⟩ := List.append_of_mem mem
  have ex : t=l++[some i]++r := by simpa using hr
  have cnt : l.count (some i)+r.count (some i)+1=1 := by
    rw [ex] at once
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using once
  have hl : some i ∉ l := List.count_eq_zero.mp (by omega)
  have ht : some i ∉ r := List.count_eq_zero.mp (by omega)
  have eval (v : ℕ) : evalScore t (Function.update d i v) =
      signedMass (product (scaled (l.map (entry d))) (product (scaled [v]) (scaled (r.map (entry d)))))
        (decide (t.length%2=0)) := by
    unfold evalScore
    rw [score_as_mass,List.length_map]
    have word : t.map (entry (Function.update d i v)) = l.map (entry d) ++ ([v] ++ r.map (entry d)) := by
      rw [ex]
      simp [untouched d hl,untouched d ht,entry,List.append_assoc]
    rw [word,scaled_append,scaled_append]
  rw [eval x,eval 1,eval 0]
  exact matrix_affine _ _ _ hx

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.affine_update
