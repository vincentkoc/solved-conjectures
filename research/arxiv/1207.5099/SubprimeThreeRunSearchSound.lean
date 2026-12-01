import SubprimeThreeRunSearch

/-! Soundness of the finite divisor search for every positive solution of the return equation. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

theorem verify_sound (t : Template) (ok : Divisors → Bool) (d : Divisors)
    (ht : 2 ≤ t.length) (seen : ∀ i : Slot, some i ∈ t)
    (pos : ∀ i, 0 < d i) (ad : ∀ i, allowed (d i) = true) (z : evalScore t d = 0)
    (fuel : ℕ) (u : List Slot) (seed : Divisors) (k : ℕ)
    (fixed : ∀ i, i ∉ u → seed i = d i) (keys : ∀ i ∈ u, k ≤ key i (d i))
    (checked : verify t ok fuel u seed k = true) : ok d = true := by
  induction fuel generalizing u seed k with
  | zero =>
    obtain ⟨hu,ho⟩ := Bool.and_eq_true_iff.mp checked
    have he : u = [] := List.isEmpty_iff.mp hu
    subst u
    convert ho using 1
    exact congrArg ok (funext (fun i => (fixed i (by simp)).symm))
  | succ fuel ih =>
    cases u with
    | nil =>
      have he : seed = d := funext (fun i => fixed i (by simp))
      simpa only [verify,he] using checked
    | cons j js =>
      let u := j::js
      let f (v : ℕ) := evalScore t (fill u seed v)
      let B := candidateCutoff js.isEmpty f
      have fz : f 0 < 0 := zero_strict fixed z pos ht j List.mem_cons_self (seen j)
      have lm (i : Slot) (hi : i ∈ u) : lowerDen k ≤ d i := by
        have h := keys i hi
        have := pos i
        have := i.isLt
        unfold lowerDen key at *
        omega
      have fl : 0 ≤ f (lowerDen k) := ceiling_nonneg fixed z pos (by simp [lowerDen]) lm
      have clean : ¬(0 ≤ f 0 ∨ f (lowerDen k) < 0) := by omega
      change (if 0 ≤ f 0 ∨ f (lowerDen k) < 0 then true else
        if 0 ≤ f (B+1) then false else if js.isEmpty then _ else _) = true at checked
      rw [if_neg clean] at checked
      by_cases tooSmall : 0 ≤ f (B+1)
      · simp [tooSmall] at checked
      rw [if_neg tooSmall] at checked
      have hn : u.toFinset.Nonempty := ⟨j, by simp [u]⟩
      obtain ⟨i,his,minimal⟩ := u.toFinset.exists_min_image (fun v => key v (d v)) hn
      have hi : i ∈ u := List.mem_toFinset.mp his
      have dle (v : Slot) (hv : v ∈ u) : d i ≤ d v := by
        have h := minimal v (List.mem_toFinset.mpr hv)
        have := v.isLt
        have := i.isLt
        unfold key at h
        omega
      have dib : d i ≤ B := by
        by_contra! h
        exact tooSmall (ceiling_nonneg fixed z pos (Nat.succ_pos B)
          (fun v hv => le_trans h (dle v hv)))
      by_cases empty : js.isEmpty = true
      · have nil : js = [] := List.isEmpty_iff.mp empty
        have eqi (v : Slot) (hv : v ∈ u) : v = i := by
          have hj : i=j := by simpa [u,nil] using hi
          simpa [u,nil,hj] using hv
        have ck : (B ≤ 1 || 0 < f (B-1)) && (f B != 0 || ok (fill u seed B)) := by
          rw [if_pos empty] at checked
          exact checked
        obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp ck
        have hB : d i = B := by
          by_contra! h
          have below : d i ≤ B-1 := by omega
          have hf : f (B-1) ≤ 0 := floor_nonpos fixed z pos (fun v hv => eqi v hv ▸ below)
          have := pos i
          simp at cl
          omega
        have eq : fill u seed B = d := same_fill fixed (fun v hv => eqi v hv ▸ hB)
        have ze : f B = 0 := by change evalScore t (fill u seed B)=0; rwa [eq]
        rw [← eq]
        simpa only [ze,bne_self_eq_false,Bool.false_or] using cr
      · rw [if_neg empty] at checked
        have pick := List.all_eq_true.mp checked i hi
        have hv : d i - 1 ∈ List.range B := by
          rw [List.mem_range]
          have := pos i
          omega
        have v := List.all_eq_true.mp pick (d i-1) hv
        have plus : d i-1+1=d i := by have := pos i; omega
        simp only [plus,ad i,decide_eq_true (keys i hi),Bool.and_self,if_true] at v
        apply ih (u.filter (· ≠ i)) (Function.update seed i (d i)) (key i (d i)) _ _ v
        · intro q hq
          by_cases eq : q = i
          · simp [eq]
          · rw [Function.update_of_ne eq]
            apply fixed q
            intro hqu
            exact hq (List.mem_filter.mpr ⟨hqu,by simp [eq]⟩)
        · intro q hq
          exact minimal q (List.mem_toFinset.mpr (List.mem_filter.mp hq).1)

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.verify_sound
