import SubprimeThreeRunPairEquation
import SubprimeThreeRunBlockCheck

/-! Bound the least divisor, then solve the remaining two-divisor equation exactly. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

def boundNode (F : Divisors → ℤ) (u : List Slot) (d : Divisors) (k : ℕ)
    (visit : ℕ → Bool) : Bool :=
  let f v := F (fill u d v)
  if 0 ≤ f 0 ∨ f (lowerDen k) < 0 then true else
    let B := cutoff f
    decide (f (B+1) < 0) && visit B

theorem boundNode_sound {t : Template} {d seed : Divisors} {u : List Slot} {k : ℕ}
    {F : Divisors → ℤ} (hf : ∀ a, evalScore t a=F a)
    (ht : 2 ≤ t.length) (seen : ∀ i : Slot, some i ∈ t)
    (pos : ∀ i, 0 < d i) (z : evalScore t d=0)
    (fixed : ∀ i, i ∉ u → seed i=d i) (keys : ∀ i ∈ u, k ≤ key i (d i))
    {j : Slot} (hj : j ∈ u) {visit : ℕ → Bool} (h : boundNode F u seed k visit=true) :
    ∃ B i, visit B=true ∧ i ∈ u ∧ d i ≤ B ∧ ∀ v ∈ u, key i (d i) ≤ key v (d v) := by
  let f v := F (fill u seed v)
  have fz : f 0 < 0 := by simpa only [f,← hf] using zero_strict fixed z pos ht j hj (seen j)
  have lm (i : Slot) (hi : i ∈ u) : lowerDen k ≤ d i := by
    have h := keys i hi
    have := pos i
    have := i.isLt
    unfold lowerDen key at *
    omega
  have fl : 0 ≤ f (lowerDen k) := by simpa only [f,← hf] using ceiling_nonneg fixed z pos (by simp [lowerDen]) lm
  have clean : ¬ (0 ≤ f 0 ∨ f (lowerDen k) < 0) := by omega
  let B := cutoff f
  change (if 0 ≤ f 0 ∨ f (lowerDen k) < 0 then true else decide (f (B+1)<0) && visit B)=true at h
  rw [if_neg clean] at h
  obtain ⟨neg,checked⟩ := Bool.and_eq_true_iff.mp h
  have neg' := of_decide_eq_true neg
  obtain ⟨i,hi,hm⟩ := u.toFinset.exists_min_image (fun v => key v (d v)) ⟨j,List.mem_toFinset.mpr hj⟩
  have min (v : Slot) (hv : v ∈ u) := hm v (List.mem_toFinset.mpr hv)
  refine ⟨B,i,checked,List.mem_toFinset.mp hi,?_,min⟩
  by_contra! hB
  have lo (v : Slot) (hv : v ∈ u) : B+1 ≤ d v := by
    have h := min v hv
    have := i.isLt
    have := v.isLt
    unfold key at h
    omega
  have h' : 0 ≤ f (B+1) := by simpa only [f,← hf] using ceiling_nonneg fixed z pos (Nat.succ_pos B) lo
  omega

def verifyPairs (F : Divisors → ℤ) (ok : Divisors → Bool) :
    ℕ → List Slot → Divisors → ℕ → Bool
  | 0, _, _, _ => false
  | _+1, i::j::[], seed, k =>
    boundNode F [i,j] seed k fun B =>
      let p := corners F seed i j
      (List.range B).all fun v =>
        linearTest p ok seed i j (v+1) && linearTest p.swap ok seed j i (v+1)
  | fuel+1, i::j::l::rest, seed, k =>
    let u := i::j::l::rest
    boundNode F u seed k fun B =>
      u.all fun a => (List.range B).all fun v =>
        if allowed (v+1) && decide (k ≤ key a (v+1)) then
          verifyPairs F ok fuel (u.filter (· ≠ a)) (Function.update seed a (v+1)) (key a (v+1))
        else true
  | _+1, _, _, _ => false

theorem pairs_sound {t : Template} (count : ∀ i : Slot, t.count (some i)=1)
    {d : Divisors} (F : Divisors → ℤ) (hf : ∀ a, evalScore t a=F a) (ok : Divisors → Bool)
    (ht : 2 ≤ t.length) (seen : ∀ i : Slot, some i ∈ t)
    (pos : ∀ i, 0 < d i) (ad : ∀ i, allowed (d i)=true) (z : evalScore t d=0)
    (fuel : ℕ) (u : List Slot) (seed : Divisors) (k : ℕ) (nd : u.Nodup)
    (fixed : ∀ i, i ∉ u → seed i=d i) (keys : ∀ i ∈ u, k ≤ key i (d i))
    (checked : verifyPairs F ok fuel u seed k=true) : ok d=true := by
  induction fuel generalizing u seed k with
  | zero => contradiction
  | succ fuel ih =>
    match u with
    | [] | [_] => contradiction
    | [i,j] =>
      have ne : i ≠ j := by simpa using nd
      obtain ⟨B,a,all,ha,cap,_⟩ := boundNode_sound hf ht seen pos z fixed keys
        (j:=i) List.mem_cons_self checked
      have ix : d a-1 ∈ List.range B := List.mem_range.mpr (by have := pos a; omega)
      have plus : d a-1+1=d a := by have := pos a; omega
      have hit := List.all_eq_true.mp all (d a-1) ix
      simp only [plus] at hit
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hit
      rcases List.mem_cons.mp ha with rfl | h
      · exact linear_sound count seen ht F hf ok ne
          (fun v vi vj => fixed v (by simp [vi,vj])) pos z left
      · have eq : a=j := List.mem_singleton.mp h
        subst a
        rw [corners_swap F seed ne] at right
        exact linear_sound count seen ht F hf ok ne.symm
          (fun v vj vi => fixed v (by simp [vi,vj])) pos z right
    | i::j::l::rest =>
      let u := i::j::l::rest
      rw [verifyPairs] at checked
      obtain ⟨B,a,all,ha,cap,min⟩ := boundNode_sound hf ht seen pos z fixed keys
        (j:=i) List.mem_cons_self checked
      have ix : d a-1 ∈ List.range B := List.mem_range.mpr (by have := pos a; omega)
      have plus : d a-1+1=d a := by have := pos a; omega
      have inner := List.all_eq_true.mp all a ha
      have hit := List.all_eq_true.mp inner (d a-1) ix
      simp only [plus,ad a,decide_eq_true (keys a ha),Bool.and_self,if_true] at hit
      apply ih (u.filter (· ≠ a)) (Function.update seed a (d a)) (key a (d a))
        (nd.filter _) _ _ hit
      · intro v hv
        by_cases eq : v = a
        · simp [eq]
        · rw [Function.update_of_ne eq]
          exact fixed v (fun h => hv (List.mem_filter.mpr ⟨h,by simp [eq]⟩))
      · intro v hv
        exact min v (List.mem_filter.mp hv).1

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.boundNode_sound
#print axioms Arxiv.«1207.5099».ThreeRun.pairs_sound
