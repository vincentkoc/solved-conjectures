import SubprimeThreeRunAffineScore

/-! Solve the last divisor from the affine score, after fixing the smaller of the last two. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

def assignTwo (d : Divisors) (i j : Slot) (x y : ℕ) : Divisors :=
  Function.update (Function.update d i x) j y

structure Corners where
  zz : ℤ
  oz : ℤ
  zo : ℤ
  oo : ℤ

def corners (F : Divisors → ℤ) (d : Divisors) (i j : Slot) : Corners :=
  ⟨F (assignTwo d i j 0 0),F (assignTwo d i j 1 0),
   F (assignTwo d i j 0 1),F (assignTwo d i j 1 1)⟩

def Corners.slope (p : Corners) (x : ℕ) : ℤ := p.oz+((x:ℤ)-1)*p.zz
def Corners.intercept (p : Corners) (x : ℕ) : ℤ := p.oo-p.oz+((x:ℤ)-1)*(p.zo-p.zz)
def Corners.swap (p : Corners) : Corners := ⟨p.zz,p.zo,p.oz,p.oo⟩

theorem assign_comm (d : Divisors) {i j : Slot} (h : i≠j) (x y : ℕ) :
    assignTwo d i j x y = assignTwo d j i y x := by
  exact Function.update_comm h _ _ _

theorem corners_swap (F : Divisors → ℤ) (d : Divisors) {i j : Slot} (h : i≠j) :
    (corners F d i j).swap = corners F d j i := by
  unfold corners Corners.swap
  simp only [assign_comm d h]

theorem corner_formula {t : Template} (c : ∀ i : Slot, t.count (some i)=1)
    (F : Divisors → ℤ) (hf : ∀ d, evalScore t d = F d) (seed : Divisors)
    {i j : Slot} (h : i≠j) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    let p := corners F seed i j
    F (assignTwo seed i j x y) = p.slope x*y+p.intercept x ∧
    F (assignTwo seed i j x 0) = p.slope x := by
  have up (k v : Slot) (p q : ℕ) (hq : 0 < q) :
      F (assignTwo seed k v p q) = F (assignTwo seed k v p 1) +
      ((q:ℤ)-1)*F (assignTwo seed k v p 0) := by
    simpa only [assignTwo,← hf] using affine_update (c v) (Function.update seed k p) hq
  have side (v : ℕ) : F (assignTwo seed i j x v) = F (assignTwo seed i j 1 v) +
      ((x:ℤ)-1)*F (assignTwo seed i j 0 v) := by
    simpa only [assign_comm seed h.symm] using up j i v x hx
  constructor
  · rw [up i j x y hy,side 1,side 0]
    unfold Corners.slope Corners.intercept corners
    ring
  · exact side 0

def linearTest (p : Corners) (ok : Divisors → Bool) (seed : Divisors)
    (i j : Slot) (x : ℕ) : Bool :=
  let G := -(p.slope x)
  let C := p.intercept x
  if G ≤ 0 ∨ C ≤ 0 then true else
    let y := C.toNat / G.toNat
    if G.toNat*y = C.toNat then ok (assignTwo seed i j x y) else true

theorem linear_sound {t : Template} (count : ∀ i : Slot, t.count (some i)=1)
    (seen : ∀ i : Slot, some i ∈ t) (ht : 2 ≤ t.length) (F : Divisors → ℤ)
    (hf : ∀ d, evalScore t d = F d) (ok : Divisors → Bool) {seed d : Divisors}
    {i j : Slot} (ne : i≠j) (fixed : ∀ v, v≠i → v≠j → seed v = d v)
    (pos : ∀ v, 0 < d v) (z : evalScore t d = 0)
    (h : linearTest (corners F seed i j) ok seed i j (d i) = true) : ok d = true := by
  let x := d i
  let y := d j
  let p := corners F seed i j
  have eq : assignTwo seed i j x y = d := by
    funext k
    by_cases hj : k=j
    · subst k; simp [assignTwo,y]
    by_cases hi : k=i
    · subst k; simp [assignTwo,ne,x]
    simp [assignTwo,hj,hi,fixed k hi hj]
  have lo (v : Slot) : Below (assignTwo seed i j x 0 v) (d v) := by
    by_cases hj : v=j
    · subst v; exact Or.inl (by simp [assignTwo])
    have e : assignTwo seed i j x 0 v=d v := by
      rw [← congrFun eq v]
      simp [assignTwo,hj]
    exact Or.inr ⟨pos v,e.ge⟩
  have ls := score_strict_lower ht z lo pos (seen j) (by simp [assignTwo])
  have zz : F (assignTwo seed i j x y)=0 := by rw [eq,← hf,z]
  obtain ⟨q,sl⟩ := corner_formula count F hf seed ne (pos i) (pos j)
  change F (assignTwo seed i j x y)=p.slope x*(y:ℤ)+p.intercept x at q
  change F (assignTwo seed i j x 0)=p.slope x at sl
  have gs : 0 < -(p.slope x) := by rw [← sl,← hf]; omega
  have ci : p.intercept x = (-(p.slope x))*(y:ℤ) := by linear_combination zz-q
  have cy : 0 < p.intercept x := by rw [ci]; exact mul_pos gs (by exact_mod_cast pos j)
  have cn : (p.intercept x).toNat = (-(p.slope x)).toNat*y := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg cy.le,Int.toNat_of_nonneg gs.le,ci]
  have gn : 0 < (-(p.slope x)).toNat := by omega
  change linearTest p ok seed i j x = true at h
  unfold linearTest at h
  simp only [show ¬ (-(p.slope x) ≤ 0 ∨ p.intercept x ≤ 0) by omega,if_false,cn,
    Nat.mul_div_cancel_left _ gn,eq] at h
  exact h

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.corner_formula
#print axioms Arxiv.«1207.5099».ThreeRun.linear_sound
