import LychrelNineSumInterval

/-! Disjoint decimal windows for an early palindrome in the original iteration. -/
namespace LychrelNumbers.NineRuns

abbrev Decimal := Fin 10
abbrev Window (L : ℕ) := Fin L → Decimal × Decimal

def numDigit (n i : ℕ) : Decimal := ⟨digit n i, Nat.mod_lt _ (by decide)⟩

def facingWindow (n a L : ℕ) : Window L := fun i =>
  (numDigit n (a+i),numDigit n (width n-1-(a+i)))

def seed {u : ℕ} (v : Fin u → Decimal) : Window (u+3) := fun i =>
  if h : 2 ≤ i.val ∧ i.val < u+2 then
    let x := v ⟨i.val-2,by omega⟩
    (x,⟨9-x.val,by omega⟩)
  else if i.val=0 then (9,9) else (0,0)

private theorem seed_middle {u : ℕ} (v : Fin u → Decimal) (i : Fin u) :
    seed v ⟨i.val+2,by omega⟩ = (v i,⟨9-(v i).val,by omega⟩) := by
  simp [seed,i.isLt]

theorem seed_injective (u : ℕ) : Function.Injective (@seed u) := by
  intro f g h
  funext i
  have eq := congrFun h ⟨i.val+2,by omega⟩
  rw [seed_middle,seed_middle] at eq
  exact congrArg Prod.fst eq

def Early (T n : ℕ) := ∃ t ≤ T, IsPalindrome10 (lychrelStep^[t] n)

theorem seed_obstruction {T n a : ℕ} (hp : 0 < T) (cap : a+(2*T+3) ≤ width n)
    (v : Fin (2*T) → Decimal) (word : facingWindow n a _ = seed v) : ¬ Early T n := by
  let u := 2*T
  have at_pos {j : ℕ} (hj : j < u+3) :
      (columns n).sum (a+j) = ((seed v ⟨j,hj⟩).1.val + (seed v ⟨j,hj⟩).2.val) := by
    have w := congrFun word ⟨j,hj⟩
    change (numDigit n (a+j),numDigit n (width n-1-(a+j))) = _ at w
    change digit n (a+j) + digit (rev10 n) (a+j) = _
    rw [digit_reverse (by dsimp [u] at hj; omega)]
    exact congrArg (fun p : Decimal × Decimal => p.1.val + p.2.val) w
  have first : (columns n).sum a = 18 := by
    simpa [seed] using at_pos (j:=0) (by omega)
  have l : (columns n).sum (a+1) = 0 := by
    simpa [seed] using at_pos (j:=1) (by omega)
  have r : (columns n).sum (a+(u+2)) = 0 := by
    simpa [seed,u] using at_pos (j:=u+2) (by omega)
  have inner (i : ℕ) (h1 : a+1 < i) (h2 : i < a+(u+2)) :
      (columns n).sum i = 9 := by
    let j : Fin (2*T) := ⟨i-(a+2),by dsimp [u] at h2; omega⟩
    have eq : a+(j.val+2) = i := by dsimp [j]; omega
    have h := at_pos (j:=j.val+2) (by dsimp [u]; omega)
    rw [eq,seed_middle] at h
    have small := (v j).isLt
    change (columns n).sum i = (v j).val + (9-(v j).val) at h
    omega
  rintro ⟨t,ht,pal⟩
  cases t with
  | zero =>
    change IsPalindrome10 n at pal
    have sm := inner (a+2) (by omega) (by dsimp [u]; omega)
    have hi : a+2 < width n := by omega
    change digit n (a+2) + digit (rev10 n) (a+2) = 9 at sm
    rw [show rev10 n=n from pal] at sm
    omega
  | succ t =>
    cases t with
    | zero => exact (obstructs_step (by omega : a<width n) (by omega)) pal
    | succ t =>
      apply seeded_delay (n:=n) (a:=a+1) (b:=a+(u+2)) (k:=t)
        (by dsimp [u]; omega) l r inner (by dsimp [u]; omega) pal

#print axioms LychrelNumbers.NineRuns.seed_injective
#print axioms LychrelNumbers.NineRuns.seed_obstruction
end LychrelNumbers.NineRuns
