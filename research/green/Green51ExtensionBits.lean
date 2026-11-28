import Green51FrameMaps

/-! # Packed certificates for exhaustive one-point extensions -/

open Green51FrameMaps
namespace Green51ExtensionBits

def mark (s x : ℕ) := s ||| (1 <<< x)

private theorem marked (s x i : ℕ) :
    (mark s x).testBit i=true ↔ s.testBit i=true ∨ i=x := by
  simp only [mark,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq]
  tauto

/-- The low sixteen bits record a source label and one of sixteen maps. -/
def advance (maps : List (ℕ × Columns)) (s edge : ℕ) : ℕ :=
  let x := edge / 16
  if s.testBit x then
    match maps[edge%16]? with
    | some (t,cs) => mark s (applyWord t cs x)
    | none => s
  else s

private theorem advance_sound (P : ℕ → Prop) (maps : List (ℕ × Columns))
    (stable : ∀ m∈maps, ∀ x,P x → P (applyWord m.1 m.2 x))
    (s edge : ℕ) (prior : ∀ i,s.testBit i=true → P i) :
    ∀ i,(advance maps s edge).testBit i=true → P i := by
  intro i hi
  unfold advance at hi
  dsimp only at hi
  split at hi
  next active =>
    split at hi
    next t cs elem =>
      rcases (marked _ _ _).mp hi with h|rfl
      · exact prior _ h
      · exact stable (t,cs) (List.mem_of_getElem? elem) _ (prior _ active)
    next => exact prior _ hi
  next => exact prior _ hi

def runWord (maps : List (ℕ × Columns)) : ℕ → ℕ → ℕ → ℕ
  | 0,_,s => s
  | n+1,w,s => runWord maps n (w >>> 16) (advance maps s (w%65536))

def run (maps : List (ℕ × Columns)) (w : List (ℕ × ℕ)) (s : ℕ) :=
  w.foldl (fun acc p => runWord maps p.1 p.2 acc) s

theorem run_sound (P : ℕ → Prop) (maps : List (ℕ × Columns))
    (stable : ∀ m∈maps, ∀ x,P x → P (applyWord m.1 m.2 x))
    (w : List (ℕ × ℕ)) (s : ℕ) (prior : ∀ i,s.testBit i=true → P i) :
    ∀ i,(run maps w s).testBit i=true → P i := by
  have pack (n a v : ℕ) (prop : ∀ i,v.testBit i=true → P i) :
      ∀ i,(runWord maps n a v).testBit i=true → P i := by
    induction n generalizing a v with
    | zero => exact prop
    | succ n ih => exact ih _ _ (advance_sound P maps stable _ _ prop)
  induction w generalizing s with
  | nil => exact prior
  | cons p ps ih => exact ih _ (pack _ _ _ prior)

def bits (xs : List ℕ) := xs.foldl mark 0

theorem bits_spec (xs : List ℕ) (i : ℕ) : (bits xs).testBit i=true ↔ i∈xs := by
  have gen (a : ℕ) : (xs.foldl mark a).testBit i=true ↔ a.testBit i=true ∨ i∈xs := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons,ih,marked,List.mem_cons];tauto
  simpa [bits] using gen 0

theorem exhaustive {width bad hit : ℕ} (h : bad ||| hit=2^width-1) (i : ℕ) (low : i<width)
    (ok : bad.testBit i=false) : hit.testBit i=true := by
  have b := congrArg (fun s:ℕ => s.testBit i) h
  simp [Nat.testBit_or,ok,Nat.testBit_two_pow_sub_one,low] at b
  exact b

end Green51ExtensionBits
#print axioms Green51ExtensionBits.exhaustive
#print axioms Green51ExtensionBits.run_sound
