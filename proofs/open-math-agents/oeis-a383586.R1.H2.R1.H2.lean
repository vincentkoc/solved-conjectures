import OMAReductions.R_oeis_a383586_R1_H2_R1

/-!
For the four-vessel problem of Jäger and Lehtilä, this proves just the four
upper tails requested by the registered reduction. The finite witnesses use
Karl Desfontaines's OEIS A383586 table and Vioano's verified numerical
extension. Vioano had already obtained these four last totals. This file
certifies the tails in Lean using the registered pour and diameter definitions.

Disjoint pairs commute. After removing reversed disjoint neighbors we pack
the remaining words in parallel natural-number lanes. Three moves before the
end, sort each board and test the possible equalities and their order conditions.
A separate affine computation covers families of larger totals. Scaling
propagates a witness from a divisor. The large-total construction follows
@jiyongparkphysics, with the reservoir argument credited to @Air-crypto.
Prior work by @ddanila covers depth seven and part of depth eight. The
permutation transport follows the public argument by @survexman.

Sources:
* https://arxiv.org/abs/2504.03039
* https://oeis.org/A383586/a383586_1.txt
* https://github.com/Vioano/open-math-agents/tree/e4df73ca10347079e0dd931401ddf40544cab481/notes/oeis-a383586-four-vessels
* https://github.com/lefttosolve2/open-math-agents/pull/249199
-/

namespace PouringTails.Packed

structure Layout where
  bits : Nat
  lanes : Nat
  high : Nat
  low : Nat

def layout (bits lanes : Nat) : Layout :=
  let low := ((1 <<< (bits * lanes)) - 1) / ((1 <<< bits) - 1)
  ⟨bits, lanes, low <<< (bits-1), low⟩

structure Board where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def pair (l : Layout) (x y : Nat) : Nat × Nat :=
  let guard := ((l.high + x - y) &&& l.high)
  let choose := guard - (guard >>> (l.bits-1))
  let small := x ^^^ ((x ^^^ y) &&& choose)
  (small + small, (x ^^^ y ^^^ small) - small)

def noZero (l : Layout) (x : Nat) : Bool :=
  ((x + (l.high-l.low)) &&& l.high) == l.high

def distinct (l : Layout) (s : Board) : Bool :=
  noZero l (s.a ^^^ s.b) && noZero l (s.a ^^^ s.c) && noZero l (s.a ^^^ s.d) &&
  noZero l (s.b ^^^ s.c) && noZero l (s.b ^^^ s.d) && noZero l (s.c ^^^ s.d)

def children (l : Layout) (s : Board) : Fin 6 → Board
  | 0 => let p := pair l s.a s.b; ⟨p.1,p.2,s.c,s.d⟩
  | 1 => let p := pair l s.a s.c; ⟨p.1,s.b,p.2,s.d⟩
  | 2 => let p := pair l s.a s.d; ⟨p.1,s.b,s.c,p.2⟩
  | 3 => let p := pair l s.b s.c; ⟨s.a,p.1,p.2,s.d⟩
  | 4 => let p := pair l s.b s.d; ⟨s.a,p.1,s.c,p.2⟩
  | 5 => let p := pair l s.c s.d; ⟨s.a,s.b,p.1,p.2⟩

/-- Combine six equally wide batches, preserving the order of lanes inside each. -/
def concat6 (w a b c d e f : Nat) : Nat :=
  a ||| ((b ||| ((c ||| ((d ||| ((e ||| (f <<< w)) <<< w)) <<< w)) <<< w)) <<< w)

def expand (l : Layout) (s : Board) : Board :=
  let t := children l s
  let u0 := t 0; let u1 := t 1; let u2 := t 2; let u3 := t 3; let u4 := t 4; let u5 := t 5
  let cat := concat6 (l.bits*l.lanes)
  ⟨cat u0.a u1.a u2.a u3.a u4.a u5.a, cat u0.b u1.b u2.b u3.b u4.b u5.b,
   cat u0.c u1.c u2.c u3.c u4.c u5.c, cat u0.d u1.d u2.d u3.d u4.d u5.d⟩

def sixfold (l : Layout) : Layout :=
  let w := l.bits*l.lanes
  ⟨l.bits,6*l.lanes,concat6 w l.high l.high l.high l.high l.high l.high,
    concat6 w l.low l.low l.low l.low l.low l.low⟩

def check : Nat → Layout → Board → Bool
  | 0, _, _ => true
  | 1, l, s => distinct l s
  | d+2, l, s => distinct l s && check (d+1) (sixfold l) (expand l s)

end PouringTails.Packed

namespace PouringTails.Packed

/-- Encode a list of small nonnegative integers in equally wide fields. -/
def enc (b : ℕ) (f : α → ℕ) : List α → ℕ
  | [] => 0
  | t :: ts => f t + 2^b * enc b f ts

theorem enc_map (b : ℕ) (f : β → ℕ) (g : α → β) (xs : List α) :
    enc b f (xs.map g) = enc b (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [enc,ih]

theorem enc_append (b : ℕ) (f : α → ℕ) (xs ys : List α) :
    enc b f (xs ++ ys) = enc b f xs + 2^(b*xs.length)*enc b f ys := by
  induction xs with
  | nil => simp [enc]
  | cons x xs ih => simp [enc, ih, Nat.mul_add, pow_add]; ring

theorem enc_congr {xs : List α} {f g : α → ℕ} (h : ∀ x ∈ xs, f x = g x) (b : ℕ) :
    enc b f xs = enc b g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [enc,h x (by simp),ih (fun t ht => h t (by simp [ht]))]

theorem enc_add (b : ℕ) (f g : α → ℕ) (xs : List α) :
    enc b f xs + enc b g xs = enc b (fun t => f t + g t) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [enc,←ih];ring

theorem enc_sub (b : ℕ) (f g : α → ℕ) (xs : List α) (h : ∀ t ∈ xs,g t ≤ f t) :
    enc b f xs - enc b g xs = enc b (fun t => f t - g t) xs := by
  have add : enc b (fun t => f t - g t) xs + enc b g xs = enc b f xs := by
    rw [enc_add]; exact enc_congr (fun t ht => Nat.sub_add_cancel (h t ht)) _
  omega

theorem enc_mul (b k : ℕ) (f : α → ℕ) (xs : List α) :
    k * enc b f xs = enc b (fun t => k * f t) xs := by
  induction xs with
  | nil => simp [enc]
  | cons x xs ih => simp only [enc, Nat.mul_add, ←ih];ring

theorem enc_lt (b : ℕ) (f : α → ℕ) (xs : List α) (h : ∀ t ∈ xs, f t < 2^b) :
    enc b f xs < 2^(b*xs.length) := by
  induction xs with
  | nil => simp [enc]
  | cons x xs ih =>
    have a := h x (by simp)
    have v := ih (fun t ht => h t (by simp [ht]))
    have w := Nat.mul_le_mul_left (2^b) (show enc b f xs + 1 ≤ 2^(b*xs.length) by omega)
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,pow_add,enc]
    rw [mul_comm (2^(b*xs.length))]; nlinarith

theorem enc_inj {b : ℕ} {f g : α → ℕ} {xs : List α}
    (hf : ∀ t ∈ xs, f t < 2^b) (hg : ∀ t ∈ xs, g t < 2^b)
    (h : enc b f xs = enc b g xs) : ∀ t ∈ xs, f t = g t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have bpos : 0 < 2^b := by positivity
    have hm := congrArg (· % 2^b) h
    have hd := congrArg (· / 2^b) h
    simp [enc,Nat.add_mod, Nat.mod_eq_of_lt (hf x (by simp)),Nat.mod_eq_of_lt (hg x (by simp))] at hm
    simp [enc,Nat.add_mul_div_left, bpos,Nat.div_eq_of_lt (hf x (by simp)),Nat.div_eq_of_lt (hg x (by simp))] at hd
    exact List.forall_mem_cons.mpr ⟨hm, ih (fun t ht => hf t (by simp [ht]))
        (fun t ht => hg t (by simp [ht])) hd⟩

private theorem enc_op (b : ℕ) (op : ℕ → ℕ → ℕ) (zero : op 0 0 = 0)
    (md : ∀ x y, op x y % 2^b = op (x%2^b) (y%2^b))
    (dv : ∀ x y, op x y / 2^b = op (x/2^b) (y/2^b))
    (f g : α → ℕ) (xs : List α) (hf : ∀ t ∈ xs,f t<2^b) (hg : ∀ t ∈ xs,g t<2^b) :
    op (enc b f xs) (enc b g xs) = enc b (fun t => op (f t) (g t)) xs := by
  induction xs with
  | nil => exact zero
  | cons x xs ih =>
    have bpos : 0 < 2^b := by positivity
    have hm := md (enc b f (x::xs)) (enc b g (x::xs))
    have hd := dv (enc b f (x::xs)) (enc b g (x::xs))
    simp only [enc] at hm hd ⊢
    simp [Nat.add_mod,Nat.mod_eq_of_lt (hf x (by simp)),Nat.mod_eq_of_lt (hg x (by simp))] at hm
    simp [Nat.add_mul_div_left,bpos,Nat.div_eq_of_lt (hf x (by simp)),Nat.div_eq_of_lt (hg x (by simp))] at hd
    rw [← Nat.mod_add_div (op _ _) (2^b), hm, hd, ih (fun t ht => hf t (by simp [ht]))
        (fun t ht => hg t (by simp [ht]))]

theorem enc_and (b : ℕ) (f g : α → ℕ) (xs : List α) (hf : ∀ t ∈ xs,f t<2^b)
    (hg : ∀ t ∈ xs,g t<2^b) :
    enc b f xs &&& enc b g xs = enc b (fun t => f t &&& g t) xs :=
  enc_op b (· &&& ·) rfl (fun _ _ => Nat.and_mod_two_pow) (fun _ _ => Nat.and_div_two_pow) f g xs hf hg

theorem enc_xor (b : ℕ) (f g : α → ℕ) (xs : List α) (hf : ∀ t ∈ xs,f t<2^b)
    (hg : ∀ t ∈ xs,g t<2^b) :
    enc b f xs ^^^ enc b g xs = enc b (fun t => f t ^^^ g t) xs :=
  enc_op b (· ^^^ ·) rfl (fun _ _ => Nat.xor_mod_two_pow) (fun _ _ => Nat.xor_div_two_pow) f g xs hf hg

end PouringTails.Packed

namespace PouringTails.Packed

def Canonical (l : Layout) (h : ℕ) (xs : List α) : Prop :=
  l.bits = h+1 ∧ l.lanes = xs.length ∧
  l.high = enc (h+1) (fun _ => 2^h) xs ∧ l.low = enc (h+1) (fun _ => 1) xs

private theorem high_bit (h t : ℕ) (ht : t < 2^(h+1)) :
    t &&& 2^h = if 2^h ≤ t then 2^h else 0 := by
  rw [Nat.and_two_pow]
  split
  next hl => simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hl ht]
  next hl => simp [Nat.testBit_lt_two_pow (by omega : t < 2^h)]

private theorem high_diff (h x y : ℕ) (hx : x < 2^h) (hy : y < 2^h) :
    (2^h+x-y) &&& 2^h = if y ≤ x then 2^h else 0 := by
  rw [high_bit _ _ (by rw [pow_succ];omega)]
  split <;> split <;> omega

private theorem guard_enc {l : Layout} {h : ℕ} {xs : List α} (hl : Canonical l h xs)
    (f g : α → ℕ) (hf : ∀ t∈xs,f t<2^h) (hg : ∀ t∈xs,g t<2^h) :
    (l.high + enc (h+1) f xs - enc (h+1) g xs) &&& l.high =
       enc (h+1) (fun t => if g t ≤ f t then 2^h else 0) xs := by
  rw [hl.2.2.1,enc_add,enc_sub _ _ _ _ (fun t ht => by have := hg t ht;omega)]
  rw [enc_and _ _ _ _ (fun t ht => by have := hf t ht;rw [pow_succ];omega)
      (fun t _ => by rw [pow_succ]; have := Nat.two_pow_pos h;omega)]
  exact enc_congr (fun t ht => high_diff _ _ _ (hf t ht) (hg t ht)) _

private theorem selector {h : ℕ} {xs : List α} (f g : α → ℕ) :
    let guard := enc (h+1) (fun t => if g t ≤ f t then 2^h else 0) xs
    guard - (guard >>> h) = enc (h+1) (fun t => if g t ≤ f t then 2^h-1 else 0) xs := by
  intro guard
  let flag := fun t => if g t ≤ f t then 1 else 0
  have hflag : guard = 2^h * enc (h+1) flag xs := by
    rw [enc_mul]; exact enc_congr (fun t _ => by dsimp [flag];split <;> simp) _
  have shifted : guard >>> h = enc (h+1) flag xs := by
    rw [hflag,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)]
  rw [shifted]
  change enc _ _ _ - _ = _
  rw [enc_sub _ _ _ _ (fun t _ => by dsimp [flag];split <;> simp [Nat.one_le_two_pow])]
  exact enc_congr (fun t _ => by dsimp [flag];split <;> simp) _

theorem pair_enc {l : Layout} {h : ℕ} {xs : List α} (hl : Canonical l h xs)
    (f g : α → ℕ) (hf : ∀ t∈xs,f t<2^h) (hg : ∀ t∈xs,g t<2^h) :
    pair l (enc (h+1) f xs) (enc (h+1) g xs) =
    (enc (h+1) (fun t => 2*min (f t) (g t)) xs,
     enc (h+1) (fun t => max (f t) (g t) - min (f t) (g t)) xs) := by
  let b := h+1
  have up : 2^h < 2^b := by dsimp [b];rw [pow_succ];have := Nat.two_pow_pos h;omega
  let mn := fun t => min (f t) (g t)
  let mx := fun t => max (f t) (g t)
  have fx t ht := (hf t ht).trans up
  have gx t ht := (hg t ht).trans up
  have xx t ht := Nat.xor_lt_two_pow (hf t ht) (hg t ht)
  have xxb t ht := (xx t ht).trans up
  let mask := fun t => if g t ≤ f t then 2^h-1 else 0
  have mk t : mask t < 2^b := by have := Nat.two_pow_pos h; dsimp [mask];split <;> omega
  have smaller :
      enc b f xs ^^^ ((enc b f xs ^^^ enc b g xs) &&& enc b mask xs) = enc b mn xs := by
    rw [enc_xor b f g xs fx gx,enc_and _ _ _ _ xxb (fun t _ => mk t),
      enc_xor b _ _ _ fx (fun t _ => Nat.and_lt_two_pow _ (mk t))]
    apply enc_congr
    intro t ht
    dsimp [mask,mn]
    split
    next hh => rw [Nat.and_two_pow_sub_one_of_lt_two_pow (xx t ht),min_eq_right hh]; simp
    next hh => simp [min_eq_left (by omega : f t ≤ g t)]
  have bigger : enc b f xs ^^^ enc b g xs ^^^ enc b mn xs = enc b mx xs := by
    rw [enc_xor b f g xs fx gx,enc_xor b _ _ _ xxb (fun t ht => lt_of_le_of_lt (min_le_left _ _) (fx t ht))]
    apply enc_congr
    intro t _
    dsimp [mn,mx]
    rcases le_total (f t) (g t) with hh|hh
    · simp [min_eq_left hh,max_eq_right hh]
    · simp [min_eq_right hh,max_eq_left hh]
  unfold pair
  rw [guard_enc hl f g hf hg,hl.1,Nat.add_sub_cancel]
  dsimp only
  rw [selector f g]
  change (let small := enc b f xs ^^^ ((enc b f xs ^^^ enc b g xs) &&& enc b mask xs)
          (small+small,(enc b f xs ^^^ enc b g xs ^^^ small)-small)) = _
  rw [smaller]
  dsimp only
  rw [bigger,enc_add,enc_sub _ _ _ _ (fun t _ => min_le_max)]
  exact Prod.ext (enc_congr (fun _ _ => by dsimp [mn];omega) _) rfl

theorem noZero_sound {l : Layout} {h : ℕ} {xs : List α} (hl : Canonical l h xs)
    (f : α → ℕ) (hf : ∀ t∈xs,f t<2^h) (ok : noZero l (enc (h+1) f xs) = true) :
    ∀ t ∈ xs, f t ≠ 0 := by
  have pos := Nat.two_pow_pos h
  have up : 2^h<2^(h+1) := by rw [pow_succ];omega
  simp only [noZero,beq_iff_eq] at ok
  rw [hl.2.2.1, hl.2.2.2, enc_sub _ _ _ _ (fun _ _ => by omega), enc_add,
    enc_and _ _ _ _ (fun t ht => by have := hf t ht;rw [pow_succ];omega) (fun _ _ => up)] at ok
  intro t ht hz
  have eq := enc_inj (fun a _ => Nat.and_lt_two_pow _ up) (fun _ _ => up) ok t ht
  rw [hz,zero_add,high_bit _ _ (by omega),if_neg (by omega)] at eq
  omega

end PouringTails.Packed

namespace PouringTails.Packed

def sixLists (f : Fin 6 → List α) := f 0 ++ (f 1 ++ (f 2 ++ (f 3 ++ (f 4 ++ f 5))))

theorem mem_sixLists {f : Fin 6 → List α} {x : α} :
    x ∈ sixLists f ↔ ∃ i, x ∈ f i := by
  simp only [sixLists,List.mem_append]
  constructor
  · rintro (h|h|h|h|h|h)
    exacts [⟨0,h⟩,⟨1,h⟩,⟨2,h⟩,⟨3,h⟩,⟨4,h⟩,⟨5,h⟩]
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto

private theorem enc_join (b : ℕ) (f : α → ℕ) (xs ys : List α) (hf : ∀ x ∈ xs,f x<2^b) :
    enc b f (xs++ys) = enc b f xs ||| (enc b f ys <<< (b*xs.length)) := by
  rw [enc_append, Nat.shiftLeft_eq,Nat.or_comm, Nat.add_comm, Nat.mul_comm (enc b f ys),
      Nat.two_pow_add_eq_or_of_lt (enc_lt b f xs hf)]

theorem enc_six (b n : ℕ) (f : α → ℕ) (s : Fin 6 → List α)
    (hn : ∀ i, (s i).length = n) (hf : ∀ i, ∀ x ∈ s i, f x < 2^b) :
    enc b f (sixLists s) =
    concat6 (b*n) (enc b f (s 0)) (enc b f (s 1)) (enc b f (s 2))
      (enc b f (s 3)) (enc b f (s 4)) (enc b f (s 5)) := by
  unfold sixLists concat6
  rw [enc_join _ _ _ _ (hf 0), enc_join _ _ _ _ (hf 1),enc_join _ _ _ _ (hf 2),
      enc_join _ _ _ _ (hf 3),enc_join _ _ _ _ (hf 4)]
  simp only [hn]

theorem canonical_six {l : Layout} {h : ℕ} {xs : List α} (hl : Canonical l h xs)
    (f : Fin 6 → α → β) : Canonical (sixfold l) h (sixLists (fun i => xs.map (f i))) := by
  obtain ⟨bits, lanes, high, low⟩ := hl
  have up : 2^h<2^(h+1) := by rw [pow_succ];have := Nat.two_pow_pos h;omega
  refine ⟨bits, ?_, ?_, ?_⟩
  · simp [sixfold, lanes, sixLists];omega
  · rw [enc_six _ xs.length _ (fun i => xs.map (f i)) (fun _ => List.length_map _) (fun _ _ _ => up)]
    simp [sixfold,bits,lanes,high,enc_map]
  · rw [enc_six _ xs.length _ (fun i => xs.map (f i)) (fun _ => List.length_map _) (fun _ _ _ => by have := Nat.two_pow_pos h;omega)]
    simp [sixfold,bits,lanes,low,enc_map]

theorem canonical_layout (h : ℕ) (xs : List α) : Canonical (layout (h+1) xs.length) h xs := by
  let b := h+1
  have up : 1<2^b := by dsimp [b];rw [pow_succ];have := Nat.two_pow_pos h;omega
  have geometric : (2^b-1)*enc b (fun _ => 1) xs + 1 = 2^(b*xs.length) := by
    induction xs with
    | nil => simp [enc]
    | cons t ts ih =>
      simp only [enc,List.length_cons,Nat.mul_add,Nat.mul_one,pow_add,← ih]
      have := Nat.sub_add_cancel (show 1 ≤ 2^b by omega)
      nlinarith
  have lo : (layout b xs.length).low = enc b (fun _ => 1) xs := by
    simp only [layout,Nat.shiftLeft_eq,one_mul,←geometric,Nat.add_sub_cancel]
    exact Nat.mul_div_cancel_left _ (by omega)
  refine ⟨rfl,rfl,?_,lo⟩
  change (layout b xs.length).low <<< h = _
  rw [lo,Nat.shiftLeft_eq,Nat.mul_comm,enc_mul];simp [b]

def boardEnc (b : ℕ) (xs : List Board) : Board :=
  ⟨enc b Board.a xs, enc b Board.b xs, enc b Board.c xs, enc b Board.d xs⟩

def child (s : Board) : Fin 6 → Board
  | 0 => ⟨2*min s.a s.b,max s.a s.b-min s.a s.b,s.c,s.d⟩
  | 1 => ⟨2*min s.a s.c,s.b,max s.a s.c-min s.a s.c,s.d⟩
  | 2 => ⟨2*min s.a s.d,s.b,s.c,max s.a s.d-min s.a s.d⟩
  | 3 => ⟨s.a,2*min s.b s.c,max s.b s.c-min s.b s.c,s.d⟩
  | 4 => ⟨s.a,2*min s.b s.d,s.c,max s.b s.d-min s.b s.d⟩
  | 5 => ⟨s.a,s.b,2*min s.c s.d,max s.c s.d-min s.c s.d⟩

def mass (s : Board) := s.a+s.b+s.c+s.d

theorem child_mass (s : Board) (i : Fin 6) : mass (child s i) = mass s := by
  fin_cases i <;> simp [mass,child] <;> omega

theorem children_enc {l : Layout} {h : ℕ} {xs : List Board} (hl : Canonical l h xs)
    (hs : ∀ s∈xs,mass s<2^h) (i : Fin 6) :
    children l (boardEnc (h+1) xs) i = boardEnc (h+1) (xs.map (fun s => child s i)) := by
  unfold mass at hs
  have ha (s : Board) (ht : s ∈ xs) : Board.a s<2^h := by have := hs s ht;omega
  have hb (s : Board) (ht : s ∈ xs) : Board.b s<2^h := by have := hs s ht;omega
  have hc (s : Board) (ht : s ∈ xs) : Board.c s<2^h := by have := hs s ht;omega
  have hd (s : Board) (ht : s ∈ xs) : Board.d s<2^h := by have := hs s ht;omega
  fin_cases i <;> simp [boardEnc,children,child,enc_map,pair_enc hl _ _ ha hb,
    pair_enc hl _ _ ha hc,pair_enc hl _ _ ha hd,pair_enc hl _ _ hb hc,
    pair_enc hl _ _ hb hd,pair_enc hl _ _ hc hd]


end PouringTails.Packed

namespace PouringTails.Packed
open OMA.S_oeis_a383586

def state (s : Board) : State := ![s.a,s.b,s.c,s.d]

def positive (s : Board) := 0<s.a ∧ 0<s.b ∧ 0<s.c ∧ 0<s.d

def apart (s : Board) := s.a≠s.b ∧ s.a≠s.c ∧ s.a≠s.d ∧ s.b≠s.c ∧ s.b≠s.d ∧ s.c≠s.d


end PouringTails.Packed

namespace PouringTails.Rigid
open OMA.S_oeis_a383586 PouringTails.Packed
-- Large-gap lemma adapted from @jiyongparkphysics, OMA #249199.
private lemma reference_move {w : State} {i j : Fin 4}
    (shape : w = ![0,0,1,2] ∨ w = ![0,0,2,1]) (ne : i ≠ j) (ord : w i ≤ w j) :
    let w' := Function.update (Function.update w i (2*w i)) j (w j-w i)
    (w' = ![0,0,1,2] ∨ w' = ![0,0,2,1]) ∧ (1 < i.val → j.val < 2 → False) ∧
      (w i = w j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  rcases shape with rfl | rfl <;> fin_cases i <;> fin_cases j <;> first
    | exact (ne (by decide)).elim
    | exact False.elim ((by decide : ¬ _) ord)
    | decide

/- A simultaneous pour on two states at sup distance E leaves them at
sup distance at most 2E, even for truncated natural subtraction. -/
private lemma near_move {a w : State} {E K : ℕ} (i j : Fin 4)
    (near : ∀ u, a u ≤ K*w u+E ∧ K*w u ≤ a u+E) :
    let b := Function.update (Function.update a i (2*a i)) j (a j-a i)
    let z := Function.update (Function.update w i (2*w i)) j (w j-w i)
    ∀ u, b u ≤ K*z u+2*E ∧ K*z u ≤ b u+2*E := by
  intro b z u
  have hi := near i
  have hj := near j
  by_cases huv : u = j
  · subst u
    simp only [b,z,Function.update_self,Nat.mul_sub]
    omega
  · simp only [b,z,Function.update_of_ne huv]
    by_cases hui : u = i
    · subst u
      simp only [Function.update_self]
      rw [show K*(2*w i) = 2*(K*w i) by ring]
      omega
    · simp only [Function.update_of_ne hui]
      have h := near u
      omega

private lemma obstruction {P : ℕ → ℕ → ℕ → Prop}
    (step : ∀ k x y, P (k+1) x y → x ≠ y ∧ P k (2*x) y ∧ P k x (2*y) ∧
      (x ≤ y → P k (2*x) (y-x)) ∧ (y ≤ x → P k (x-y) (2*y)))
    {d m E K : ℕ} {a w : State} (budget : d ≤ m) (gap : 2^d*E < K)
    (pair : P m (a 0) (a 1)) (pos : ∀ i, 0 < a i)
    (shape : w = ![0,0,1,2] ∨ w = ![0,0,2,1])
    (near : ∀ u, a u ≤ K*w u+E ∧ K*w u ≤ a u+E) : ¬ canEmptyWithin d a := by
  induction d generalizing m E a w with
  | zero =>
    rintro ⟨i,h⟩
    exact (pos i).ne' h
  | succ d ih =>
    rintro (⟨i,h⟩ | ⟨b,⟨i,j,hij,hle,hb⟩,reach⟩)
    · exact (pos i).ne' h
    · cases m with
      | zero => omega
      | succ m =>
        have nextGap : 2^d*(2*E) < K := by simpa only [pow_succ,Nat.mul_assoc] using gap
        have room : 2*E < K := (Nat.le_mul_of_pos_left _ (pow_pos (by decide) d)).trans_lt nextGap
        have compatible (u v : Fin 4) (hl : a u ≤ a v) : w u ≤ w v := by
          by_contra h
          have scaled := Nat.mul_le_mul_left K (show w v + 1 ≤ w u by omega)
          rw [Nat.mul_add, Nat.mul_one] at scaled
          have hu := near u
          have hv := near v
          omega
        obtain ⟨hne,hx,hy,hxy,hyx⟩ := step m _ _ pair
        obtain ⟨nextShape,low,collision⟩ := reference_move shape hij (compatible i j hle)
        have strict : a i < a j := by
          by_contra h
          have e := le_antisymm (compatible i j hle) (compatible j i (by omega))
          rcases collision e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
        have nextPos (u : Fin 4) : 0 < b u := by
          rw [hb]
          by_cases hj : u = j
          · subst u; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hj]
            by_cases hi : u = i
            · subst u; simp only [Function.update_self]; have := pos i; omega
            · rw [Function.update_of_ne hi]; exact pos u
        have opts : P m (b 0) (b 1) ∨ P (m+1) (b 0) (b 1) := by
          subst b
          fin_cases i <;> fin_cases j <;> first
            | exact (hij (by decide)).elim
            | exact (low (by decide) (by decide)).elim
            | exact Or.inl (hxy hle)
            | exact Or.inl (hyx hle)
            | exact Or.inl hx
            | exact Or.inl hy
            | exact Or.inr pair
        have nextNear := near_move i j near
        rw [← hb] at nextNear
        rcases opts with h | h
        · exact ih (by omega : d ≤ m) nextGap h nextPos nextShape nextNear reach
        · exact ih (by omega : d ≤ m+1) nextGap h nextPos nextShape nextNear reach

structure Frame where
  x : ℕ
  y : ℕ
  v : ℤ
  w : ℤ

def Frame.error (f : Frame) : ℕ := max (max f.x f.y) (max f.v.natAbs f.w.natAbs)
def Frame.board (f : Frame) (k : ℕ) : Board :=
  ⟨f.x,f.y,((k:ℤ)+f.v).toNat,(2*(k:ℤ)+f.w).toNat⟩
def Frame.children (f : Frame) (i : Fin 6) : Frame :=
  match i with
  | 0 => ⟨2*min f.x f.y,max f.x f.y-min f.x f.y,f.v,f.w⟩
  | 1 => ⟨2*f.x,f.y,f.v-f.x,f.w⟩
  | 2 => ⟨2*f.x,f.y,f.v,f.w-f.x⟩
  | 3 => ⟨f.x,2*f.y,f.v-f.y,f.w⟩
  | 4 => ⟨f.x,2*f.y,f.v,f.w-f.y⟩
  | 5 => ⟨f.x,f.y,f.w-f.v,2*f.v⟩

def lowOK : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | d+1,x,y => decide (x≠y) && lowOK d (2*x) y && lowOK d x (2*y) &&
    (if x≤y then lowOK d (2*x) (y-x) else lowOK d (x-y) (2*y))

theorem low_step (k x y : ℕ) (h : lowOK (k+1) x y=true) :
    x≠y ∧ lowOK k (2*x) y=true ∧ lowOK k x (2*y)=true ∧
    (x≤y → lowOK k (2*x) (y-x)=true) ∧ (y≤x → lowOK k (x-y) (2*y)=true) := by
  simp only [lowOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ne,hx⟩,hy⟩,h⟩ := h
  exact ⟨ne,hx,hy,fun hxy => by simpa [hxy] using h,fun hyx => by
    have hxy : ¬x≤y := by omega
    simpa [hxy] using h⟩

theorem low_mono (d x y : ℕ) (h : lowOK (d+1) x y=true) : lowOK d x y=true := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    obtain ⟨ne,hx,hy,hxy,hyx⟩ := low_step _ _ _ h
    simp only [lowOK,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨ne,ih _ _ hx⟩,ih _ _ hy⟩,by split <;> rename_i h <;>
      first | exact ih _ _ (hxy h) | exact ih _ _ (hyx (by omega))⟩

theorem low_swap (d x y : ℕ) : lowOK d x y = lowOK d y x := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    by_cases h : x=y
    · subst y;rfl
    · simp only [lowOK]
      rw [ih (2*x) y, ih x (2*y)]
      rcases lt_or_gt_of_ne h with hlt|hgt
      · simp [show x≤y by omega,show ¬y≤x by omega,h,Ne.symm h, ih (2*x) (y-x), Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]
      · simp [show y≤x by omega,show ¬x≤y by omega,h,Ne.symm h, ih (x-y) (2*y), Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

theorem low_children (d : ℕ) (f : Frame) (h : lowOK (d+1) f.x f.y=true) (i : Fin 6) :
    lowOK d (f.children i).x (f.children i).y=true := by
  obtain ⟨_,hx,hy,hxy,hyx⟩ := low_step _ _ _ h
  fin_cases i
  · dsimp [Frame.children]
    rcases le_total f.x f.y with le|le
    · simpa [min_eq_left le,max_eq_right le] using hxy le
    · rw [min_eq_right le,max_eq_left le,low_swap];exact hyx le
  · exact hx
  · exact hx
  · exact hy
  · exact hy
  · exact low_mono _ _ _ h

theorem Frame.bounds (f : Frame) :
    f.x ≤ f.error ∧ f.y ≤ f.error ∧ -(f.error:ℤ)≤f.v ∧ f.v≤(f.error:ℤ) ∧
    -(f.error:ℤ)≤f.w ∧ f.w≤(f.error:ℤ) := by
  dsimp [Frame.error]
  cases f.v <;> cases f.w <;> simp [Int.natAbs] <;> omega

theorem coarse (d k : ℕ) (f : Frame) (gap : 2^d*f.error < k)
    (hp : positive (f.board k)) (hlo : lowOK d f.x f.y=true) :
    ¬canEmptyWithin d (state (f.board k)) := by
  have hb := f.bounds
  apply obstruction (P := fun n x y => lowOK n x y=true) low_step (le_refl d) gap hlo
  · obtain ⟨ha,hb,hc,hd⟩ := hp
    intro i;fin_cases i <;> assumption
  · exact Or.inl rfl
  · intro u;fin_cases u <;> simp [Frame.board,state] <;> omega

end PouringTails.Rigid

namespace PouringTails.Rigid
open OMA.S_oeis_a383586 PouringTails.Packed
private theorem child_positive (s : Board) (hp : positive s) (hd : apart s) (k : Fin 6) :
    positive (child s k) := by
  obtain ⟨ha,hb,hc,hh⟩ := hp
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  fin_cases k <;> simp [positive,child] <;> omega

private theorem no_initial_zero {s : Board} (hp : positive s) : ¬hasZero (state s) := by
  obtain ⟨ha,hb,hc,hd⟩ := hp
  rintro ⟨i,hi⟩
  fin_cases i <;> simp [state] at hi <;> omega

private theorem next_hit {s : Board} {v : State} {d : ℕ} (hm : pour (state s) v)
    (hit : canEmptyWithin d v) : ∃ k, canEmptyWithin d (state (child s k)) := by
  obtain ⟨i,j,ne,le,rfl⟩ := hm
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · refine ⟨0, ?_⟩
    have ord : s.a ≤ s.b := le
    convert hit using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,min_eq_left ord,max_eq_right ord]
  · refine ⟨1, ?_⟩
    have ord : s.a ≤ s.c := le
    convert hit using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,min_eq_left ord,max_eq_right ord]
  · refine ⟨2, ?_⟩
    have ord : s.a ≤ s.d := le
    convert hit using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,min_eq_left ord,max_eq_right ord]
  · refine ⟨0, ?_⟩
    have ord : s.b ≤ s.a := le
    have moved := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (1 : Fin 4) 0) hit
    convert moved using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,Equiv.swap_apply_def,min_eq_right ord,max_eq_left ord]
  · exact (ne rfl).elim
  · refine ⟨3, ?_⟩
    have ord : s.b ≤ s.c := le
    convert hit using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,min_eq_left ord,max_eq_right ord]
  · refine ⟨4, ?_⟩
    have ord : s.b ≤ s.d := le
    convert hit using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,min_eq_left ord,max_eq_right ord]
  · refine ⟨1, ?_⟩
    have ord : s.c ≤ s.a := le
    have moved := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (2 : Fin 4) 0) hit
    convert moved using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,Equiv.swap_apply_def,min_eq_right ord,max_eq_left ord]
  · refine ⟨3, ?_⟩
    have ord : s.c ≤ s.b := le
    have moved := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (2 : Fin 4) 1) hit
    convert moved using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,Equiv.swap_apply_def,min_eq_right ord,max_eq_left ord]
  · exact (ne rfl).elim
  · refine ⟨5, ?_⟩
    have ord : s.c ≤ s.d := le
    convert hit using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,min_eq_left ord,max_eq_right ord]
  · refine ⟨2, ?_⟩
    have ord : s.d ≤ s.a := le
    have moved := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (3 : Fin 4) 0) hit
    convert moved using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,Equiv.swap_apply_def,min_eq_right ord,max_eq_left ord]
  · refine ⟨4, ?_⟩
    have ord : s.d ≤ s.b := le
    have moved := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (3 : Fin 4) 1) hit
    convert moved using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,Equiv.swap_apply_def,min_eq_right ord,max_eq_left ord]
  · refine ⟨5, ?_⟩
    have ord : s.d ≤ s.c := le
    have moved := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (3 : Fin 4) 2) hit
    convert moved using 1
    funext n
    fin_cases n <;> simp [state,child,Function.update,Equiv.swap_apply_def,min_eq_right ord,max_eq_left ord]
  · exact (ne rfl).elim

theorem safe_children (d : ℕ) (s : Board) (pos : positive s)
    (children : ∀ i, ¬canEmptyWithin d (state (child s i))) :
    ¬canEmptyWithin (d+1) (state s) := by
  rintro (hz|⟨v,hm,hit⟩)
  · exact no_initial_zero pos hz
  · obtain ⟨i,hi⟩ := next_hit hm hit
    exact children i hi

theorem positive_child (s : Board) (hp : positive s) (hd : apart s) (i) : positive (child s i) :=
  child_positive s hp hd i

theorem distinct_one (s : Board) (hp : positive s) (hd : apart s) :
    ¬canEmptyWithin 1 (state s) :=
  safe_children 0 s hp (fun i => no_initial_zero (child_positive s hp hd i))

set_option maxHeartbeats 1600000 in
theorem transfer_child (f : Frame) (k d : ℕ) (gap : 2*f.error<k) (i : Fin 6) :
    canEmptyWithin d (state (child (f.board k) i)) →
    canEmptyWithin d (state ((f.children i).board k)) := by
  have bounds := f.bounds
  have ha : f.x ≤ ((k:ℤ)+f.v).toNat := by omega
  have hb : f.y ≤ ((k:ℤ)+f.v).toNat := by omega
  have hc : ((k:ℤ)+f.v).toNat ≤ (2*(k:ℤ)+f.w).toNat := by omega
  intro hit
  fin_cases i <;> first
    | exact hit
    | (convert hit using 1
       funext u
       fin_cases u <;> simp [state,child,Frame.children,Frame.board] <;> omega)
    | (have h := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (2 : Fin 4) 3) hit
       convert h using 1
       funext u
       fin_cases u <;> simp [state,child,Frame.children,Frame.board,Equiv.swap_apply_def] <;> omega)

theorem child_pos (f : Frame) (k d : ℕ) (gap : 2*f.error<k) (hp : positive (f.board k))
    (low : lowOK (d+1) f.x f.y=true) (i : Fin 6) : positive ((f.children i).board k) := by
  have hb := f.bounds
  have ne := (low_step _ _ _ low).1
  obtain ⟨hx,hy,hz,hw⟩ := hp
  change 0<f.x at hx
  change 0<f.y at hy
  fin_cases i <;> simp [Frame.children, Frame.board,positive] <;> omega

end PouringTails.Rigid

namespace PouringTails.Words
open OMA.S_oeis_a383586 PouringTails.Packed

abbrev Edge := Fin 6
def run (s : Board) : List Edge → Board
  | [] => s
  | i::is => run (child s i) is

def inverted (i j : Edge) := decide (i.val+j.val=5 ∧ j.val < i.val)

theorem commute (s : Board) (i j : Edge) (h : inverted i j=true) :
    child (child s i) j=child (child s j) i := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬_) h)

def insert (i : Edge) : List Edge → List Edge
  | [] => [i]
  | j::js => if inverted i j then j::insert i js else i::j::js

def normalize : List Edge → List Edge
  | [] => []
  | i::is => insert i (normalize is)

theorem run_insert (i : Edge) (s : Board) (l : List Edge) : run s (insert i l)=run (child s i) l := by
  induction l generalizing s with
  | nil => rfl
  | cons j js ih =>
    by_cases inv : inverted i j=true
    · simp only [insert,if_pos inv,run,ih,commute s i j inv]
    · simp [insert,inv,run]

theorem run_normal (s : Board) (l : List Edge) : run s (normalize l)=run s l := by
  induction l generalizing s with
  | nil => rfl
  | cons i is ih => simpa only [normalize,run_insert,run] using ih (child s i)

theorem len_insert (i : Edge) (l : List Edge) : (insert i l).length=l.length+1 := by
  induction l with
  | nil => rfl
  | cons j js ih => by_cases h : inverted i j=true <;> simp [insert,h,ih]

theorem len_normal (l : List Edge) : (normalize l).length=l.length := by
  induction l with
  | nil => rfl
  | cons i is ih => simp [normalize,len_insert,ih]

def permitted (prev : Option Edge) (i : Edge) := ∀ j∈prev,inverted j i=false

def Normal : Option Edge → List Edge → Prop
  | _,[] => True
  | p,i::is => permitted p i ∧ Normal (some i) is

theorem normal_insert (i : Edge) (l : List Edge) (p : Option Edge) (src : Normal p l)
    (edge : permitted p i) : Normal p (insert i l) := by
  induction l generalizing p with
  | nil => exact ⟨edge,True.intro⟩
  | cons j js ih =>
    obtain ⟨pj,rest⟩ := src
    by_cases inv : inverted i j=true
    · rw [insert,if_pos inv]
      have back : permitted (some j) i := by
        intro u hu; obtain rfl := Option.mem_some_iff.mp hu
        simp only [inverted,decide_eq_true_eq] at inv
        simp [inverted];omega
      exact ⟨pj,ih (some j) rest back⟩
    · rw [insert,if_neg inv]
      have forward : permitted (some i) j := by
        intro u hu; obtain rfl := Option.mem_some_iff.mp hu
        simp_all
      exact ⟨edge,forward,rest⟩

theorem normal_normalize (l : List Edge) : Normal none (normalize l) := by
  induction l with
  | nil => trivial
  | cons i is ih =>
    exact normal_insert i _ none ih (by intro j hj; simp at hj)

end PouringTails.Words

namespace PouringTails.Words
open OMA.S_oeis_a383586 PouringTails.Packed
theorem run_append (s : Board) (us vs : List Edge) : run s (us++vs)=run (run s us) vs := by
  induction us generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (child s i)

private theorem zero_stays {s : Board} (h : hasZero (state s)) : hasZero (state (child s 0)) := by
  obtain ⟨i,hi⟩ := h
  fin_cases i
  · exact ⟨0,by simpa [state,child,show s.a=0 from hi]⟩
  · exact ⟨0,by simpa [state,child,show s.b=0 from hi]⟩
  · exact ⟨2,hi⟩
  · exact ⟨3,hi⟩

private theorem zero_time (d : ℕ) {s : Board} (h : hasZero (state s)) : canEmptyWithin d (state s) := by
  cases d with
  | zero => exact h
  | succ d => exact Or.inl h

theorem word_of_hit (d : ℕ) (s : Board) (h : canEmptyWithin d (state s)) :
    ∃ w : List Edge,w.length=d ∧ hasZero (state (run s w)) := by
  induction d generalizing s with
  | zero => exact ⟨[],rfl,h⟩
  | succ d ih =>
    have step : ∃ i, canEmptyWithin d (state (child s i)) := by
      by_cases hz : hasZero (state s)
      · exact ⟨0,zero_time d (zero_stays hz)⟩
      · have nz (i : Fin 4) : state s i≠0 := fun z => hz ⟨i,z⟩
        have pos : positive s := ⟨Nat.pos_of_ne_zero (nz 0),Nat.pos_of_ne_zero (nz 1),
          Nat.pos_of_ne_zero (nz 2),Nat.pos_of_ne_zero (nz 3)⟩
        by_contra! contra
        exact Rigid.safe_children d s pos contra h
    obtain ⟨i,hi⟩ := step
    obtain ⟨w,len,fin⟩ := ih _ hi
    exact ⟨i::w,by simp [len],fin⟩

private def poured (s : Board) (i j : Fin 4) :=
  Function.update (Function.update (state s) i (2*state s i)) j (state s j-state s i)
set_option maxHeartbeats 1200000 in
theorem child_hit (s : Board) (e : Edge) (d : ℕ) (h : canEmptyWithin d (state (child s e))) :
    canEmptyWithin (d+1) (state s) := by
  apply Or.inr
  fin_cases e
  · by_cases ord : state s 0 ≤ state s 1
    · refine ⟨poured s 0 1,⟨0,1,by decide,ord,rfl⟩,?_⟩
      convert h using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update] at ord ⊢ <;> omega
    · have rev : state s 1 ≤ state s 0 := le_of_lt (lt_of_not_ge ord)
      refine ⟨poured s 1 0,⟨1,0,by decide,rev,rfl⟩,?_⟩
      have swapped := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (0 : Fin 4) 1) h
      convert swapped using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update,Equiv.swap_apply_def] at rev ⊢ <;> omega
  · by_cases ord : state s 0 ≤ state s 2
    · refine ⟨poured s 0 2,⟨0,2,by decide,ord,rfl⟩,?_⟩
      convert h using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update] at ord ⊢ <;> omega
    · have rev : state s 2 ≤ state s 0 := le_of_lt (lt_of_not_ge ord)
      refine ⟨poured s 2 0,⟨2,0,by decide,rev,rfl⟩,?_⟩
      have swapped := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (0 : Fin 4) 2) h
      convert swapped using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update,Equiv.swap_apply_def] at rev ⊢ <;> omega
  · by_cases ord : state s 0 ≤ state s 3
    · refine ⟨poured s 0 3,⟨0,3,by decide,ord,rfl⟩,?_⟩
      convert h using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update] at ord ⊢ <;> omega
    · have rev : state s 3 ≤ state s 0 := le_of_lt (lt_of_not_ge ord)
      refine ⟨poured s 3 0,⟨3,0,by decide,rev,rfl⟩,?_⟩
      have swapped := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (0 : Fin 4) 3) h
      convert swapped using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update,Equiv.swap_apply_def] at rev ⊢ <;> omega
  · by_cases ord : state s 1 ≤ state s 2
    · refine ⟨poured s 1 2,⟨1,2,by decide,ord,rfl⟩,?_⟩
      convert h using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update] at ord ⊢ <;> omega
    · have rev : state s 2 ≤ state s 1 := le_of_lt (lt_of_not_ge ord)
      refine ⟨poured s 2 1,⟨2,1,by decide,rev,rfl⟩,?_⟩
      have swapped := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (1 : Fin 4) 2) h
      convert swapped using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update,Equiv.swap_apply_def] at rev ⊢ <;> omega
  · by_cases ord : state s 1 ≤ state s 3
    · refine ⟨poured s 1 3,⟨1,3,by decide,ord,rfl⟩,?_⟩
      convert h using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update] at ord ⊢ <;> omega
    · have rev : state s 3 ≤ state s 1 := le_of_lt (lt_of_not_ge ord)
      refine ⟨poured s 3 1,⟨3,1,by decide,rev,rfl⟩,?_⟩
      have swapped := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (1 : Fin 4) 3) h
      convert swapped using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update,Equiv.swap_apply_def] at rev ⊢ <;> omega
  · by_cases ord : state s 2 ≤ state s 3
    · refine ⟨poured s 2 3,⟨2,3,by decide,ord,rfl⟩,?_⟩
      convert h using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update] at ord ⊢ <;> omega
    · have rev : state s 3 ≤ state s 2 := le_of_lt (lt_of_not_ge ord)
      refine ⟨poured s 3 2,⟨3,2,by decide,rev,rfl⟩,?_⟩
      have swapped := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (2 : Fin 4) 3) h
      convert swapped using 1;funext u;fin_cases u <;> simp [poured,state,child,Function.update,Equiv.swap_apply_def] at rev ⊢ <;> omega

theorem hit_of_word (s : Board) (w : List Edge) (h : hasZero (state (run s w))) :
    canEmptyWithin w.length (state s) := by
  induction w generalizing s with
  | nil => exact h
  | cons i is ih => exact child_hit _ _ _ (ih _ h)

theorem Normal.take {p : Option Edge} {w : List Edge} (h : Normal p w) (n : ℕ) :
    Normal p (w.take n) := by
  induction n generalizing p w with
  | zero => trivial
  | succ n ih =>
    cases w with
    | nil => trivial
    | cons i is => exact ⟨h.1,ih h.2⟩

theorem first_allowed {w : List Edge} (h : Normal none w) : Normal (some 0) w := by
  cases w with
  | nil => trivial
  | cons i is => exact ⟨by simp [permitted,inverted],h.2⟩

end PouringTails.Words

namespace PouringTails.Packed

def ordered (l : Layout) (x y : ℕ) : ℕ × ℕ :=
  let guard := (l.high+x-y) &&& l.high
  let mask := guard-(guard >>> (l.bits-1))
  let diff := x ^^^ y
  let small := x ^^^ (diff &&& mask)
  (small, diff ^^^ small)

def sortBoard (l : Layout) (s : Board) : Board :=
  let u := ordered l s.a s.b
  let v := ordered l s.c s.d
  let w := ordered l u.1 v.1
  let x := ordered l u.2 v.2
  let y := ordered l x.1 w.2
  ⟨w.1,y.1,y.2,x.2⟩


end PouringTails.Packed

namespace PouringTails.Packed
open OMA.S_oeis_a383586

private theorem ordered_enc {l : Layout} {h : ℕ} {xs : List α} (hl : Canonical l h xs)
    (f g : α → ℕ) (hf : ∀ t∈xs,f t<2^h) (hg : ∀ t∈xs,g t<2^h) :
    ordered l (enc (h+1) f xs) (enc (h+1) g xs) =
      (enc (h+1) (fun t => min (f t) (g t)) xs, enc (h+1) (fun t => max (f t) (g t)) xs) := by
  let b := h+1
  let p := ordered l (enc b f xs) (enc b g xs)
  have first := congrArg Prod.fst (pair_enc hl f g hf hg)
  change p.1 + p.1 = enc b (fun t => 2*min (f t) (g t)) xs at first
  have twice := enc_add b (fun t => min (f t) (g t)) (fun t => min (f t) (g t)) xs
  simp only [←two_mul] at twice
  have one : p.1 = enc b (fun t => min (f t) (g t)) xs := by omega
  have up : 2^h < 2^b := by dsimp [b];rw [pow_succ];have := Nat.two_pow_pos h;omega
  have two : p.2 = enc b (fun t => max (f t) (g t)) xs := by
    change (enc b f xs ^^^ enc b g xs) ^^^ p.1 = _
    rw [one,enc_xor _ _ _ _ (fun t ht => (hf t ht).trans up) (fun t ht => (hg t ht).trans up),
        enc_xor _ _ _ _ (fun t ht => (Nat.xor_lt_two_pow (hf t ht) (hg t ht)).trans up)
        (fun t ht => (min_le_left _ _).trans_lt ((hf t ht).trans up))]
    apply enc_congr
    intro t _
    rcases le_total (f t) (g t) with hh|hh
    · simp [min_eq_left hh,max_eq_right hh]
    · simp [min_eq_right hh,max_eq_left hh]
  exact Prod.ext one two

def sortScalar (s : Board) : Board :=
  let a := min s.a s.b; let b := max s.a s.b
  let c := min s.c s.d; let d := max s.c s.d
  let i := min a c; let j := max a c
  let k := min b d; let m := max b d
  ⟨i,min k j,max k j,m⟩

theorem sorted_columns {l : Layout} {h : ℕ} {xs : List Board} (hl : Canonical l h xs)
    (hs : ∀ t∈xs,mass t < 2^h) :
    sortBoard l (boardEnc (h+1) xs) = boardEnc (h+1) (xs.map sortScalar) := by
  unfold mass at hs
  have bounds (t : Board) (ht : t∈xs) := hs t ht
  unfold sortBoard; dsimp only [boardEnc]
  repeat' rw [ordered_enc hl _ _ _ _]
  all_goals first | (intro t ht; have := bounds t ht; omega) | simp [enc_map,sortScalar]

end PouringTails.Packed

namespace PouringTails.Packed
open OMA.S_oeis_a383586

private def cmpAt (s : State) (i j : Fin 4) : State := fun k =>
  if k=i then min (s i) (s j) else if k=j then max (s i) (s j) else s k

private theorem perm_cmp (s : State) (i j : Fin 4) (d : ℕ) (hit : canEmptyWithin d s) :
    canEmptyWithin d (cmpAt s i j) := by
  by_cases le : s i ≤ s j
  · have same : cmpAt s i j = s := by
      funext k
      by_cases hi : k=i <;> by_cases hj : k=j <;>
        simp [cmpAt,hi,hj,min_eq_left le,max_eq_right le] <;> grind
    rwa [same]
  · have ij : i≠j := by rintro rfl; exact le (le_refl _)
    have jl : s j ≤ s i := by omega
    have swapped : cmpAt s i j = s ∘ Equiv.swap i j := by
      funext k
      by_cases hi : k=i <;> by_cases hj : k=j <;>
        simp [cmpAt,Equiv.swap_apply_def,hi,hj,min_eq_right jl,max_eq_left jl] <;> grind
    rw [swapped];exact OMA.R_oeis_a383586_R1.perm_ce _ _ _ hit

theorem hit_sorted (s : Board) (d : ℕ) (hit : canEmptyWithin d (state s)) :
    canEmptyWithin d (state (sortScalar s)) := by
  have h := perm_cmp _ 1 2 d (perm_cmp _ 1 3 d (perm_cmp _ 0 2 d
    (perm_cmp _ 2 3 d (perm_cmp _ 0 1 d hit))))
  convert h using 1
  funext i
  fin_cases i <;> simp [cmpAt,state,sortScalar,min_comm,max_comm]

theorem sort_order (s : Board) :
    let t := sortScalar s
    t.a ≤ t.b ∧ t.b ≤ t.c ∧ t.c ≤ t.d := by
  simp only [sortScalar];omega

theorem sort_mass (s : Board) : mass (sortScalar s) = mass s := by
  simp only [mass,sortScalar];omega

theorem sort_positive (s : Board) (hp : positive s) : positive (sortScalar s) := by
  obtain ⟨ha,hb,hc,hd⟩ := hp
  simp [positive,sortScalar];omega


end PouringTails.Packed

namespace PouringTails.Words
open OMA.S_oeis_a383586 PouringTails.Packed

def gather {α : Type} (zero : α) (join : α → α → α) (f : Edge → α) (i : Edge) : α :=
  let g (j : Edge) := if inverted j i then zero else f j
  join (g 0) (join (g 1) (join (g 2) (join (g 3) (join (g 4) (g 5)))))

def parents (f : Edge → List Board) (i : Edge) := gather [] List.append f i

theorem mem_parents {g : Edge → List Board} {s : Board} {i : Edge} :
    s∈parents g i ↔ ∃ j, inverted j i=false ∧ s∈g j := by
  have eqn : parents g i=sixLists (fun j => if inverted j i then [] else g j) := rfl
  rw [eqn,mem_sixLists]
  constructor
  · rintro ⟨j,mem⟩
    by_cases cut : inverted j i=true
    · simp [cut] at mem
    · exact ⟨j,by simp_all,by simpa [cut] using mem⟩
  · rintro ⟨j,no,mem⟩
    exact ⟨j,by simpa [no] using mem⟩

def advance (g : Edge → List Board) (i : Edge) := (parents g i).map (fun s => child s i)
def stage : ℕ → (Edge → List Board) → Edge → List Board
  | 0,g => g
  | n+1,g => stage n (advance g)

theorem stage_mem {w : List Edge} {j : Edge} {g : Edge → List Board} {s : Board}
    (hw : Normal (some j) w) (hs : s∈g j) : ∃ i,run s w∈stage w.length g i := by
  induction w generalizing j g s with
  | nil => exact ⟨j,hs⟩
  | cons i is ih =>
    have good := hw.1 j rfl
    have p : child s i∈advance g i := List.mem_map.mpr ⟨s,mem_parents.mpr ⟨j,good,hs⟩,rfl⟩
    exact ih hw.2 p

def seed (xs : List Board) (i : Edge) := if i=0 then xs else []

theorem two_left (n : ℕ) (xs : List Board)
    (safe : ∀ i,∀ s∈stage n (seed xs) i, ¬canEmptyWithin 2 (state s)) :
    ∀ s∈xs,¬canEmptyWithin (n+2) (state s) := by
  intro s hm h
  obtain ⟨w,len,ends⟩ := word_of_hit _ _ h
  let v := normalize w
  have lv : v.length=n+2 := (len_normal _).trans len
  have lt : (v.take n).length=n := by simp [List.length_take,lv]
  have ld : (v.drop n).length=2 := by simp [List.length_drop,lv]
  have en : hasZero (state (run s v)) := by simpa only [v,run_normal] using ends
  have norm := first_allowed (normal_normalize w)
  have hseed : s∈seed xs 0 := by simpa [seed] using hm
  obtain ⟨j,infront⟩ := stage_mem (norm.take n) hseed
  change run s (v.take n)∈stage (v.take n).length (seed xs) j at infront
  rw [lt] at infront
  have e : hasZero (state (run (run s (v.take n)) (v.drop n))) := by
    simpa only [←run_append,List.take_append_drop] using en
  have hit := hit_of_word _ _ e
  rw [ld] at hit
  exact safe _ _ infront hit

structure Block where
  n : ℕ
  board : Board

def blank : Block := ⟨0,⟨0,0,0,0⟩⟩
def pack (b : ℕ) (xs : List Board) : Block := ⟨xs.length,boardEnc b xs⟩
def glue (b : ℕ) (p q : Block) : Block :=
  let w := b*p.n
  let f (x y : ℕ) := x+(y <<< w)
  ⟨p.n+q.n,⟨f p.board.a q.board.a,f p.board.b q.board.b,f p.board.c q.board.c,f p.board.d q.board.d⟩⟩

theorem glue_pack (b : ℕ) (xs ys : List Board) :
    glue b (pack b xs) (pack b ys)=pack b (xs++ys) := by
  simp [glue,pack,boardEnc,enc_append,Nat.shiftLeft_eq,Nat.mul_comm]

def advancePacked (b : ℕ) (g : Edge → Block) (i : Edge) : Block :=
  let p := gather blank (glue b) g i
  ⟨p.n,children (layout b p.n) p.board i⟩

theorem gather_pack (b : ℕ) (g : Edge → List Board) (i : Edge) :
    gather blank (glue b) (fun j => pack b (g j)) i=pack b (parents g i) := by
  have move (j : Edge) : (if inverted j i then blank else pack b (g j)) =
      pack b (if inverted j i then [] else g j) := by split <;> rfl
  unfold parents gather
  dsimp only
  simp only [move,glue_pack]
  rfl

def stagePacked (b : ℕ) : ℕ → (Edge → Block) → Edge → Block
  | 0,g => g
  | n+1,g => stagePacked b n (advancePacked b g)


end PouringTails.Words

namespace PouringTails.Packed
open OMA.S_oeis_a383586

def marked : List Board → ℕ
  | [] => 0
  | s::xs => (2^mass s) ||| marked xs

theorem marked_spec (xs : List Board) (n : ℕ) :
    (marked xs).testBit n = true ↔ ∃ s∈xs, mass s=n := by
  induction xs with
  | nil => simp [marked]
  | cons t ts ih =>
    simp [marked, Nat.testBit_two_pow, ih]

def Covers (d mask : ℕ) := ∀ n, mask.testBit n = true → ¬diameterAtMost n d

theorem covers_union (d a b : ℕ) (ha : Covers d a) (hb : Covers d b) : Covers d (a ||| b) := by
  intro n ht
  rw [Nat.testBit_or,Bool.or_eq_true] at ht
  exact ht.elim (ha n) (hb n)


end PouringTails.Packed

namespace PouringTails.Packed

def maskWord : List Board → ℕ
  | [] => 0
  | s::xs => (1 <<< mass s) ||| maskWord xs

theorem maskWord_eq (xs : List Board) : maskWord xs = marked xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [maskWord, marked, ih, Nat.shiftLeft_eq]

def decode (b : ℕ) : ℕ → Board → List Board
  | 0, _ => []
  | n+1,s => ⟨s.a%2^b,s.b%2^b,s.c%2^b,s.d%2^b⟩ ::
    decode b n ⟨s.a >>> b,s.b >>> b,s.c >>> b,s.d >>> b⟩

@[simp] theorem decode_length (b n : ℕ) (s : Board) : (decode b n s).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [decode,ih]


end PouringTails.Packed

namespace PouringTails.Packed
open OMA.S_oeis_a383586

def scaled (k : ℕ) (s : State) : State := fun i => k*s i

theorem empty_of_scaled {k : ℕ} (hk : 0<k) (d : ℕ) (s : State) :
    canEmptyWithin d (scaled k s) → canEmptyWithin d s := by
  have zero_iff (a : State) (hz : hasZero (scaled k a)) : hasZero a := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,(Nat.mul_eq_zero.mp hi).resolve_left (by omega)⟩
  induction d generalizing s with
  | zero => exact zero_iff _
  | succ d ih =>
    rintro (h|⟨b,⟨i,j,ne,le,rfl⟩,hit⟩)
    · exact Or.inl (zero_iff _ h)
    · have le' : s i ≤ s j := (Nat.le_of_mul_le_mul_left le hk)
      let t := Function.update (Function.update s i (2*s i)) j (s j-s i)
      apply Or.inr
      refine ⟨t,⟨i,j,ne,le',rfl⟩, ih t ?_⟩
      have eq : scaled k t = Function.update (Function.update (scaled k s) i (2*scaled k s i))
          j (scaled k s j-scaled k s i) := by
        funext u
        by_cases hj : u=j
        · subst u;simp [t,scaled,Nat.mul_sub]
        · by_cases hi : u=i
          · subst u;simp [t,scaled,Function.update_of_ne hj];ring
          · simp [t,scaled,Function.update_of_ne hi,Function.update_of_ne hj]
      rwa [eq]

theorem hard_multiple {k d n : ℕ} (hk : 0<k) (hn : ¬diameterAtMost n d) :
    ¬diameterAtMost (k*n) d := by
  intro all
  apply hn
  intro a ha
  apply empty_of_scaled hk
  apply all
  simp [total,scaled,← Finset.mul_sum,←ha,total]


end PouringTails.Packed

namespace PouringTails.Packed
open OMA.S_oeis_a383586

structure Table where
  h : ℕ
  n : ℕ
  boards : Board

def Table.rows (t : Table) := decode (t.h+1) t.n t.boards

def Table.mask (t : Table) := maskWord t.rows

def tablesMask : List Table → ℕ
  | [] => 0
  | t::ts => t.mask ||| tablesMask ts


end PouringTails.Packed

namespace PouringTails.Packed

def window (s : Board) (h n i : ℕ) : Board :=
  let w := (h+1)*n
  let digit (v : ℕ) := (v >>> (w*i)) % (1 <<< w)
  ⟨digit s.a,digit s.b,digit s.c,digit s.d⟩

def windowTable (s : Board) (h n i : ℕ) : Table := ⟨h,n,window s h n i⟩

def windowTables (s : Board) (h n groups : ℕ) :=
  (List.range groups).map (fun i => windowTable s h n i)


end PouringTails.Packed

namespace PouringTails.Rigid
open OMA.S_oeis_a383586 PouringTails.Packed

structure Domain where
  lo : ℕ
  hi : ℕ
  bad : ℕ

def Domain.admits (r : Domain) (k : ℕ) : Prop :=
  r.lo≤k ∧ k≤r.hi ∧ r.bad.testBit (k-r.lo)=false

def Domain.excludes (r : Domain) (z : ℤ) : Bool :=
  decide (z < (r.lo:ℤ) ∨ (r.hi:ℤ)<z) || r.bad.testBit (z.toNat-r.lo)

theorem Domain.excludes_ne (r : Domain) (k : ℕ) (hk : r.admits k) (z : ℤ)
    (hz : r.excludes z=true) : (k:ℤ)≠z := by
  obtain ⟨lo,hi,bit⟩ := hk
  rintro rfl
  simp [Domain.excludes,bit,show ¬(k:ℤ)<r.lo by omega,show ¬(r.hi:ℤ)<k by omega] at hz

def Domain.twiceExcludes (r : Domain) (z : ℤ) := decide (z%2≠0) || r.excludes (z/2)

theorem Domain.twice_ne (r : Domain) (k : ℕ) (hk : r.admits k) (z : ℤ)
    (hz : r.twiceExcludes z=true) : 2*(k:ℤ)≠z := by
  rintro rfl
  have h : (2*(k:ℤ))%2=0 := by omega
  have v : (2*(k:ℤ))/2=k := by omega
  simp [Domain.twiceExcludes,h,v] at hz
  exact r.excludes_ne k hk _ hz rfl

def Frame.last (f : Frame) (r : Domain) : Bool :=
  r.excludes (f.x-f.v) && r.excludes (f.y-f.v) &&
  r.twiceExcludes (f.x-f.w) && r.twiceExcludes (f.y-f.w) && r.excludes (f.v-f.w)

theorem at_last (f : Frame) (r : Domain) (k : ℕ) (hk : r.admits k)
    (hp : positive (f.board k)) (hl : lowOK 1 f.x f.y=true)
    (ok : f.last r=true) : ¬canEmptyWithin 1 (state (f.board k)) := by
  apply distinct_one _ hp
  obtain ⟨_,_,hc,he⟩ := hp
  change 0<((k:ℤ)+f.v).toNat at hc
  change 0<(2*(k:ℤ)+f.w).toNat at he
  simp only [Frame.last,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,g⟩ := ok
  have va := r.excludes_ne k hk _ a
  have vb := r.excludes_ne k hk _ b
  have vc := r.twice_ne k hk _ c
  have ve := r.twice_ne k hk _ e
  have vg := r.excludes_ne k hk _ g
  have xy := (low_step _ _ _ hl).1
  simp only [apart,Frame.board]
  omega

def allSix (p : Fin 6 → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4 && p 5
theorem of_allSix {p : Fin 6 → Bool} (h : allSix p=true) (i : Fin 6) : p i=true := by
  simp only [allSix,Bool.and_eq_true] at h
  fin_cases i <;> tauto

def rigid (r : Domain) : ℕ → Frame → Bool
  | 0,_ => true
  | 1,f => decide (2*f.error<r.lo) || f.last r
  | d+2,f => decide (2^(d+2)*f.error<r.lo) ||
    (decide (2*f.error<r.lo) && allSix (fun i => rigid r (d+1) (f.children i)))

theorem rigid_sound (r : Domain) (k : ℕ) (hk : r.admits k) (d : ℕ) (f : Frame)
    (hp : positive (f.board k)) (hl : lowOK d f.x f.y=true) (ok : rigid r d f=true) :
    ¬canEmptyWithin d (state (f.board k)) := by
  have lower := hk.1
  induction d generalizing f with
  | zero =>
    obtain ⟨a,b,c,e⟩ := hp
    rintro ⟨i,h⟩;fin_cases i <;> simp [state] at h <;> omega
  | succ d ih =>
    cases d with
    | zero =>
      simp only [rigid,Bool.or_eq_true,decide_eq_true_eq] at ok
      rcases ok with gap|ok
      · exact coarse 1 k f (by simpa only [pow_one] using gap.trans_le lower) hp hl
      · exact at_last f r k hk hp hl ok
    | succ d =>
      simp only [rigid,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases ok with gap|⟨room,hs⟩
      · exact coarse _ k f (gap.trans_le lower) hp hl
      · have actual := room.trans_le lower
        apply safe_children _ _ hp
        intro i hit
        apply ih (f.children i) (child_pos f k (d+1) actual hp hl i) (low_children _ f hl i) (of_allSix hs i)
        exact transfer_child f k _ actual i hit

end PouringTails.Rigid

namespace PouringTails.Words
def seedBlock (q : Block) (i : Edge) := if i=0 then q else blank
end PouringTails.Words

namespace PouringTails.Narrow
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Words
def thinBounded (h : ℕ) (g : Edge → List Board) := ∀ i,∀ s∈g i,mass s<2^h

theorem thinParent_bound {h : ℕ} {g : Edge → List Board} (hb : thinBounded h g) {i : Edge} {s}
    (hm : s∈parents g i) : mass s<2^h := by
  obtain ⟨j,_,mem⟩ := mem_parents.mp hm;exact hb _ _ mem

theorem thinAdvance_pack {h : ℕ} {g : Edge → List Board} (hb : thinBounded h g) (i : Edge) :
    advancePacked (h+1) (fun j => pack (h+1) (g j)) i=pack (h+1) (advance g i) := by
  unfold advancePacked
  rw [gather_pack]
  simp only [pack,advance,List.length_map]
  rw [children_enc (canonical_layout h _) (fun s hs => by have := thinParent_bound hb hs;omega)]

theorem thinAdvance_bounded {g : Edge → List Board} {h : ℕ} (hb : thinBounded h g) : thinBounded h (advance g) := by
  intro i s hs
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  simpa only [child_mass] using thinParent_bound hb hu

theorem thinStage_pack (n : ℕ) {h : ℕ} {g : Edge → List Board} (hb : thinBounded h g) :
    stagePacked (h+1) n (fun i => pack (h+1) (g i)) = fun i => pack (h+1) (stage n g i) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have eqn := funext (thinAdvance_pack hb)
    simp only [stagePacked,stage,eqn,ih (thinAdvance_bounded hb)]

end PouringTails.Narrow

namespace PouringTails.Words
open PouringTails.Packed
structure Packet (d : ℕ) where
  mask : ℕ
  correct : Covers d mask

def joinPacket {d : ℕ} (a b : Packet d) : Packet d :=
  ⟨a.mask ||| b.mask,covers_union _ _ _ a.correct b.correct⟩

def book {d : ℕ} : List (Packet d) → Packet d
  | [] => ⟨0,by intro n h;simp at h⟩
  | p::ps => joinPacket p (book ps)

theorem book_checked {d : ℕ} (ps : List (Packet d)) : Covers d (book ps).mask := (book ps).correct
end PouringTails.Words

namespace PouringTails.Words
open PouringTails.Packed

structure Strip where
  first : ℕ
  a : ℕ
  y : ℕ
  c : ℕ
  gapBits : ℕ
  aBits : ℕ
  yBits : ℕ
  cBits : ℕ

def Strip.read (p : Strip) (b : ℕ) : ℕ → ℕ → ℕ → Board
  | 0,_,_ => ⟨0,0,0,0⟩
  | n+1,prev,z =>
    let total := prev+z%(1 <<< p.gapBits)
    let za := z >>> p.gapBits
    let a := p.a+za%(1 <<< p.aBits)
    let zy := za >>> p.aBits
    let y := p.y+zy%(1 <<< p.yBits)
    let zc := zy >>> p.yBits
    let c := p.c+zc%(1 <<< p.cBits)
    let q := p.read b n total (zc >>> p.cBits)
    ⟨a+(q.a <<< b),y+(q.b <<< b),c+(q.c <<< b),(total-a-y-c)+(q.d <<< b)⟩


end PouringTails.Words

namespace PouringTails.Rigid
open OMA.S_oeis_a383586 PouringTails.Packed

def rootBit (lo hi : ℕ) (z : ℤ) : ℕ :=
  if z<(lo:ℤ) ∨ (hi:ℤ)<z then 0 else 1 <<< (z.toNat-lo)

theorem root_ne {lo hi k : ℕ} (lower : lo≤k) (upper : k≤hi) (z : ℤ)
    (h : (rootBit lo hi z).testBit (k-lo)=false) : (k:ℤ)≠z := by
  rintro rfl
  simp [rootBit,show ¬(k:ℤ)<lo by omega,show ¬(hi:ℤ)<k by omega,Nat.testBit_shiftLeft] at h

def twiceBit (lo hi : ℕ) (z : ℤ) : ℕ := if z%2=0 then rootBit lo hi (z/2) else 0

def Frame.pairBits (lo hi : ℕ) (f : Frame) : ℕ :=
  rootBit lo hi (f.x-f.v) ||| rootBit lo hi (f.y-f.v) ||| twiceBit lo hi (f.x-f.w) |||
  twiceBit lo hi (f.y-f.w) ||| rootBit lo hi (f.v-f.w)

theorem apart_of_bits (f : Frame) (lo hi k : ℕ) (lower : lo≤k) (upper : k≤hi)
    (hp : positive (f.board k)) (low : f.x≠f.y)
    (h : (f.pairBits lo hi).testBit (k-lo)=false) : apart (f.board k) := by
  have two (z : ℤ) (ok : (twiceBit lo hi z).testBit (k-lo)=false) : 2*(k:ℤ)≠z := by
    rintro rfl
    simp only [twiceBit,show (2*(k:ℤ))%2=0 by omega,if_true,show (2*(k:ℤ))/2=k by omega] at ok
    exact root_ne lower upper _ ok rfl
  simp only [Frame.pairBits,Nat.testBit_or,Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,g⟩ := h
  have va := root_ne lower upper _ a
  have vb := root_ne lower upper _ b
  have vc := two _ c
  have ve := two _ e
  have vg := root_ne lower upper _ g
  obtain ⟨_,_,hc,he⟩ := hp
  change 0<((k:ℤ)+f.v).toNat at hc
  change 0<(2*(k:ℤ)+f.w).toNat at he
  simp only [apart,Frame.board]
  omega

def unionSix (p : Fin 6 → ℕ) := p 0 ||| p 1 ||| p 2 ||| p 3 ||| p 4 ||| p 5
theorem union_clear {p : Fin 6 → ℕ} {j : ℕ} (h : (unionSix p).testBit j=false) (i : Fin 6) : (p i).testBit j=false := by
  simp only [unionSix,Nat.testBit_or,Bool.or_eq_false_iff] at h
  fin_cases i <;> tauto

def rigidBits (lo hi : ℕ) : ℕ → Frame → ℕ
  | 0,_ => 0
  | 1,f => if 2*f.error<lo then 0 else f.pairBits lo hi
  | d+2,f => if 2^(d+2)*f.error<lo then 0 else
    if 2*f.error<lo then unionSix (fun i => rigidBits lo hi (d+1) (f.children i))
    else (1 <<< (hi+1-lo))-1

theorem bits_sound (lo hi k : ℕ) (lower : lo≤k) (upper : k≤hi) (d : ℕ) (f : Frame)
    (hp : positive (f.board k)) (low : lowOK d f.x f.y=true)
    (ok : (rigidBits lo hi d f).testBit (k-lo)=false) : ¬canEmptyWithin d (state (f.board k)) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨a,b,c,e⟩ := hp
    rintro ⟨i,h⟩;fin_cases i <;> simp [state] at h <;> omega
  | succ d ih =>
    cases d with
    | zero =>
      by_cases gap : 2*f.error<lo
      · exact coarse 1 k f (by simpa only [pow_one] using gap.trans_le lower) hp low
      · exact distinct_one _ hp (apart_of_bits _ _ _ _ lower upper hp (low_step _ _ _ low).1
          (by simpa only [rigidBits,if_neg gap] using ok))
    | succ d =>
      by_cases gap : 2^(d+2)*f.error<lo
      · exact coarse _ k f (gap.trans_le lower) hp low
      · by_cases room : 2*f.error<lo
        · simp only [rigidBits,if_neg gap,if_pos room] at ok
          have actual := room.trans_le lower
          apply safe_children _ _ hp
          intro i hit
          apply ih _ (child_pos f k _ actual hp low i) (low_children _ f low i) (union_clear ok i)
          exact transfer_child f k _ actual i hit
        · have span : k-lo<hi+1-lo := by omega
          simp only [rigidBits,if_neg gap,if_neg room,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at ok
          exact (ok span).elim

end PouringTails.Rigid

namespace PouringTails.Rigid
open OMA.S_oeis_a383586 PouringTails.Packed

structure Line where
  slope : ℤ
  off : ℤ

def Line.value (z : Line) (k : ℕ) : ℤ := z.slope*k+z.off
def Line.diff (x y : Line) : Line := ⟨x.slope-y.slope,x.off-y.off⟩
def Line.twice (x : Line) : Line := ⟨2*x.slope,2*x.off⟩

theorem value_diff (x y : Line) (k : ℕ) : (x.diff y).value k=x.value k-y.value k := by
  dsimp [Line.value,Line.diff];ring
theorem value_twice (x : Line) (k : ℕ) : x.twice.value k=2*x.value k := by
  dsimp [Line.value,Line.twice];ring

def fullBits (lo hi : ℕ) := (1 <<< (hi+1-lo))-1

theorem full_here {lo hi k : ℕ} (lower : lo ≤ k) (upper : k ≤ hi) :
    (fullBits lo hi).testBit (k-lo)=true := by
  simp [fullBits,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,show k-lo<hi+1-lo by omega]

def Line.zeros (lo hi : ℕ) (z : Line) := if z.slope=0 then
    if z.off=0 then fullBits lo hi else 0
  else if (-z.off)%z.slope=0 then rootBit lo hi ((-z.off)/z.slope) else 0

theorem clear_line {lo hi k : ℕ} (lower : lo ≤ k) (upper : k ≤ hi) (z : Line)
    (h : (z.zeros lo hi).testBit (k-lo)=false) : z.value k≠0 := by
  intro eqn
  have e : z.slope*(k:ℤ) = -z.off := by unfold Line.value at eqn;omega
  by_cases zero : z.slope=0
  · have off : z.off=0 := by simpa [Line.value,zero] using eqn
    simp [Line.zeros,zero,off,full_here lower upper] at h
  · have mod0 : (-z.off)%z.slope=0 := by rw [←e];simp
    have div : (-z.off)/z.slope=k := by rw [←e];exact Int.mul_ediv_cancel_left _ zero
    simp only [Line.zeros,if_neg zero,if_pos mod0,div] at h
    exact root_ne lower upper _ h rfl

def edges : Fin 6 → Fin 4 × Fin 4
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3) | 3 => (1,2) | 4 => (1,3) | 5 => (2,3)

theorem edge_cases (i j : Fin 4) (ne : i≠j) :
    ∃ t : Fin 6,edges t=(i,j) ∨ edges t=(j,i) := by
  decide +revert

abbrev Lines := Fin 4 → Line
def directed (z : Lines) (i j : Fin 4) := Function.update (Function.update z i (z i).twice) j ((z j).diff (z i))

def rawBits (lo hi : ℕ) : ℕ → Lines → ℕ
  | 0,_ => 0
  | d+1,z => unionSix (fun t =>
      let (i,j) := edges t
      ((z i).diff (z j)).zeros lo hi ||| rawBits lo hi d (directed z i j) |||
        rawBits lo hi d (directed z j i))

theorem raw_sound {lo hi k : ℕ} (lower : lo ≤ k) (upper : k ≤ hi) (d : ℕ) (z : Lines) (a : State)
    (exactAt : ∀ i,(a i:ℤ)=(z i).value k) (hp : ∀ i,0<a i)
    (ok : (rawBits lo hi d z).testBit (k-lo)=false) : ¬canEmptyWithin d a := by
  induction d generalizing z a with
  | zero =>
    rintro ⟨i,h⟩;exact (hp i).ne' h
  | succ d ih =>
    rintro (⟨i,h⟩|⟨b,⟨i,j,ne,le,rfl⟩,hit⟩)
    · exact (hp i).ne' h
    · obtain ⟨t,ord⟩ := edge_cases i j ne
      have all := union_clear (p := fun t =>
        let (i,j) := edges t
        ((z i).diff (z j)).zeros lo hi ||| rawBits lo hi d (directed z i j) |||
          rawBits lo hi d (directed z j i)) ok t
      have info : (z i).value k≠(z j).value k ∧
          (rawBits lo hi d (directed z i j)).testBit (k-lo)=false := by
        rcases ord with h|h <;> rw [h] at all <;>
          simp only [Nat.testBit_or,Bool.or_eq_false_iff] at all
        · have nz := clear_line lower upper _ all.1.1
          rw [value_diff] at nz
          exact ⟨by omega,all.1.2⟩
        · have nz := clear_line lower upper _ all.1.1
          rw [value_diff] at nz
          exact ⟨by omega,all.2⟩
      have ai := exactAt i;have aj := exactAt j
      have lt : a i<a j := by have := info.1;omega
      apply ih (directed z i j) _ _ _ info.2 hit
      · intro u
        by_cases hj : u=j
        · subst u;simp [directed,value_diff,←ai,←aj];omega
        · by_cases hi : u=i
          · subst u;simp [directed,ne,value_twice,←ai]
          · simp [directed,hj,hi,exactAt]
      · intro u
        by_cases hj : u=j
        · subst u;simp;omega
        · by_cases hi : u=i
          · subst u;simp [ne,hp]
          · simp [hj,hi,hp]

end PouringTails.Rigid

namespace PouringTails.Rigid
open OMA.S_oeis_a383586 PouringTails.Packed

def Frame.lines (f : Frame) : Lines := ![⟨0,f.x⟩,⟨0,f.y⟩,⟨1,f.v⟩,⟨2,f.w⟩]

def normal (f : Frame) (k : ℕ) (i : Fin 6) := i=0 ∨
  state (f.board k) (edges i).1 ≤ state (f.board k) (edges i).2

def Frame.cut (f : Frame) (i : Fin 6) : ℕ :=
  let z := f.lines (edges i).1
  let w := f.lines (edges i).2
  ((z.off-w.off-1)/(w.slope-z.slope)).toNat

def reversed (z : Lines) (t : Fin 6) : Lines :=
  let i := (edges t).1
  let j := (edges t).2
  Function.update (Function.update z i (z j).twice) j ((z i).diff (z j))

private theorem large_positive (f : Frame) (k : ℕ) (hp : positive (f.board k)) :
    0<(k:ℤ)+f.v ∧ 0<2*(k:ℤ)+f.w := by
  obtain ⟨_,_,h,g⟩ := hp
  change 0<((k:ℤ)+f.v).toNat at h
  change 0<(2*(k:ℤ)+f.w).toNat at g
  omega

set_option maxHeartbeats 1600000 in
theorem normal_hits (f : Frame) (k d : ℕ) (i : Fin 6) (hp : positive (f.board k)) (hn : normal f k i) :
    canEmptyWithin d (state (child (f.board k) i)) →
    canEmptyWithin d (state ((f.children i).board k)) := by
  have pos := large_positive _ _ hp
  intro hit
  fin_cases i <;> simp [normal,Frame.board,edges,state] at hn
  · exact hit
  all_goals first
    | (convert hit using 1;funext u;fin_cases u <;> simp [state,child,Frame.children,Frame.board] <;> omega)
    | (have h := OMA.R_oeis_a383586_R1.perm_ce d _ (Equiv.swap (2 : Fin 4) 3) hit
       convert h using 1;funext u
       fin_cases u <;> simp [state,child,Frame.children,Frame.board,Equiv.swap_apply_def] <;> omega)

theorem normal_pos (f : Frame) (k : ℕ) (i : Fin 6) (hp : positive (f.board k))
    (ha : apart (f.board k)) (hn : normal f k i) : positive ((f.children i).board k) := by
  have range := large_positive _ _ hp
  simp only [positive,Frame.board] at hp ⊢
  simp only [apart,Frame.board] at ha
  fin_cases i <;> simp [normal,edges,state,Frame.board] at hn <;>
    simp [Frame.children] <;> omega

theorem cut_bound (f : Frame) (k : ℕ) (i : Fin 6) (hp : positive (f.board k)) (hn : ¬normal f k i) :
    k ≤ f.cut i := by
  have range := large_positive _ _ hp
  fin_cases i <;> simp [normal,edges,state,Frame.board] at hn <;>
    simp [Frame.cut,Frame.lines,edges] <;> omega

set_option maxHeartbeats 1000000 in
theorem reverse_values (f : Frame) (k : ℕ) (i : Fin 6) (hp : positive (f.board k)) (hn : ¬normal f k i) :
    ∀ j, (state (child (f.board k) i) j:ℤ) = (reversed f.lines i j).value k := by
  have range := large_positive _ _ hp
  intro j
  fin_cases i <;> simp [normal,edges,state,Frame.board] at hn <;>
    fin_cases j <;> simp [reversed,Frame.lines,edges,state,Frame.board,child,Line.value,Line.diff,Line.twice,Function.update] <;> omega

end PouringTails.Rigid

namespace PouringTails.Rigid

def Domain.crop (r : Domain) (cap : ℕ) : Domain := ⟨r.lo,min r.hi cap,r.bad⟩

theorem Domain.crop_admits (r : Domain) {k cap : ℕ} (hk : r.admits k) (hc : k ≤ cap) :
    (r.crop cap).admits k := ⟨hk.1,le_min hk.2.1 hc,hk.2.2⟩

theorem Domain.root_clear (r : Domain) (k : ℕ) (hk : r.admits k) (z : ℤ)
    (ok : r.excludes z=true) : (rootBit r.lo r.hi z).testBit (k-r.lo)=false := by
  have nz := r.excludes_ne k hk _ ok
  obtain ⟨lb,ub,_⟩ := hk
  unfold rootBit
  split
  · simp
  · rename_i inside
    have nonneg : 0 ≤ z := by omega
    have idx : k-r.lo≠z.toNat-r.lo := by omega
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,idx,Ne.symm idx]

theorem Domain.twice_clear (r : Domain) (k : ℕ) (hk : r.admits k) (z : ℤ)
    (ok : r.twiceExcludes z=true) : (twiceBit r.lo r.hi z).testBit (k-r.lo)=false := by
  by_cases even : z%2=0
  · exact (by simpa only [twiceBit,if_pos even] using r.root_clear k hk (z/2) (by simpa [Domain.twiceExcludes,even] using ok))
  · simp [twiceBit,even]

theorem Domain.pairs_clear (r : Domain) (k : ℕ) (hk : r.admits k) (f : Frame)
    (ok : f.last r=true) : (f.pairBits r.lo r.hi).testBit (k-r.lo)=false := by
  simp only [Frame.last,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,g⟩ := ok
  simp only [Frame.pairBits,Nat.testBit_or,Bool.or_eq_false_iff]
  exact ⟨⟨⟨⟨r.root_clear k hk _ a,r.root_clear k hk _ b⟩,r.twice_clear k hk _ c⟩,r.twice_clear k hk _ e⟩,r.root_clear k hk _ g⟩

def Line.passes (r : Domain) (z : Line) : Bool :=
  if z.slope=0 then (z.off != 0 || (fullBits r.lo r.hi &&& r.bad == fullBits r.lo r.hi))
  else (decide ((-z.off)%z.slope≠0) || r.excludes ((-z.off)/z.slope))

theorem Line.passes_clear (r : Domain) (k : ℕ) (hk : r.admits k) (z : Line)
    (ok : z.passes r=true) : (z.zeros r.lo r.hi).testBit (k-r.lo)=false := by
  by_cases slope : z.slope=0
  · by_cases off : z.off=0
    · have full := full_here hk.1 hk.2.1
      have eqn : fullBits r.lo r.hi &&& r.bad=fullBits r.lo r.hi := by simpa [Line.passes,slope,off] using ok
      have b := congrArg (fun n : ℕ => n.testBit (k-r.lo)) eqn
      simp [Nat.testBit_and,full,hk.2.2] at b
    · simp [Line.zeros,slope,off]
  · by_cases div : (-z.off)%z.slope=0
    · simp only [Line.zeros,if_neg slope,if_pos div]
      exact r.root_clear _ hk _ (by simpa [Line.passes,slope,div] using ok)
    · simp [Line.zeros,slope,div]

theorem union_clear_of {p : Fin 6 → ℕ} {j : ℕ} (h : ∀ i,(p i).testBit j=false) : (unionSix p).testBit j=false := by
  simp [unionSix,Nat.testBit_or,h]

def rawPass (r : Domain) : ℕ → Lines → Bool
  | 0,_ => true
  | d+1,z => allSix (fun t =>
    let (i,j) := edges t
    ((z i).diff (z j)).passes r && rawPass r d (directed z i j) && rawPass r d (directed z j i))

theorem raw_cleared (r : Domain) (k : ℕ) (hk : r.admits k) (d : ℕ) (z : Lines)
    (ok : rawPass r d z=true) : (rawBits r.lo r.hi d z).testBit (k-r.lo)=false := by
  induction d generalizing z with
  | zero => simp only [rawBits,Nat.zero_testBit]
  | succ d ih =>
    apply union_clear_of
    intro t
    have step := of_allSix (p := fun t =>
      let (i,j) := edges t
      ((z i).diff (z j)).passes r && rawPass r d (directed z i j) && rawPass r d (directed z j i)) ok t
    cases h : edges t with
    | mk i j =>
      rw [h] at step
      simp only [Bool.and_eq_true] at step
      simp only [h,Nat.testBit_or,Bool.or_eq_false_iff]
      exact ⟨⟨Line.passes_clear _ _ hk _ step.1.1,ih _ step.1.2⟩,ih _ step.2⟩

def fallbackPass (r : Domain) (d : ℕ) (f : Frame) (i : Fin 6) : Bool :=
  if i=0 then true else if r.lo ≤ min r.hi (f.cut i) then rawPass (r.crop (f.cut i)) d (reversed f.lines i) else true


end PouringTails.Rigid

namespace PouringTails.Cascade
def teeth (g : ℕ) : ℕ → ℕ
  | 0 => (1 <<< g)-1
  | t+1 =>
    let u := teeth g t
    u ||| (u <<< (2*g*2^t))

theorem tooth (g t j i : ℕ) (jj : j < 2^t) (ii : i < g) :
    (teeth g t).testBit (2*g*j+i)=true := by
  induction t generalizing j with
  | zero =>
    have jz : j=0 := by simpa using jj
    subst j
    simpa [teeth,PouringTails.Rigid.fullBits,show g-1+1=g by omega] using (PouringTails.Rigid.full_here (lo:=0) (hi:=g-1) (k:=i) (by omega) (by omega))
  | succ t ih =>
    rw [teeth,Nat.testBit_or,Bool.or_eq_true]
    by_cases small : j < 2^t
    · exact Or.inl (ih j small)
    · right
      let q := j-2^t
      have jq : j=2^t+q := by dsimp [q];omega
      have qb : q < 2^t := by rw [pow_succ] at jj;omega
      rw [show 2*g*j+i=2*g*2^t+(2*g*q+i) by rw [jq];ring,Nat.testBit_shiftLeft]
      simp [ih q qb]

def splitWiden (g t x : ℕ) := (x ||| (x <<< g)) &&& teeth g (t+1)

private theorem pass_low (g t x j i : ℕ) (jb : j < 2^t) (ib : i < g)
    (bit : x.testBit (2*(2*g)*j+i)=true) :
    (splitWiden g t x).testBit (2*g*(2*j)+i)=true := by
  have jj : 2*j < 2^(t+1) := by rw [pow_succ];omega
  simp only [splitWiden,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨Or.inl (by convert bit using 2 <;> ring),tooth g _ _ _ jj ib⟩

private theorem pass_high (g t x j i : ℕ) (jb : j < 2^t) (ib : i < g)
    (bit : x.testBit (2*(2*g)*j+(g+i))=true) :
    (splitWiden g t x).testBit (2*g*(2*j+1)+i)=true := by
  have jj : 2*j+1 < 2^(t+1) := by rw [pow_succ];omega
  simp only [splitWiden,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨Or.inr ?_,tooth g _ _ _ jj ib⟩
  rw [show 2*g*(2*j+1)+i=g+(2*(2*g)*j+(g+i)) by ring,Nat.testBit_shiftLeft]
  simp [bit]

def cascade : ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | s+1,t,x => cascade s (t+1) (splitWiden (2^s) t x)

theorem cascade_bit (s t x j i : ℕ) (jb : j < 2^t) (ib : i < 2^s)
    (bit : x.testBit (2*2^s*j+i)=true) : (cascade s t x).testBit (2*(2^s*j+i))=true := by
  induction s generalizing t x j i with
  | zero =>
    have iz : i=0 := by simpa using ib
    subst i;simpa [cascade] using bit
  | succ s ih =>
    let g := 2^s
    have pow : 2^(s+1)=2*g := by dsimp [g];rw [pow_succ,Nat.mul_comm]
    rw [pow] at bit ib ⊢
    by_cases sm : i < g
    · have m := pass_low g t x j i jb sm bit
      have jj : 2*j < 2^(t+1) := by rw [pow_succ];omega
      have z := ih (t+1) _ (2*j) i jj sm m
      change (cascade s (t+1) (splitWiden g t x)).testBit (2*(2*g*j+i))=true
      convert z using 2 <;> dsimp [g] <;> ring
    · let u := i-g
      have eq : i=g+u := by dsimp [u];omega
      have ub : u < g := by omega
      have jj : 2*j+1 < 2^(t+1) := by rw [pow_succ];omega
      have m := pass_high g t x j u jb ub (by rwa [←eq])
      have z := ih (t+1) _ (2*j+1) u jj ub m
      change (cascade s (t+1) (splitWiden g t x)).testBit (2*(2*g*j+i))=true
      rw [eq]
      convert z using 2 <;> dsimp [g] <;> ring

def fastSpread (w x : ℕ) := if x=0 then 0 else cascade (w.log2+1) 0 x

theorem fastSpread_bit (w x i : ℕ) (ib : i ≤ w) (bit : x.testBit i=true) :
    (fastSpread w x).testBit (2*i)=true := by
  have nz : x≠0 := by rintro rfl;simp at bit
  rw [fastSpread,if_neg nz]
  simpa using cascade_bit (w.log2+1) 0 x 0 i (by decide) (ib.trans_lt Nat.lt_log2_self) (by simpa)

structure Band where
  lo : ℤ
  hi : ℤ
  up : ℕ
  down : ℕ

def Band.Has (b : Band) (v : ℤ) : Prop :=
  b.lo ≤ v ∧ v ≤ b.hi ∧ b.up.testBit (v-b.lo).toNat=true ∧ b.down.testBit (b.hi-v).toNat=true

def singleton (v : ℤ) : Band := ⟨v,v,1,1⟩
theorem has_single (v : ℤ) : (singleton v).Has v := by simp [singleton,Band.Has]

def Band.move (b : Band) (c : ℤ) : Band := ⟨b.lo+c,b.hi+c,b.up,b.down⟩
theorem Band.move_has {b : Band} {v : ℤ} (h : b.Has v) (c : ℤ) : (b.move c).Has (v+c) := by
  obtain ⟨a,z,u,d⟩ := h
  simp only [Band.Has,Band.move]
  exact ⟨by omega,by omega,by simpa only [show v+c-(b.lo+c)=v-b.lo by omega] using u,
    by simpa only [show b.hi+c-(v+c)=b.hi-v by omega] using d⟩

def Band.flip (b : Band) (c : ℤ) : Band := ⟨c-b.hi,c-b.lo,b.down,b.up⟩
theorem Band.flip_has {b : Band} {v : ℤ} (h : b.Has v) (c : ℤ) : (b.flip c).Has (c-v) := by
  obtain ⟨a,z,u,d⟩ := h
  simp only [Band.Has,Band.flip]
  exact ⟨by omega,by omega,by simpa only [show c-v-(c-b.hi)=b.hi-v by omega] using d,
    by simpa only [show c-b.lo-(c-v)=v-b.lo by omega] using u⟩

def Band.twice (b : Band) : Band :=
  ⟨2*b.lo,2*b.hi,fastSpread (b.hi-b.lo).toNat b.up,fastSpread (b.hi-b.lo).toNat b.down⟩
theorem Band.twice_has {b : Band} {v : ℤ} (h : b.Has v) : b.twice.Has (2*v) := by
  obtain ⟨a,z,u,d⟩ := h
  simp only [Band.Has,Band.twice]
  have f := fastSpread_bit (b.hi-b.lo).toNat b.up (v-b.lo).toNat (by omega) u
  have g := fastSpread_bit (b.hi-b.lo).toNat b.down (b.hi-v).toNat (by omega) d
  exact ⟨by omega,by omega,by rwa [show (2*v-2*b.lo).toNat=2*(v-b.lo).toNat by omega],
    by rwa [show (2*b.hi-2*v).toNat=2*(b.hi-v).toNat by omega]⟩

def Band.join (a b : Band) : Band :=
  let lo := min a.lo b.lo
  let hi := max a.hi b.hi
  ⟨lo,hi,(a.up <<< (a.lo-lo).toNat) ||| (b.up <<< (b.lo-lo).toNat),
    (a.down <<< (hi-a.hi).toNat) ||| (b.down <<< (hi-b.hi).toNat)⟩

theorem Band.join_has {a b : Band} {v : ℤ} (h : a.Has v ∨ b.Has v) : (a.join b).Has v := by
  simp only [Band.Has,Band.join,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rcases h with ⟨l,g,u,d⟩|⟨l,g,u,d⟩
  · exact ⟨by omega,by omega,Or.inl ⟨by omega,by convert u using 2 <;> omega⟩,
      Or.inl ⟨by omega,by convert d using 2 <;> omega⟩⟩
  · exact ⟨by omega,by omega,Or.inr ⟨by omega,by convert u using 2 <;> omega⟩,
      Or.inr ⟨by omega,by convert d using 2 <;> omega⟩⟩

def Band.align (b : Band) (start : ℤ) : ℕ := if b.lo ≤ start then b.up >>> (start-b.lo).toNat
  else b.up <<< (b.lo-start).toNat

theorem Band.align_bit {b : Band} {v start : ℤ} (h : b.Has v) (le : start≤v) :
    (b.align start).testBit (v-start).toNat=true := by
  obtain ⟨l,_,u,_⟩ := h
  unfold Band.align
  split
  · rw [Nat.testBit_shiftRight];convert u using 2 <;> omega
  · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,by convert u using 2 <;> omega⟩

open PouringTails.Rigid

structure Group where
  x : ℕ
  y : ℕ
  vals : Band

def Group.C (g : Group) (T : ℤ) := T-(g.x:ℤ)-g.y
def Group.frame (g : Group) (T v : ℤ) : Frame := ⟨g.x,g.y,v,g.C T-v⟩

def Group.bound (g : Group) (T : ℤ) : ℕ :=
  max (max g.x g.y) (max (max g.vals.lo.natAbs g.vals.hi.natAbs)
    (max (g.C T-g.vals.lo).natAbs (g.C T-g.vals.hi).natAbs))

private theorem abs_middle (x y z : ℤ) (lo : x≤y) (hi : y≤z) :
    y.natAbs ≤ max x.natAbs z.natAbs := by
  cases x <;> cases y <;> cases z <;> simp_all [Int.natAbs] <;> omega

theorem Group.controls (g : Group) (T v : ℤ) (mem : g.vals.Has v) :
    (g.frame T v).error ≤ g.bound T := by
  have h1 := abs_middle _ _ _ mem.1 mem.2.1
  have h2 := abs_middle (g.C T-g.vals.hi) (g.C T-v) (g.C T-g.vals.lo) (by have := mem.2.1;omega) (by have := mem.1;omega)
  simp only [Group.frame,Frame.error,Group.bound]
  omega

def Group.next (g : Group) (T : ℤ) : List Group :=
  [⟨2*min g.x g.y,max g.x g.y-min g.x g.y,g.vals⟩,
   ⟨2*g.x,g.y,g.vals.join (g.vals.move (-(g.x:ℤ)))⟩,
   ⟨g.x,2*g.y,g.vals.join (g.vals.move (-(g.y:ℤ)))⟩,
   ⟨g.x,g.y,g.vals.twice.flip (g.C T)⟩]

def Member (gs : List Group) (T : ℤ) (f : Frame) : Prop :=
  ∃ g∈gs, g.vals.Has f.v ∧ g.frame T f.v=f

theorem Group.child_member (g : Group) (T v : ℤ) (mem : g.vals.Has v) (i : Fin 6) :
    Member (g.next T) T ((g.frame T v).children i) := by
  let A : Group := ⟨2*min g.x g.y,max g.x g.y-min g.x g.y,g.vals⟩
  let B : Group := ⟨2*g.x,g.y,g.vals.join (g.vals.move (-(g.x:ℤ)))⟩
  let C : Group := ⟨g.x,2*g.y,g.vals.join (g.vals.move (-(g.y:ℤ)))⟩
  let D : Group := ⟨g.x,g.y,g.vals.twice.flip (g.C T)⟩
  fin_cases i
  · refine ⟨A,by simp [Group.next,A],mem,?_⟩
    simp [A,Group.frame,Group.C,Frame.children];omega
  · refine ⟨B,by simp [Group.next,B],Band.join_has (Or.inr ?_),?_⟩
    · simpa only [Group.frame,Frame.children,sub_eq_add_neg] using Band.move_has mem (-(g.x:ℤ))
    · simp [B,Group.frame,Group.C,Frame.children];ring
  · refine ⟨B,by simp [Group.next,B],Band.join_has (Or.inl mem),?_⟩
    simp [B,Group.frame,Group.C,Frame.children];ring
  · refine ⟨C,by simp [Group.next,C],Band.join_has (Or.inr ?_),?_⟩
    · simpa only [Group.frame,Frame.children,sub_eq_add_neg] using Band.move_has mem (-(g.y:ℤ))
    · simp [C,Group.frame,Group.C,Frame.children];ring
  · refine ⟨C,by simp [Group.next,C],Band.join_has (Or.inl mem),?_⟩
    simp [C,Group.frame,Group.C,Frame.children];ring
  · refine ⟨D,by simp [Group.next,D],?_,?_⟩
    · convert (Band.flip_has (Band.twice_has mem) (g.C T)) using 1 <;> dsimp [Group.frame,Frame.children,D] <;> ring
    · simp [D,Group.frame,Group.C,Frame.children];ring

def put (g : Group) : List Group → List Group
  | [] => [g]
  | q::qs => if g.x=q.x ∧ g.y=q.y then ⟨q.x,q.y,g.vals.join q.vals⟩::qs else q::put g qs

theorem put_mem (g : Group) (gs : List Group) (T : ℤ) (f : Frame)
    (old : Member (g::gs) T f) : Member (put g gs) T f := by
  induction gs with
  | nil => exact old
  | cons q qs ih =>
    obtain ⟨u,hu,hv,eqn⟩ := old
    by_cases same : g.x=q.x ∧ g.y=q.y
    · simp only [put,if_pos same]
      rcases List.mem_cons.mp hu with rfl|hu
      · refine ⟨_,List.mem_cons_self,Band.join_has (Or.inl hv),?_⟩
        simpa [Group.frame,Group.C,same.1,same.2] using eqn
      · rcases List.mem_cons.mp hu with rfl|hu
        · exact ⟨_,List.mem_cons_self,Band.join_has (Or.inr hv),eqn⟩
        · exact ⟨u,List.mem_cons_of_mem _ hu,hv,eqn⟩
    · simp only [put,if_neg same]
      by_cases eq : u.x=q.x ∧ u.y=q.y
      · rcases List.mem_cons.mp hu with rfl|hu
        · exact False.elim (same eq)
        · rcases List.mem_cons.mp hu with rfl|hu
          · exact ⟨_,List.mem_cons_self,hv,eqn⟩
          · obtain ⟨v,mem,has,eqv⟩ := ih ⟨u,List.mem_cons_of_mem _ hu,hv,eqn⟩
            exact ⟨v,List.mem_cons_of_mem _ mem,has,eqv⟩
      · have hmem : u∈g::qs := by
          rcases List.mem_cons.mp hu with rfl|hu
          · simp
          · rcases List.mem_cons.mp hu with rfl|hu
            · exact (eq ⟨rfl,rfl⟩).elim
            · exact List.mem_cons_of_mem _ hu
        obtain ⟨v,mem,has,eqv⟩ := ih ⟨u,hmem,hv,eqn⟩
        exact ⟨v,List.mem_cons_of_mem _ mem,has,eqv⟩

def mergeAll : List Group → List Group
  | [] => []
  | g::gs => put g (mergeAll gs)

theorem merge_mem {gs : List Group} {T : ℤ} {f : Frame} (h : Member gs T f) :
    Member (mergeAll gs) T f := by
  induction gs with
  | nil => exact h
  | cons q qs ih =>
    apply put_mem
    obtain ⟨g,hg,hv,eq⟩ := h
    rcases List.mem_cons.mp hg with rfl|hg
    · exact ⟨_,List.mem_cons_self,hv,eq⟩
    · obtain ⟨w,hw,mem,he⟩ := ih ⟨_,hg,hv,eq⟩
      exact ⟨w,List.mem_cons_of_mem _ hw,mem,he⟩

def advance (T : ℤ) (gs : List Group) := mergeAll (gs.flatMap (fun g => g.next T))

theorem advance_member {T : ℤ} {gs : List Group} {f : Frame} (h : Member gs T f) (i : Fin 6) :
    Member (advance T gs) T (f.children i) := by
  obtain ⟨g,hg,hv,eq⟩ := h
  obtain ⟨q,hq,mem,hv'⟩ := g.child_member T f.v hv i
  rw [eq] at mem hv'
  exact merge_mem ⟨q,List.mem_flatMap.mpr ⟨g,hg,hq⟩,mem,hv'⟩
open OMA.S_oeis_a383586 PouringTails.Rigid PouringTails.Packed

def axis (r : Domain) : ℕ := fastSpread (r.hi-r.lo) ((fullBits r.lo r.hi) ^^^ r.bad)

theorem axis_bit (r : Domain) (k : ℕ) (h : r.admits k) : (axis r).testBit (2*(k-r.lo))=true := by
  apply fastSpread_bit _ _ _ (by have := h.2.1;omega)
  simp [Nat.testBit_xor,full_here h.1 h.2.1,h.2.2]

def avoids (r : Domain) (good : ℕ) (b : Band) : Bool :=
  decide (b.hi<2*(r.lo:ℤ) ∨ 2*(r.hi:ℤ)<b.lo) || ((b.align (2*(r.lo:ℤ)) &&& good)==0)

theorem axis_disjoint (r : Domain) (k : ℕ) (hk : r.admits k) (b : Band) (ok : avoids r (axis r) b=true) :
    ¬b.Has (2*(k:ℤ)) := by
  intro hv
  have minK := hk.1;have maxK := hk.2.1
  have vb := hv.1;have vt := hv.2.1
  simp only [avoids,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  rcases ok with (lo|hi)|dis
  · omega
  · omega
  · have mark := Band.align_bit hv (show 2*(r.lo:ℤ)≤2*(k:ℤ) by omega)
    rw [show (2*(k:ℤ)-2*r.lo).toNat=2*(k-r.lo) by omega] at mark
    have both := congrArg (fun z : ℕ => z.testBit (2*(k-r.lo))) dis
    change Nat.testBit (b.align (2*(r.lo:ℤ)) &&& axis r) (2*(k-r.lo)) = Nat.testBit 0 (2*(k-r.lo)) at both
    simp [Nat.testBit_and,mark,axis_bit r k hk] at both

def Group.separated (g : Group) (T : ℤ) (r : Domain) (good : ℕ) :=
  let twice := g.vals.twice
  let C := g.C T
  avoids r good (twice.flip (2*(g.x:ℤ))) && avoids r good (twice.flip (2*(g.y:ℤ))) &&
    avoids r good (g.vals.move (g.x-C)) && avoids r good (g.vals.move (g.y-C)) &&
    avoids r good (twice.twice.move (-2*C))

theorem Group.apart_of_separated (g : Group) (T v : ℤ) (r : Domain) (k : ℕ) (hk : r.admits k)
    (mem : g.vals.Has v) (pos : positive ((g.frame T v).board k)) (ne : g.x≠g.y)
    (ok : g.separated T r (axis r)=true) : apart ((g.frame T v).board k) := by
  simp only [Group.separated,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
  have m2 := Band.twice_has mem
  have p1 := Band.flip_has m2 (2*(g.x:ℤ));have p2 := Band.flip_has m2 (2*(g.y:ℤ))
  have p3 := Band.move_has mem (g.x-g.C T);have p4 := Band.move_has mem (g.y-g.C T)
  have p5 := Band.move_has (Band.twice_has m2) (-2*g.C T)
  have xa : 2*(k:ℤ)≠2*g.x-2*v := fun eq => axis_disjoint _ _ hk _ a (eq.symm ▸ p1)
  have ya : 2*(k:ℤ)≠2*g.y-2*v := fun eq => axis_disjoint _ _ hk _ b (eq.symm ▸ p2)
  have xb : 2*(k:ℤ)≠v+(g.x-g.C T) := fun eq => axis_disjoint _ _ hk _ c (eq.symm ▸ p3)
  have yb : 2*(k:ℤ)≠v+(g.y-g.C T) := fun eq => axis_disjoint _ _ hk _ d (eq.symm ▸ p4)
  have cc : 2*(k:ℤ)≠2*(2*v)+(-2*g.C T) := fun eq => axis_disjoint _ _ hk _ e (eq.symm ▸ p5)
  simp only [Group.frame,Frame.board,positive] at pos
  simp only [Group.frame,Frame.board,apart]
  omega

def bitScan : ℕ → ℕ → ℤ → (ℤ → Bool) → Bool
  | 0,m,start,p => !m.testBit 0 || p start
  | d+1,m,start,p => if m=0 then true else
    let n := 2^d
    bitScan d (m%(1<<<n)) start p && bitScan d (m>>>n) (start+n) p

theorem scan_value (d m i : ℕ) (start : ℤ) (p : ℤ → Bool) (lo : i<2^d) (mem : m.testBit i=true)
    (ok : bitScan d m start p=true) : p (start+i)=true := by
  induction d generalizing m i start with
  | zero =>
    have iz : i=0 := by simpa using lo
    subst i;simpa [bitScan,mem] using ok
  | succ d ih =>
    have nz : m≠0 := by rintro rfl;simp at mem
    simp only [bitScan,if_neg nz,Bool.and_eq_true] at ok
    by_cases low : i<2^d
    · exact ih _ _ _ low (by simp [Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,low,mem]) ok.1
    · have le : 2^d ≤ i := by omega
      have hl : i-2^d<2^d := by rw [pow_succ] at lo;omega
      have hm : (m >>> (2^d)).testBit (i-2^d)=true := by simp [Nat.testBit_shiftRight,Nat.add_sub_of_le le,mem]
      have r := ih _ _ _ hl hm ok.2
      convert r using 2;omega

def Band.every (b : Band) (low high : ℤ) (p : ℤ → Bool) : Bool :=
  let lb := max b.lo low
  let ub := min b.hi high
  if ub<lb then true else
    let w := (ub-lb).toNat
    bitScan (w.log2+1) ((b.align lb)%(1<<<(w+1))) lb p

theorem Band.every_at (b : Band) (lo hi v : ℤ) (p : ℤ → Bool) (mem : b.Has v)
    (lb : lo ≤ v) (ub : v ≤ hi) (ok : b.every lo hi p=true) : p v=true := by
  let l := max b.lo lo;let u := min b.hi hi;let w := (u-l).toNat
  have lv : l ≤ v := max_le mem.1 lb
  have vu : v ≤ u := le_min mem.2.1 ub
  have not_lt : ¬u<l := by omega
  change (if u<l then true else bitScan (w.log2+1) ((b.align l)%(1<<<(w+1))) l p)=true at ok
  rw [if_neg not_lt] at ok
  have idx : (v-l).toNat ≤ w := by dsimp [w];omega
  have bit := Band.align_bit mem lv
  have q := scan_value (w.log2+1) _ (v-l).toNat l p (idx.trans_lt Nat.lt_log2_self)
    (by simp [Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,show (v-l).toNat<w+1 by omega,bit]) ok
  convert q using 2;omega
open OMA.S_oeis_a383586 PouringTails.Rigid PouringTails.Packed

def Group.risk (g : Group) (T : ℤ) (lo : ℕ) : Fin 6 → ℤ × ℤ
  | 0 => (1,0)
  | 1 => (g.vals.lo, (g.x:ℤ)-lo-1)
  | 2 => (2*(lo:ℤ)+g.C T-g.x+1,g.vals.hi)
  | 3 => (g.vals.lo,(g.y:ℤ)-lo-1)
  | 4 => (2*(lo:ℤ)+g.C T-g.y+1,g.vals.hi)
  | 5 => (((lo:ℤ)+g.C T)/2+1,g.vals.hi)

def Group.escapes (g : Group) (T : ℤ) (r : Domain) (d : ℕ) (t : Fin 6) : Bool :=
  if t=0 then true else
    let b := g.risk T r.lo t
    g.vals.every b.1 b.2 (fun v => fallbackPass r d (g.frame T v) t)

theorem Group.escape_valid (g : Group) (T v : ℤ) (r : Domain) (k d : ℕ) (t : Fin 6)
    (hk : r.admits k) (mem : g.vals.Has v) (pos : positive ((g.frame T v).board k))
    (hn : ¬normal (g.frame T v) k t) (ok : g.escapes T r d t=true) :
    fallbackPass r d (g.frame T v) t=true := by
  have tz : t≠0 := fun e => hn (Or.inl e)
  simp only [Group.escapes,if_neg tz] at ok
  apply Band.every_at _ _ _ _ _ mem _ _ ok
  all_goals
    have minK := hk.1
    have a := mem.1
    have b := mem.2.1
    simp only [Group.frame,Frame.board,positive] at pos
    fin_cases t <;> simp [normal,edges,state,Frame.board,Group.frame] at hn <;> simp [Group.risk] <;> omega

def Group.ready (g : Group) (T : ℤ) (r : Domain) (good d : ℕ) : Bool :=
  decide (2*g.bound T<r.lo) || (g.separated T r good && (decide (d=0) || allSix (g.escapes T r d)))

def pool (T : ℤ) (r : Domain) (good : ℕ) : ℕ → List Group → Bool
  | 0,_ => true
  | d+1,gs =>
    let active := gs.filter (fun g => decide (r.lo ≤ 2^(d+1)*g.bound T))
    active.all (fun g => g.ready T r good d) && (if d=0 then true else pool T r good d (advance T active))

private theorem far_apart (f : Frame) (k : ℕ) (far : 2*f.error<k) (low : f.x≠f.y) :
    apart (f.board k) := by
  have hb := f.bounds
  simp only [apart,Frame.board];omega

theorem pool_sound (r : Domain) (k : ℕ) (hk : r.admits k) (T : ℤ) (d : ℕ) (gs : List Group)
    (ok : pool T r (axis r) d gs=true) (f : Frame) (inside : Member gs T f)
    (pos : positive (f.board k)) (low : lowOK d f.x f.y=true) : ¬canEmptyWithin d (state (f.board k)) := by
  induction d generalizing gs f with
  | zero =>
    obtain ⟨a,b,c,e⟩ := pos
    rintro ⟨i,h⟩;fin_cases i <;> simp [state] at h <;> omega
  | succ d ih =>
    obtain ⟨g,gm,mem,eqn⟩ := inside
    have bound := g.controls T f.v mem
    rw [eqn] at bound
    by_cases high : 2^(d+1)*g.bound T<r.lo
    · exact coarse _ _ _ ((Nat.mul_le_mul_left _ bound).trans_lt (high.trans_le hk.1)) pos low
    let active := gs.filter (fun u => decide (r.lo ≤ 2^(d+1)*u.bound T))
    have act : g∈active := List.mem_filter.mpr ⟨gm,by simp [Nat.le_of_not_gt high]⟩
    change (active.all (fun g => g.ready T r (axis r) d) && (if d=0 then true else pool T r (axis r) d (advance T active)))=true at ok
    simp only [Bool.and_eq_true] at ok
    have ready := List.all_eq_true.mp ok.1 g act
    have gp : positive ((g.frame T f.v).board k) := eqn ▸ pos
    have gl : lowOK (d+1) (g.frame T f.v).x (g.frame T f.v).y=true := eqn ▸ low
    have lowNe := (low_step _ _ _ low).1
    have gn : g.x≠g.y := (low_step _ _ _ gl).1
    by_cases far : 2*g.bound T<r.lo
    · have room : 2*f.error<k := (Nat.mul_le_mul_left _ bound).trans_lt (far.trans_le hk.1)
      cases d with
      | zero => exact distinct_one _ pos (far_apart f k room lowNe)
      | succ d =>
        apply safe_children _ _ pos
        intro t hit
        apply ih (advance T active) ok.2 _ (advance_member ⟨g,act,mem,eqn⟩ t)
          (child_pos f k _ room pos low t) (low_children _ f low t)
        exact transfer_child f k _ room t hit
    · simp only [Group.ready,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ready
      obtain ⟨sep,esc⟩ := ready.resolve_left far
      have apartF := g.apart_of_separated T f.v r k hk mem gp gn sep
      rw [eqn] at apartF
      cases d with
      | zero => exact distinct_one _ pos apartF
      | succ d =>
        have checks := esc.resolve_left (Nat.succ_ne_zero _)
        apply safe_children _ _ pos
        intro t hit
        by_cases normal' : normal f k t
        · apply ih (advance T active) ok.2 _ (advance_member ⟨g,act,mem,eqn⟩ t)
            (normal_pos _ _ _ pos apartF normal') (low_children _ f low t)
          exact normal_hits _ _ _ _ pos normal' hit
        · have normalG : ¬ normal (g.frame T f.v) k t := eqn ▸ normal'
          have pass := g.escape_valid T f.v r k (d+1) t hk mem gp normalG (of_allSix checks t)
          rw [eqn] at pass
          have t0 : t≠0 := fun e => normal' (Or.inl e)
          have boundK := cut_bound _ _ _ pos normal'
          have cap := le_min hk.2.1 boundK
          have lb := hk.1.trans cap
          simp only [fallbackPass,if_neg t0,if_pos lb] at pass
          have clear := raw_cleared _ _ (r.crop_admits hk boundK) _ _ pass
          have cp := positive_child (f.board k) pos apartF t
          apply raw_sound hk.1 cap (d+1) (reversed f.lines t) _ (reverse_values _ _ _ pos normal') _ clear hit
          obtain ⟨a,b,c,e⟩ := cp
          intro j;fin_cases j <;> assumption

def certify (r : Domain) (d : ℕ) (f : Frame) :=
  pool (f.x+f.y+f.v+f.w) r (axis r) d [⟨f.x,f.y,singleton f.v⟩]

theorem certify_sound (r : Domain) (k : ℕ) (hk : r.admits k) (d : ℕ) (f : Frame)
    (pos : positive (f.board k)) (low : lowOK d f.x f.y=true) (ok : certify r d f=true) :
    ¬canEmptyWithin d (state (f.board k)) := by
  apply pool_sound r k hk (f.x+f.y+f.v+f.w) d _ ok f _ pos low
  refine ⟨_,List.mem_cons_self,has_single _,?_⟩
  cases f
  simp [Group.frame,Group.C] <;> ring

open OMA.S_oeis_a383586 PouringTails.Rigid PouringTails.Packed

def RowCover (d start count mask : ℕ) : Prop :=
  ∀ j, j < count → mask.testBit j=true → ¬diameterAtMost (start+3*j) d

theorem row_union {d start count a b : ℕ}
    (ha : RowCover d start count a) (hb : RowCover d start count b) : RowCover d start count (a ||| b) := by
  intro j hj hit
  simp only [Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (ha j hj) (hb j hj)

def validBits (r : Domain) := fullBits r.lo r.hi ^^^ r.bad

theorem row_certified (start count d : ℕ) (r : Domain) (f : Frame)
    (span : r.lo+count ≤ r.hi+1)
    (mass : (start:ℤ)=3*(r.lo:ℤ)+f.x+f.y+f.v+f.w)
    (positive0 : positive (f.board r.lo))
    (low : lowOK d f.x f.y=true) (check : certify r d f=true) :
    RowCover d start count (validBits r) := by
  intro j hj marked hd
  let k := r.lo+j
  have kMin : r.lo ≤ k := by dsimp [k];omega
  have kMax : k ≤ r.hi := by dsimp [k];omega
  have idx : k-r.lo=j := by dsimp [k];omega
  have raw := full_here kMin kMax
  rw [idx] at raw
  have hk : r.admits k := by
    refine ⟨kMin,kMax,?_⟩
    rw [idx]
    simpa [validBits,Nat.testBit_xor,raw] using marked
  simp only [Frame.board,positive] at positive0
  have pos : positive (f.board k) := by
    simp only [Frame.board,positive];omega
  apply certify_sound _ k hk _ f pos low check (hd _ ?_)
  simp [total,state,Fin.sum_univ_four,Frame.board,k]
  omega

def divOK (mask cut s q : ℕ) : Bool :=
  decide (1 < q) && decide (s%q=0) && (decide (cut < s/q) || mask.testBit (s/q))

theorem divOK_hard {d mask cut s q : ℕ} (base : Covers d mask) (pos : 0 < s)
    (ih : ∀ n < s, cut < n → ¬diameterAtMost n d) (h : divOK mask cut s q=true) :
    ¬diameterAtMost s d := by
  simp only [divOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨qgt,re⟩,older⟩ := h
  have hard := older.elim (ih _ (Nat.div_lt_self pos qgt)) (base _)
  have eq := Nat.mod_add_div s q
  rw [re,zero_add] at eq
  exact eq ▸ hard_multiple (by omega) hard

def rowTest (mask cut start good : ℕ) (j : ℕ) : Bool :=
  let s := start+3*j
  good.testBit j || mask.testBit s || (List.range 12).any (divOK mask cut s)

theorem rowTest_hard {d mask cut start good count j : ℕ}
    (base : Covers d mask) (row : RowCover d start count good) (hj : j < count)
    (hs : 0 < start+3*j) (ih : ∀ n < start+3*j, cut < n → ¬diameterAtMost n d)
    (h : rowTest mask cut start good j=true) : ¬diameterAtMost (start+3*j) d := by
  simp only [rowTest,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with (r|s)|⟨q,_,hq⟩
  · exact row j hj r
  · exact base _ s
  · exact divOK_hard base hs ih hq
end PouringTails.Cascade

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Cascade

def At (d cut S : ℕ) := (∀ n < S, cut < n → ¬diameterAtMost n d) → ¬diameterAtMost S d

def inspectOne (mask cut offset count : ℕ) : Bool :=
  (List.range count).all (fun i =>
    let S := offset+i
    mask.testBit S || (List.range 12).any (divOK mask cut S))

theorem one_at {mask cut offset count S d : ℕ} (cert : Covers d mask)
    (test : inspectOne mask cut offset count=true) (lo : offset ≤ S) (hi : S < offset+count)
    (pos : 0 < S) : At d cut S := by
  intro ih
  have h := List.all_eq_true.mp test (S-offset) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le lo,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with hit|⟨q,_,hit⟩
  · exact cert S hit
  · exact divOK_hard cert pos ih hit

def inspectThree (mask cut start good offset count : ℕ) :=
  (List.range count).all (fun i => rowTest mask cut start good (offset+i))

theorem three_at {mask cut start good offset size j count d : ℕ} (cert : Covers d mask)
    (row : RowCover d start count good) (test : inspectThree mask cut start good offset size=true)
    (lo : offset ≤ j) (hi : j < offset+size) (cj : j < count) (pos : 0 < start+3*j) :
    At d cut (start+3*j) := by
  intro ih
  have hit := List.all_eq_true.mp test (j-offset) (List.mem_range.mpr (by omega))
  apply rowTest_hard cert row cj pos ih
  simpa [Nat.add_sub_of_le lo] using hit

theorem weaken_time (d : ℕ) (a : State) (hit : canEmptyWithin d a) : canEmptyWithin (d+1) a := by
  induction d generalizing a with
  | zero => exact Or.inl hit
  | succ d ih =>
    rcases hit with z|⟨b,h,hit⟩
    · exact Or.inl z
    · exact Or.inr ⟨b,h,ih _ hit⟩

theorem weaken_diameter (d S : ℕ) (hard : ¬diameterAtMost S (d+1)) : ¬diameterAtMost S d :=
  fun hd => hard (fun a ha => weaken_time _ _ (hd a ha))

theorem lower (d start last mask : ℕ)
    (above : ∀ S, last < S → ¬diameterAtMost S (d+1))
    (part : Covers d mask → ∀ S, start < S → S ≤ last → At d start S) (cert : Covers d mask) :
    ∀ S, start < S → ¬diameterAtMost S d := by
  intro S;induction S using Nat.strong_induction_on with
  | h S ih =>
    intro lo
    by_cases high : last<S
    · exact weaken_diameter d S (above S high)
    · exact part cert S lo (by omega) ih

theorem weaken_covers {d mask : ℕ} (h : Covers (d+1) mask) : Covers d mask :=
  fun S hS => weaken_diameter _ _ (h S hS)

theorem empty_row (d start count : ℕ) : RowCover d start count 0 := by
  intro _ _ h;simp at h
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open PouringTails.Words PouringTails.Packed
theorem trim {x y d : ℕ} (hx : Covers d x) (hy : y &&& x = y) : Covers d y := by
  intro k hit
  have t := congrArg (fun a : ℕ => a.testBit k) hy
  change (y &&& x).testBit k=y.testBit k at t
  exact hx _ (by simpa [Nat.testBit_and,hit] using t)
end PouringTails.FiniteRoute

namespace PouringTails.Rigid
open OMA.S_oeis_a383586 PouringTails.Packed

def family (r : ℕ) (shift : ℤ) : Frame := ⟨51,70,shift,(r:ℤ)-shift⟩

private theorem fit (lo hi k r : ℕ) (shift : ℤ) (minK : 35841 ≤ lo) (lower : lo ≤ k) (upper : k ≤ hi)
    (hr : r<3) (hs : -3 ≤ shift ∧ shift ≤ 1)
    (good : (rigidBits lo hi 10 (family r shift)).testBit (k-lo)=false)
    (pair : lowOK 10 51 70=true) : ¬diameterAtMost (3*k+121+r) 10 := by
  let f := family r shift
  have hp : positive (f.board k) := by simp [f,family,positive,Frame.board];omega
  have total_eq : total (state (f.board k))=3*k+121+r := by
    simp [total,Fin.sum_univ_four,state,Frame.board,f,family];omega
  exact fun hd => bits_sound lo hi k lower upper 10 f hp pair good (hd _ total_eq)

def commonBad (lo hi r : ℕ) : ℕ := rigidBits lo hi 10 (family r 0) &&&
  rigidBits lo hi 10 (family r 1) &&& rigidBits lo hi 10 (family r (-3))

theorem upper_of_masks (S : ℕ) (lb : 107644 ≤ S) (ub : S<215164)
    (clear : ∀ r : Fin 3,commonBad 35841 71680 r=0)
    (pair : lowOK 10 51 70=true) : ¬diameterAtMost S 10 := by
  let k := (S-121)/3
  let r := (S-121)%3
  have lower : 35841 ≤ k := by dsimp [k];omega
  have upper : k ≤ 71680 := by dsimp [k];omega
  have hr : r<3 := Nat.mod_lt _ (by decide)
  have sum : S=3*k+121+r := by dsimp [k,r];omega
  have bit := congrArg (fun m : ℕ => m.testBit (k-35841)) (clear ⟨r,hr⟩)
  simp only [Nat.zero_testBit] at bit
  change (commonBad 35841 71680 r).testBit (k-35841)=false at bit
  simp only [commonBad,Nat.testBit_and,Bool.and_eq_false_iff] at bit
  rw [sum]
  by_cases b0 : (rigidBits 35841 71680 10 (family r 0)).testBit (k-35841)=false
  · exact fit _ _ _ _ 0 (by decide) lower upper hr (by decide) b0 pair
  by_cases b1 : (rigidBits 35841 71680 10 (family r 1)).testBit (k-35841)=false
  · exact fit _ _ _ _ 1 (by decide) lower upper hr (by decide) b1 pair
  apply fit _ _ _ _ (-3) (by decide) lower upper hr (by decide) _ pair
  cases x : (rigidBits 35841 71680 10 (family r 0)).testBit (k-35841) <;>
    cases y : (rigidBits 35841 71680 10 (family r 1)).testBit (k-35841) <;> simp_all

end PouringTails.Rigid

namespace PouringTails.Three
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Rigid
def Separated (t : State) : Prop :=
  Function.Injective t ∧
  (∀ i j, i≠j → 3*t i≠t j) ∧
  (∀ i j k, i≠j → i≠k → j≠k → t i+t j≠t k) ∧
  (∀ i j k, i≠j → i≠k → j≠k → t i≤t k → 2*t i≠t j)
private theorem positive_injective {t : State} (hp : ∀ i, 0<t i) (hinj : Function.Injective t) :
    ¬canEmptyWithin 1 t := by
  rintro (⟨i,hi⟩|⟨v,⟨i,j,ne,le,rfl⟩,k,hk⟩)
  · exact (hp i).ne' hi
  · by_cases kj : k=j
    · subst k; simp at hk;exact ne (hinj (by omega))
    · rw [Function.update_of_ne kj] at hk
      by_cases ki : k=i
      · subst k;simp at hk;exact (hp i).ne' hk
      · rw [Function.update_of_ne ki] at hk;exact (hp k).ne' hk

theorem two_safe {t : State} (pos : ∀ i,0<t i) (h : Separated t) : ¬canEmptyWithin 2 t := by
  obtain ⟨inj,triple,sum,dbl⟩ := h
  rintro (⟨i,hi⟩|⟨v,⟨i,j,ij,le,rfl⟩,hit⟩)
  · exact (pos i).ne' hi
  apply positive_injective _ _ hit
  · intro k
    by_cases kj : k=j
    · subst k;simp;have := inj.ne ij;omega
    · rw [Function.update_of_ne kj]
      by_cases ki : k=i
      · subst k;simp [pos]
      · rw [Function.update_of_ne ki];exact pos k
  · intro x y eqn
    by_contra xy
    by_cases xi : x=i <;> by_cases xj : x=j <;> by_cases yi : y=i <;> by_cases yj : y=j
    all_goals first | exact xy (by grind) | exact ij (by grind) | skip
    all_goals simp only [Function.update,xi,xj,yi,yj,dif_neg,dif_pos,ite_false,ite_true] at eqn
    all_goals first
      | exact triple i j ij (by omega)
      | exact dbl i y j (by grind) ij (by grind) le (by omega)
      | exact dbl i x j (by grind) ij (by grind) le (by omega)
      | exact sum i x j (by grind) ij (by grind) (by omega)
      | exact sum i y j (by grind) ij (by grind) (by omega)
      | exact xy (inj (by simpa using eqn))
end PouringTails.Three

namespace PouringTails.Three
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Rigid
structure Rule where
  left : ℕ
  right : ℕ
  small : ℕ
  big : ℕ
deriving DecidableEq
def side (s : Board) (v : ℕ) := (v%8)*s.a+((v/8)%8)*s.b+((v/64)%8)*s.c+((v/512)%8)*s.d
def Rule.Pass (r : Rule) (s : Board) := side s r.left ≠ side s r.right ∨ side s r.small < side s r.big

def smallRules : List Rule := [
  ⟨1,8,0,0⟩,⟨1,64,0,0⟩,⟨1,512,0,0⟩,⟨2,8,64,1⟩,⟨2,8,512,1⟩,⟨2,64,8,1⟩,⟨2,64,512,1⟩,⟨2,512,8,1⟩,
  ⟨2,512,64,1⟩,⟨3,8,0,0⟩,⟨3,64,0,0⟩,⟨3,512,0,0⟩,⟨8,1,0,0⟩,⟨8,64,0,0⟩,⟨8,512,0,0⟩,⟨9,64,0,0⟩,
  ⟨9,512,0,0⟩,⟨16,1,64,8⟩,⟨16,1,512,8⟩,⟨16,64,1,8⟩,⟨16,64,512,8⟩,⟨16,512,1,8⟩,⟨16,512,64,8⟩,⟨24,1,0,0⟩,
  ⟨24,64,0,0⟩,⟨24,512,0,0⟩,⟨64,1,0,0⟩,⟨64,8,0,0⟩,⟨64,512,0,0⟩,⟨65,8,0,0⟩,⟨65,512,0,0⟩,⟨72,1,0,0⟩,
  ⟨72,512,0,0⟩,⟨128,1,8,64⟩,⟨128,1,512,64⟩,⟨128,8,1,64⟩,⟨128,8,512,64⟩,⟨128,512,1,64⟩,⟨128,512,8,64⟩,⟨192,1,0,0⟩,
  ⟨192,8,0,0⟩,⟨192,512,0,0⟩,⟨512,1,0,0⟩,⟨512,8,0,0⟩,⟨512,64,0,0⟩,⟨513,8,0,0⟩,⟨513,64,0,0⟩,⟨520,1,0,0⟩,
  ⟨520,64,0,0⟩,⟨576,1,0,0⟩,⟨576,8,0,0⟩,⟨1024,1,8,512⟩,⟨1024,1,64,512⟩,⟨1024,8,1,512⟩,⟨1024,8,64,512⟩,⟨1024,64,1,512⟩,
  ⟨1024,64,8,512⟩,⟨1536,1,0,0⟩,⟨1536,8,0,0⟩,⟨1536,64,0,0⟩]
def largeRules : List Rule := [
  ⟨2,8,0,0⟩,⟨2,64,0,0⟩,⟨2,512,0,0⟩,⟨3,8,0,0⟩,⟨3,16,0,0⟩,⟨3,64,0,0⟩,⟨3,72,0,0⟩,⟨3,128,0,0⟩,
  ⟨3,512,0,0⟩,⟨3,520,0,0⟩,⟨3,576,0,0⟩,⟨4,8,0,0⟩,⟨4,64,0,0⟩,⟨4,512,8,2⟩,⟨4,512,8,3⟩,⟨4,512,64,2⟩,
  ⟨4,512,64,3⟩,⟨5,8,0,0⟩,⟨5,24,0,0⟩,⟨5,64,0,0⟩,⟨5,192,0,0⟩,⟨5,512,8,2⟩,⟨5,512,64,2⟩,⟨5,1536,0,0⟩,
  ⟨6,8,0,0⟩,⟨6,64,0,0⟩,⟨6,512,0,0⟩,⟨7,8,0,0⟩,⟨7,64,0,0⟩,⟨7,512,0,0⟩,⟨9,64,0,0⟩,⟨9,512,0,0⟩,
  ⟨10,64,0,0⟩,⟨10,128,0,0⟩,⟨10,512,0,0⟩,⟨10,1024,0,0⟩,⟨11,64,0,0⟩,⟨11,192,0,0⟩,⟨11,512,0,0⟩,⟨11,1536,0,0⟩,
  ⟨16,64,0,0⟩,⟨16,512,0,0⟩,⟨17,64,0,0⟩,⟨17,128,0,0⟩,⟨17,512,0,0⟩,⟨17,1024,0,0⟩,⟨24,64,0,0⟩,⟨24,128,0,0⟩,
  ⟨24,512,0,0⟩,⟨24,576,0,0⟩,⟨25,64,0,0⟩,⟨25,192,0,0⟩,⟨25,512,0,0⟩,⟨25,1536,0,0⟩,⟨32,64,0,0⟩,⟨32,512,64,24⟩,
  ⟨40,64,0,0⟩,⟨40,192,0,0⟩,⟨40,512,64,16⟩,⟨40,1536,0,0⟩,⟨48,64,0,0⟩,⟨48,512,0,0⟩,⟨56,64,0,0⟩,⟨56,512,0,0⟩,
  ⟨65,16,0,0⟩,⟨65,24,0,0⟩,⟨65,512,0,0⟩,⟨66,16,0,0⟩,⟨66,512,0,0⟩,⟨66,1024,0,0⟩,⟨67,24,0,0⟩,⟨67,512,0,0⟩,
  ⟨67,1536,0,0⟩,⟨72,512,0,0⟩,⟨73,512,0,0⟩,⟨80,512,0,0⟩,⟨80,1024,0,0⟩,⟨88,512,0,0⟩,⟨88,1536,0,0⟩,⟨128,512,2,64⟩,
  ⟨129,512,2,64⟩,⟨129,1024,0,0⟩,⟨136,512,16,64⟩,⟨136,1024,0,0⟩,⟨192,512,0,0⟩,⟨193,512,0,0⟩,⟨193,1536,0,0⟩,⟨200,512,0,0⟩,
  ⟨200,1536,0,0⟩,⟨320,1536,0,0⟩,⟨448,512,0,0⟩,⟨513,16,0,0⟩,⟨513,24,0,0⟩,⟨513,72,0,0⟩,⟨513,192,0,0⟩,⟨514,16,0,0⟩,
  ⟨514,128,3,64⟩,⟨514,128,9,64⟩,⟨515,24,0,0⟩,⟨515,192,0,0⟩,⟨520,192,0,0⟩,⟨528,128,24,64⟩,⟨536,192,0,0⟩]

private def coord (i : Fin 4) := 8^i.val
private theorem single (s : Board) (i : Fin 4) (k : Fin 8) :
    side s (k.val*coord i)=k.val*(state s i) := by
  fin_cases i <;> fin_cases k <;> simp [coord,side,state]
private theorem plus (s : Board) (i j : Fin 4) (hne : i≠j) :
    side s (coord i+coord j)=state s i+state s j := by
  fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | simp [coord,side,state,Nat.add_comm]
theorem small_safe (s : Board) (h : ∀ r∈smallRules, r.Pass s) : Separated (state s) := by
  have one (i : Fin 4) : side s (coord i)=state s i := by simpa using single s i 1
  have zero : side s 0=0 := by simp [side]
  have eqMem : ∀ i j : Fin 4, i≠j → Rule.mk (coord i) (coord j) 0 0 ∈ smallRules := by decide +kernel
  have triMem : ∀ i j : Fin 4, i≠j → Rule.mk (3*coord i) (coord j) 0 0 ∈ smallRules := by decide +kernel
  have sumMem : ∀ i j k : Fin 4, i≠j → i≠k → j≠k → Rule.mk (coord i+coord j) (coord k) 0 0 ∈ smallRules := by decide +kernel
  have dblMem : ∀ i j k : Fin 4, i≠j → i≠k → j≠k → Rule.mk (2*coord i) (coord j) (coord k) (coord i) ∈ smallRules := by decide +kernel
  refine ⟨?_,?_,?_,?_⟩
  · intro i j eqn
    by_contra ne
    have a := h _ (eqMem i j ne)
    simpa [Rule.Pass,one,zero,eqn] using a
  · intro i j ne
    have a := h _ (triMem i j ne)
    have q : side s (3*coord i)=3*(state s i) := single s i 3
    simpa [Rule.Pass,one,zero,q] using a
  · intro i j k ij ik jk
    have a := h _ (sumMem i j k ij ik jk)
    simpa [Rule.Pass,one,zero,plus s i j ij] using a
  · intro i j k ij ik jk le
    have a := h _ (dblMem i j k ij ik jk)
    have q : side s (2*coord i)=2*(state s i) := single s i 2
    simpa [Rule.Pass,one,q,not_lt_of_ge le] using a
end PouringTails.Three

namespace PouringTails.Three
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Rigid
set_option maxHeartbeats 12000000 in
theorem branch0 (a b c d : ℕ) (A : 0<a) (B : a<b) (C : b<c) (D : c<d)
    (h : ∀ p∈largeRules,p.Pass ⟨a,b,c,d⟩) : ∀ p∈smallRules,p.Pass ⟨2*a,b-a,c,d⟩ := by
  simp only [smallRules,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  on_goal 1 => have H := h ⟨3,8,0,0⟩ (by decide +kernel)
  on_goal 2 => have H := h ⟨2,64,0,0⟩ (by decide +kernel)
  on_goal 3 => have H := h ⟨2,512,0,0⟩ (by decide +kernel)
  on_goal 4 => have H := h ⟨5,8,0,0⟩ (by decide +kernel)
  on_goal 5 => have H := h ⟨5,8,0,0⟩ (by decide +kernel)
  on_goal 6 => have H := h ⟨4,64,0,0⟩ (by decide +kernel)
  on_goal 7 => have H := h ⟨4,64,0,0⟩ (by decide +kernel)
  on_goal 8 => have H := h ⟨4,512,8,3⟩ (by decide +kernel)
  on_goal 9 => have H := h ⟨4,512,64,2⟩ (by decide +kernel)
  on_goal 10 => have H := h ⟨7,8,0,0⟩ (by decide +kernel)
  on_goal 11 => have H := h ⟨6,64,0,0⟩ (by decide +kernel)
  on_goal 12 => have H := h ⟨6,512,0,0⟩ (by decide +kernel)
  on_goal 13 => have H := h ⟨3,8,0,0⟩ (by decide +kernel)
  on_goal 16 => have H := h ⟨9,64,0,0⟩ (by decide +kernel)
  on_goal 17 => have H := h ⟨9,512,0,0⟩ (by decide +kernel)
  on_goal 18 => have H := h ⟨2,8,0,0⟩ (by decide +kernel)
  on_goal 19 => have H := h ⟨2,8,0,0⟩ (by decide +kernel)
  on_goal 20 => have H := h ⟨66,16,0,0⟩ (by decide +kernel)
  on_goal 21 => have H := h ⟨66,16,0,0⟩ (by decide +kernel)
  on_goal 22 => have H := h ⟨514,16,0,0⟩ (by decide +kernel)
  on_goal 23 => have H := h ⟨514,16,0,0⟩ (by decide +kernel)
  on_goal 24 => have H := h ⟨5,24,0,0⟩ (by decide +kernel)
  on_goal 25 => have H := h ⟨67,24,0,0⟩ (by decide +kernel)
  on_goal 26 => have H := h ⟨515,24,0,0⟩ (by decide +kernel)
  on_goal 27 => have H := h ⟨2,64,0,0⟩ (by decide +kernel)
  on_goal 31 => have H := h ⟨66,512,0,0⟩ (by decide +kernel)
  on_goal 32 => have H := h ⟨3,72,0,0⟩ (by decide +kernel)
  on_goal 33 => have H := h ⟨513,72,0,0⟩ (by decide +kernel)
  on_goal 38 => have H := h ⟨128,512,2,64⟩ (by decide +kernel)
  on_goal 42 => have H := h ⟨192,512,0,0⟩ (by decide +kernel)
  on_goal 43 => have H := h ⟨2,512,0,0⟩ (by decide +kernel)
  on_goal 48 => have H := h ⟨3,520,0,0⟩ (by decide +kernel)
  all_goals try norm_num [Rule.Pass,side] at H
  all_goals norm_num [Rule.Pass,side] <;> omega
set_option maxHeartbeats 12000000 in
theorem branch1 (a b c d : ℕ) (A : 0<a) (B : a<b) (C : b<c) (D : c<d)
    (h : ∀ p∈largeRules,p.Pass ⟨a,b,c,d⟩) : ∀ p∈smallRules,p.Pass ⟨2*a,b,c-a,d⟩ := by
  simp only [smallRules,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  on_goal 1 => have H := h ⟨2,8,0,0⟩ (by decide +kernel)
  on_goal 2 => have H := h ⟨3,64,0,0⟩ (by decide +kernel)
  on_goal 3 => have H := h ⟨2,512,0,0⟩ (by decide +kernel)
  on_goal 4 => have H := h ⟨4,8,0,0⟩ (by decide +kernel)
  on_goal 5 => have H := h ⟨4,8,0,0⟩ (by decide +kernel)
  on_goal 6 => have H := h ⟨5,64,0,0⟩ (by decide +kernel)
  on_goal 7 => have H := h ⟨5,64,0,0⟩ (by decide +kernel)
  on_goal 8 => have H := h ⟨4,512,8,2⟩ (by decide +kernel)
  on_goal 9 => have H := h ⟨4,512,64,3⟩ (by decide +kernel)
  on_goal 10 => have H := h ⟨6,8,0,0⟩ (by decide +kernel)
  on_goal 11 => have H := h ⟨7,64,0,0⟩ (by decide +kernel)
  on_goal 12 => have H := h ⟨6,512,0,0⟩ (by decide +kernel)
  on_goal 13 => have H := h ⟨2,8,0,0⟩ (by decide +kernel)
  on_goal 14 => have H := h ⟨9,64,0,0⟩ (by decide +kernel)
  on_goal 16 => have H := h ⟨11,64,0,0⟩ (by decide +kernel)
  on_goal 17 => have H := h ⟨10,512,0,0⟩ (by decide +kernel)
  on_goal 20 => have H := h ⟨17,64,0,0⟩ (by decide +kernel)
  on_goal 21 => have H := h ⟨17,64,0,0⟩ (by decide +kernel)
  on_goal 22 => have H := h ⟨16,512,0,0⟩ (by decide +kernel)
  on_goal 23 => have H := h ⟨16,512,0,0⟩ (by decide +kernel)
  on_goal 25 => have H := h ⟨25,64,0,0⟩ (by decide +kernel)
  on_goal 26 => have H := h ⟨24,512,0,0⟩ (by decide +kernel)
  on_goal 27 => have H := h ⟨3,64,0,0⟩ (by decide +kernel)
  on_goal 28 => have H := h ⟨9,64,0,0⟩ (by decide +kernel)
  on_goal 31 => have H := h ⟨65,512,0,0⟩ (by decide +kernel)
  on_goal 32 => have H := h ⟨3,72,0,0⟩ (by decide +kernel)
  on_goal 33 => have H := h ⟨513,72,0,0⟩ (by decide +kernel)
  on_goal 34 => have H := h ⟨2,64,0,0⟩ (by decide +kernel)
  on_goal 35 => have H := h ⟨2,64,0,0⟩ (by decide +kernel)
  on_goal 36 => have H := h ⟨10,128,0,0⟩ (by decide +kernel)
  on_goal 37 => have H := h ⟨10,128,0,0⟩ (by decide +kernel)
  on_goal 38 => have H := h ⟨514,128,3,64⟩ (by decide +kernel)
  on_goal 39 => have H := h ⟨514,128,9,64⟩ (by decide +kernel)
  on_goal 40 => have H := h ⟨5,192,0,0⟩ (by decide +kernel)
  on_goal 41 => have H := h ⟨11,192,0,0⟩ (by decide +kernel)
  on_goal 42 => have H := h ⟨515,192,0,0⟩ (by decide +kernel)
  on_goal 43 => have H := h ⟨2,512,0,0⟩ (by decide +kernel)
  on_goal 50 => have H := h ⟨3,576,0,0⟩ (by decide +kernel)
  all_goals try norm_num [Rule.Pass,side] at H
  all_goals norm_num [Rule.Pass,side] <;> omega
set_option maxHeartbeats 12000000 in
theorem branch2 (a b c d : ℕ) (A : 0<a) (B : a<b) (C : b<c) (D : c<d)
    (h : ∀ p∈largeRules,p.Pass ⟨a,b,c,d⟩) : ∀ p∈smallRules,p.Pass ⟨2*a,b,c,d-a⟩ := by
  simp only [smallRules,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  on_goal 1 => have H := h ⟨2,8,0,0⟩ (by decide +kernel)
  on_goal 2 => have H := h ⟨2,64,0,0⟩ (by decide +kernel)
  on_goal 3 => have H := h ⟨3,512,0,0⟩ (by decide +kernel)
  on_goal 4 => have H := h ⟨4,8,0,0⟩ (by decide +kernel)
  on_goal 5 => have H := h ⟨4,8,0,0⟩ (by decide +kernel)
  on_goal 6 => have H := h ⟨4,64,0,0⟩ (by decide +kernel)
  on_goal 7 => have H := h ⟨4,64,0,0⟩ (by decide +kernel)
  on_goal 8 => have H := h ⟨5,512,8,2⟩ (by decide +kernel)
  on_goal 9 => have H := h ⟨5,512,64,2⟩ (by decide +kernel)
  on_goal 10 => have H := h ⟨6,8,0,0⟩ (by decide +kernel)
  on_goal 11 => have H := h ⟨6,64,0,0⟩ (by decide +kernel)
  on_goal 12 => have H := h ⟨7,512,0,0⟩ (by decide +kernel)
  on_goal 13 => have H := h ⟨2,8,0,0⟩ (by decide +kernel)
  on_goal 15 => have H := h ⟨9,512,0,0⟩ (by decide +kernel)
  on_goal 16 => have H := h ⟨10,64,0,0⟩ (by decide +kernel)
  on_goal 17 => have H := h ⟨11,512,0,0⟩ (by decide +kernel)
  on_goal 20 => have H := h ⟨16,64,0,0⟩ (by decide +kernel)
  on_goal 21 => have H := h ⟨16,64,0,0⟩ (by decide +kernel)
  on_goal 22 => have H := h ⟨17,512,0,0⟩ (by decide +kernel)
  on_goal 23 => have H := h ⟨17,512,0,0⟩ (by decide +kernel)
  on_goal 25 => have H := h ⟨24,64,0,0⟩ (by decide +kernel)
  on_goal 26 => have H := h ⟨25,512,0,0⟩ (by decide +kernel)
  on_goal 27 => have H := h ⟨2,64,0,0⟩ (by decide +kernel)
  on_goal 29 => have H := h ⟨65,512,0,0⟩ (by decide +kernel)
  on_goal 31 => have H := h ⟨67,512,0,0⟩ (by decide +kernel)
  on_goal 33 => have H := h ⟨73,512,0,0⟩ (by decide +kernel)
  on_goal 38 => have H := h ⟨129,512,2,64⟩ (by decide +kernel)
  on_goal 42 => have H := h ⟨193,512,0,0⟩ (by decide +kernel)
  on_goal 43 => have H := h ⟨3,512,0,0⟩ (by decide +kernel)
  on_goal 44 => have H := h ⟨9,512,0,0⟩ (by decide +kernel)
  on_goal 45 => have H := h ⟨65,512,0,0⟩ (by decide +kernel)
  on_goal 48 => have H := h ⟨3,520,0,0⟩ (by decide +kernel)
  on_goal 50 => have H := h ⟨3,576,0,0⟩ (by decide +kernel)
  on_goal 52 => have H := h ⟨2,512,0,0⟩ (by decide +kernel)
  on_goal 53 => have H := h ⟨2,512,0,0⟩ (by decide +kernel)
  on_goal 54 => have H := h ⟨10,1024,0,0⟩ (by decide +kernel)
  on_goal 55 => have H := h ⟨10,1024,0,0⟩ (by decide +kernel)
  on_goal 56 => have H := h ⟨66,1024,0,0⟩ (by decide +kernel)
  on_goal 57 => have H := h ⟨66,1024,0,0⟩ (by decide +kernel)
  on_goal 58 => have H := h ⟨5,1536,0,0⟩ (by decide +kernel)
  on_goal 59 => have H := h ⟨11,1536,0,0⟩ (by decide +kernel)
  on_goal 60 => have H := h ⟨67,1536,0,0⟩ (by decide +kernel)
  all_goals try norm_num [Rule.Pass,side] at H
  all_goals norm_num [Rule.Pass,side] <;> omega
set_option maxHeartbeats 12000000 in
theorem branch3 (a b c d : ℕ) (A : 0<a) (B : a<b) (C : b<c) (D : c<d)
    (h : ∀ p∈largeRules,p.Pass ⟨a,b,c,d⟩) : ∀ p∈smallRules,p.Pass ⟨a,2*b,c-b,d⟩ := by
  simp only [smallRules,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  on_goal 2 => have H := h ⟨9,64,0,0⟩ (by decide +kernel)
  on_goal 6 => have H := h ⟨10,64,0,0⟩ (by decide +kernel)
  on_goal 7 => have H := h ⟨10,64,0,0⟩ (by decide +kernel)
  on_goal 8 => have H := h ⟨2,512,0,0⟩ (by decide +kernel)
  on_goal 9 => have H := h ⟨2,512,0,0⟩ (by decide +kernel)
  on_goal 10 => have H := h ⟨3,16,0,0⟩ (by decide +kernel)
  on_goal 11 => have H := h ⟨11,64,0,0⟩ (by decide +kernel)
  on_goal 12 => have H := h ⟨3,512,0,0⟩ (by decide +kernel)
  on_goal 14 => have H := h ⟨24,64,0,0⟩ (by decide +kernel)
  on_goal 15 => have H := h ⟨16,512,0,0⟩ (by decide +kernel)
  on_goal 16 => have H := h ⟨25,64,0,0⟩ (by decide +kernel)
  on_goal 17 => have H := h ⟨17,512,0,0⟩ (by decide +kernel)
  on_goal 20 => have H := h ⟨40,64,0,0⟩ (by decide +kernel)
  on_goal 21 => have H := h ⟨40,64,0,0⟩ (by decide +kernel)
  on_goal 23 => have H := h ⟨32,512,64,24⟩ (by decide +kernel)
  on_goal 25 => have H := h ⟨56,64,0,0⟩ (by decide +kernel)
  on_goal 26 => have H := h ⟨48,512,0,0⟩ (by decide +kernel)
  on_goal 27 => have H := h ⟨9,64,0,0⟩ (by decide +kernel)
  on_goal 28 => have H := h ⟨24,64,0,0⟩ (by decide +kernel)
  on_goal 30 => have H := h ⟨65,24,0,0⟩ (by decide +kernel)
  on_goal 33 => have H := h ⟨72,512,0,0⟩ (by decide +kernel)
  on_goal 34 => have H := h ⟨17,128,0,0⟩ (by decide +kernel)
  on_goal 35 => have H := h ⟨17,128,0,0⟩ (by decide +kernel)
  on_goal 36 => have H := h ⟨16,64,0,0⟩ (by decide +kernel)
  on_goal 37 => have H := h ⟨16,64,0,0⟩ (by decide +kernel)
  on_goal 39 => have H := h ⟨528,128,24,64⟩ (by decide +kernel)
  on_goal 40 => have H := h ⟨25,192,0,0⟩ (by decide +kernel)
  on_goal 41 => have H := h ⟨40,192,0,0⟩ (by decide +kernel)
  on_goal 42 => have H := h ⟨536,192,0,0⟩ (by decide +kernel)
  on_goal 44 => have H := h ⟨16,512,0,0⟩ (by decide +kernel)
  on_goal 46 => have H := h ⟨513,16,0,0⟩ (by decide +kernel)
  on_goal 51 => have H := h ⟨24,576,0,0⟩ (by decide +kernel)
  all_goals try norm_num [Rule.Pass,side] at H
  all_goals norm_num [Rule.Pass,side] <;> omega
set_option maxHeartbeats 12000000 in
theorem branch4 (a b c d : ℕ) (A : 0<a) (B : a<b) (C : b<c) (D : c<d)
    (h : ∀ p∈largeRules,p.Pass ⟨a,b,c,d⟩) : ∀ p∈smallRules,p.Pass ⟨a,2*b,c,d-b⟩ := by
  simp only [smallRules,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  on_goal 3 => have H := h ⟨9,512,0,0⟩ (by decide +kernel)
  on_goal 6 => have H := h ⟨2,64,0,0⟩ (by decide +kernel)
  on_goal 7 => have H := h ⟨2,64,0,0⟩ (by decide +kernel)
  on_goal 8 => have H := h ⟨10,512,0,0⟩ (by decide +kernel)
  on_goal 9 => have H := h ⟨10,512,0,0⟩ (by decide +kernel)
  on_goal 10 => have H := h ⟨3,16,0,0⟩ (by decide +kernel)
  on_goal 11 => have H := h ⟨3,64,0,0⟩ (by decide +kernel)
  on_goal 12 => have H := h ⟨11,512,0,0⟩ (by decide +kernel)
  on_goal 14 => have H := h ⟨16,64,0,0⟩ (by decide +kernel)
  on_goal 15 => have H := h ⟨24,512,0,0⟩ (by decide +kernel)
  on_goal 16 => have H := h ⟨17,64,0,0⟩ (by decide +kernel)
  on_goal 17 => have H := h ⟨25,512,0,0⟩ (by decide +kernel)
  on_goal 20 => have H := h ⟨32,64,0,0⟩ (by decide +kernel)
  on_goal 21 => have H := h ⟨32,64,0,0⟩ (by decide +kernel)
  on_goal 23 => have H := h ⟨40,512,64,16⟩ (by decide +kernel)
  on_goal 25 => have H := h ⟨48,64,0,0⟩ (by decide +kernel)
  on_goal 26 => have H := h ⟨56,512,0,0⟩ (by decide +kernel)
  on_goal 28 => have H := h ⟨16,64,0,0⟩ (by decide +kernel)
  on_goal 29 => have H := h ⟨72,512,0,0⟩ (by decide +kernel)
  on_goal 30 => have H := h ⟨65,16,0,0⟩ (by decide +kernel)
  on_goal 31 => have H := h ⟨73,512,0,0⟩ (by decide +kernel)
  on_goal 33 => have H := h ⟨88,512,0,0⟩ (by decide +kernel)
  on_goal 39 => have H := h ⟨136,512,16,64⟩ (by decide +kernel)
  on_goal 42 => have H := h ⟨200,512,0,0⟩ (by decide +kernel)
  on_goal 43 => have H := h ⟨9,512,0,0⟩ (by decide +kernel)
  on_goal 44 => have H := h ⟨24,512,0,0⟩ (by decide +kernel)
  on_goal 45 => have H := h ⟨72,512,0,0⟩ (by decide +kernel)
  on_goal 46 => have H := h ⟨513,24,0,0⟩ (by decide +kernel)
  on_goal 47 => have H := h ⟨513,72,0,0⟩ (by decide +kernel)
  on_goal 51 => have H := h ⟨24,576,0,0⟩ (by decide +kernel)
  on_goal 52 => have H := h ⟨17,1024,0,0⟩ (by decide +kernel)
  on_goal 53 => have H := h ⟨17,1024,0,0⟩ (by decide +kernel)
  on_goal 54 => have H := h ⟨16,512,0,0⟩ (by decide +kernel)
  on_goal 55 => have H := h ⟨16,512,0,0⟩ (by decide +kernel)
  on_goal 56 => have H := h ⟨80,1024,0,0⟩ (by decide +kernel)
  on_goal 57 => have H := h ⟨80,1024,0,0⟩ (by decide +kernel)
  on_goal 58 => have H := h ⟨25,1536,0,0⟩ (by decide +kernel)
  on_goal 59 => have H := h ⟨40,1536,0,0⟩ (by decide +kernel)
  on_goal 60 => have H := h ⟨88,1536,0,0⟩ (by decide +kernel)
  all_goals try norm_num [Rule.Pass,side] at H
  all_goals norm_num [Rule.Pass,side] <;> omega
set_option maxHeartbeats 12000000 in
theorem branch5 (a b c d : ℕ) (A : 0<a) (B : a<b) (C : b<c) (D : c<d)
    (h : ∀ p∈largeRules,p.Pass ⟨a,b,c,d⟩) : ∀ p∈smallRules,p.Pass ⟨a,b,2*c,d-c⟩ := by
  simp only [smallRules,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  on_goal 3 => have H := h ⟨65,512,0,0⟩ (by decide +kernel)
  on_goal 4 => have H := h ⟨2,8,0,0⟩ (by decide +kernel)
  on_goal 5 => have H := h ⟨2,8,0,0⟩ (by decide +kernel)
  on_goal 8 => have H := h ⟨66,512,0,0⟩ (by decide +kernel)
  on_goal 9 => have H := h ⟨66,512,0,0⟩ (by decide +kernel)
  on_goal 10 => have H := h ⟨3,8,0,0⟩ (by decide +kernel)
  on_goal 11 => have H := h ⟨3,128,0,0⟩ (by decide +kernel)
  on_goal 12 => have H := h ⟨67,512,0,0⟩ (by decide +kernel)
  on_goal 15 => have H := h ⟨72,512,0,0⟩ (by decide +kernel)
  on_goal 17 => have H := h ⟨73,512,0,0⟩ (by decide +kernel)
  on_goal 22 => have H := h ⟨80,512,0,0⟩ (by decide +kernel)
  on_goal 23 => have H := h ⟨80,512,0,0⟩ (by decide +kernel)
  on_goal 25 => have H := h ⟨24,128,0,0⟩ (by decide +kernel)
  on_goal 26 => have H := h ⟨88,512,0,0⟩ (by decide +kernel)
  on_goal 29 => have H := h ⟨192,512,0,0⟩ (by decide +kernel)
  on_goal 31 => have H := h ⟨193,512,0,0⟩ (by decide +kernel)
  on_goal 33 => have H := h ⟨200,512,0,0⟩ (by decide +kernel)
  on_goal 42 => have H := h ⟨448,512,0,0⟩ (by decide +kernel)
  on_goal 43 => have H := h ⟨65,512,0,0⟩ (by decide +kernel)
  on_goal 44 => have H := h ⟨72,512,0,0⟩ (by decide +kernel)
  on_goal 45 => have H := h ⟨192,512,0,0⟩ (by decide +kernel)
  on_goal 46 => have H := h ⟨513,72,0,0⟩ (by decide +kernel)
  on_goal 47 => have H := h ⟨513,192,0,0⟩ (by decide +kernel)
  on_goal 49 => have H := h ⟨520,192,0,0⟩ (by decide +kernel)
  on_goal 52 => have H := h ⟨129,1024,0,0⟩ (by decide +kernel)
  on_goal 53 => have H := h ⟨129,1024,0,0⟩ (by decide +kernel)
  on_goal 54 => have H := h ⟨136,1024,0,0⟩ (by decide +kernel)
  on_goal 55 => have H := h ⟨136,1024,0,0⟩ (by decide +kernel)
  on_goal 58 => have H := h ⟨193,1536,0,0⟩ (by decide +kernel)
  on_goal 59 => have H := h ⟨200,1536,0,0⟩ (by decide +kernel)
  on_goal 60 => have H := h ⟨320,1536,0,0⟩ (by decide +kernel)
  all_goals try norm_num [Rule.Pass,side] at H
  all_goals norm_num [Rule.Pass,side] <;> omega
def sortedStrict (s : Board) := 0<s.a ∧ s.a<s.b ∧ s.b<s.c ∧ s.c<s.d

theorem scalar_safe (s : Board) (ord : sortedStrict s)
    (valid : ∀ r∈largeRules,r.Pass s) : ¬canEmptyWithin 3 (state s) := by
  obtain ⟨a,b,c,d⟩ := s
  obtain ⟨A,B,C,D⟩ := ord
  change 0<a at A;change a<b at B;change b<c at C;change c<d at D
  have hp : positive ⟨a,b,c,d⟩ := by simp only [positive];omega
  have hd : apart ⟨a,b,c,d⟩ := by simp only [apart];omega
  apply safe_children 2 _ hp
  intro i
  have cp := positive_child _ hp hd i
  apply two_safe
  · intro j
    obtain ⟨a',b',c',d'⟩ := cp
    fin_cases j <;> first | exact a' | exact b' | exact c' | exact d'
  apply small_safe
  have ab := B.le;have ac := B.le.trans C.le;have ad := ac.trans D.le
  have bc := C.le;have bd := C.le.trans D.le;have cd := D.le
  fin_cases i
  · simpa only [child,min_eq_left ab,max_eq_right ab,two_mul] using branch0 a b c d A B C D valid
  · simpa only [child,min_eq_left ac,max_eq_right ac,two_mul] using branch1 a b c d A B C D valid
  · simpa only [child,min_eq_left ad,max_eq_right ad,two_mul] using branch2 a b c d A B C D valid
  · simpa only [child,min_eq_left bc,max_eq_right bc,two_mul] using branch3 a b c d A B C D valid
  · simpa only [child,min_eq_left bd,max_eq_right bd,two_mul] using branch4 a b c d A B C D valid
  · simpa only [child,min_eq_left cd,max_eq_right cd,two_mul] using branch5 a b c d A B C D valid

end PouringTails.Three

namespace PouringTails.Three
open PouringTails.Packed
private theorem side_col (b v : ℕ) (xs : List Board) :
    side (boardEnc b xs) v = enc b (fun s => side s v) xs := by
  simp only [side,boardEnc,enc_mul,enc_add]
def fits (v : ℕ) : Bool :=
  let x := v%8;let y := v/8%8;let z := v/64%8;let w := v/512%8
  decide (x+y+z+w≤16 ∧ y+z+w≤12 ∧ z+w≤8 ∧ w≤4)
private theorem sorted_side (s : Board) (v : ℕ) (ord : s.a ≤ s.b ∧ s.b ≤ s.c ∧ s.c ≤ s.d)
    (cap : fits v=true) : side s v ≤ 4*mass s := by
  obtain ⟨a,b,c,d⟩ := s
  obtain ⟨A,B,C⟩ := ord
  change a≤b at A;change b≤c at B;change c≤d at C
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le A
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le B
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le C
  let x := v%8;let y := v/8%8;let z := v/64%8;let w := v/512%8
  have sz : x+y+z+w≤16 ∧ y+z+w≤12 ∧ z+w≤8 ∧ w≤4 := of_decide_eq_true cap
  change x*a+y*(a+i)+z*(a+i+j)+w*(a+i+j+k)≤4*(a+(a+i)+(a+i+j)+(a+i+j+k))
  calc
    _ = (x+y+z+w)*a+(y+z+w)*i+(z+w)*j+w*k := by ring
    _ ≤ 16*a+12*i+8*j+4*k := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ sz.1)
        (Nat.mul_le_mul_right _ sz.2.1)) (Nat.mul_le_mul_right _ sz.2.2.1)) (Nat.mul_le_mul_right _ sz.2.2.2)
    _ = _ := by ring

private theorem bitHigh (h t : ℕ) (ht : t<2^(h+1)) :
    t &&& 2^h = if 2^h ≤ t then 2^h else 0 := by
  rw [Nat.and_two_pow]
  split
  next hl => simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hl ht]
  next hl => simp [Nat.testBit_lt_two_pow (by omega : t<2^h)]

private def nz (l : Layout) (x y : ℕ) := ((x ^^^ y)+(l.high-l.low)) &&& l.high
private def lt (l : Layout) (x y : ℕ) := l.high ^^^ ((l.high+x-y) &&& l.high)
private def gate (l : Layout) (s : Board) (r : Rule) :=
  nz l (side s r.left) (side s r.right) ||| lt l (side s r.small) (side s r.big)

private theorem nz_col {l : Layout} {h : ℕ} {xs : List Board} (hl : Canonical l h xs)
    (f g : Board → ℕ) (hf : ∀ t∈xs,f t<2^h) (hg : ∀ t∈xs,g t<2^h) :
    nz l (enc (h+1) f xs) (enc (h+1) g xs) =
      enc (h+1) (fun t => if f t≠g t then 2^h else 0) xs := by
  have hp := Nat.two_pow_pos h
  have up : 2^h < 2^(h+1) := by rw [pow_succ];omega
  have xb (t) (ht : t∈xs) := Nat.xor_lt_two_pow (hf t ht) (hg t ht)
  rw [nz,hl.2.2.1,hl.2.2.2,enc_sub _ _ _ _ (fun _ _ => by omega),
    enc_xor _ _ _ _ (fun t ht => (hf t ht).trans up) (fun t ht => (hg t ht).trans up),
    enc_add,enc_and _ _ _ _ (fun t ht => by have := xb t ht;rw [pow_succ];omega) (fun _ _ => up)]
  apply enc_congr
  intro t ht
  have := xb t ht
  try dsimp only
  rw [bitHigh _ _ (by rw [pow_succ];omega)]
  by_cases e : f t=g t
  · simp [e]
  · have non : f t ^^^ g t ≠ 0 := by
      intro eq
      apply e
      simpa [Nat.xor_assoc] using congrArg (fun v : ℕ => v ^^^ g t) eq
    simp [e,show 2^h ≤ (f t ^^^ g t)+(2^h-1) by omega]

private theorem lt_col {l : Layout} {h : ℕ} {xs : List Board} (hl : Canonical l h xs)
    (f g : Board → ℕ) (hf : ∀ t∈xs,f t<2^h) (hg : ∀ t∈xs,g t<2^h) :
    lt l (enc (h+1) f xs) (enc (h+1) g xs) =
      enc (h+1) (fun t => if f t<g t then 2^h else 0) xs := by
  have hp := Nat.two_pow_pos h
  have up : 2^h < 2^(h+1) := by rw [pow_succ];omega
  rw [lt,hl.2.2.1,enc_add,enc_sub _ _ _ _ (fun t ht => by have := hg t ht;omega),
    enc_and _ _ _ _ (fun t ht => by have := hf t ht;rw [pow_succ];omega) (fun _ _ => up),
    enc_xor _ _ _ _ (fun _ _ => up) (fun _ _ => Nat.and_lt_two_pow _ up)]
  apply enc_congr
  intro t ht
  have := hf t ht;have := hg t ht
  try dsimp only
  rw [bitHigh _ _ (by rw [pow_succ];omega)]
  split <;> split <;> first | omega | simp_all

private theorem encOp (b : ℕ) (op : ℕ → ℕ → ℕ) (zero : op 0 0 = 0)
    (md : ∀ x y, op x y % 2^b = op (x%2^b) (y%2^b))
    (dv : ∀ x y, op x y / 2^b = op (x/2^b) (y/2^b))
    (f g : α → ℕ) (xs : List α) (hf : ∀ t ∈ xs,f t<2^b) (hg : ∀ t ∈ xs,g t<2^b) :
    op (enc b f xs) (enc b g xs) = enc b (fun t => op (f t) (g t)) xs := by
  induction xs with
  | nil => exact zero
  | cons x xs ih =>
    have bpos : 0 < 2^b := by positivity
    have hm := md (enc b f (x::xs)) (enc b g (x::xs))
    have hd := dv (enc b f (x::xs)) (enc b g (x::xs))
    simp only [enc] at hm hd ⊢
    simp [Nat.add_mod,Nat.mod_eq_of_lt (hf x (by simp)),Nat.mod_eq_of_lt (hg x (by simp))] at hm
    simp [Nat.add_mul_div_left,bpos,Nat.div_eq_of_lt (hf x (by simp)),Nat.div_eq_of_lt (hg x (by simp))] at hd
    rw [← Nat.mod_add_div (op _ _) (2^b), hm, hd, ih (fun t ht => hf t (by simp [ht]))
        (fun t ht => hg t (by simp [ht]))]



private theorem gate_col {l : Layout} {h : ℕ} {xs : List Board} (hl : Canonical l h xs)
    (r : Rule) (bnd : ∀ v,v=r.left ∨ v=r.right ∨ v=r.small ∨ v=r.big → ∀ t∈xs,side t v<2^h) :
    gate l (boardEnc (h+1) xs) r =
      enc (h+1) (fun t => if side t r.left ≠ side t r.right ∨ side t r.small < side t r.big then 2^h else 0) xs := by
  have hp := Nat.two_pow_pos h
  have up : 2^h < 2^(h+1) := by rw [pow_succ];omega
  simp only [gate,side_col,nz_col hl _ _ (bnd r.left (by tauto)) (bnd r.right (by tauto)),lt_col hl _ _ (bnd r.small (by tauto)) (bnd r.big (by tauto))]
  rw [encOp _ (· ||| ·) rfl (fun _ _ => Nat.or_mod_two_pow) (fun _ _ => Nat.or_div_two_pow) _ _ _
      (fun t _ => by split <;> omega) (fun t _ => by split <;> omega)]
  apply enc_congr
  intro t _
  try dsimp only
  split <;> split <;> simp_all


def checks : List Rule := [⟨1,0,0,0⟩,⟨1,8,0,0⟩,⟨8,64,0,0⟩,⟨64,512,0,0⟩] ++ largeRules
def collect (l : Layout) (s : Board) (rs : List Rule) :=
  rs.foldr (fun r z => gate l s r &&& z) l.high

private theorem collect_member {l : Layout} {s : Board} {rs : List Rule}
    (ok : collect l s rs = l.high) {r : Rule} (mem : r∈rs) :
    gate l s r &&& l.high = l.high := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases val : l.high.testBit j with
  | false => simp
  | true =>
    simp only [Bool.and_true]
    have key := congrArg (fun n : ℕ => n.testBit j) ok
    rw [val] at key
    unfold collect at key
    clear ok
    induction rs with
    | nil => simp at mem
    | cons p ps ih =>
      simp only [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true] at key
      rcases List.mem_cons.mp mem with rfl|ht
      · exact key.1
      · exact ih ht key.2

def threeEnd (l : Layout) (s : Board) : Bool := collect l (sortBoard l s) checks == l.high

theorem three_mem {l : Layout} {h : ℕ} {xs : List Board} (hl : Canonical l h xs)
    (ordered : ∀ t∈xs,t.a ≤ t.b ∧ t.b ≤ t.c ∧ t.c ≤ t.d) (bound : ∀ t∈xs,4*mass t<2^h) (ok : collect l (boardEnc (h+1) xs) checks=l.high) :
    ∀ t∈xs,∀ r∈checks,r.Pass t := by
  intro t ht r hr
  have hp := Nat.two_pow_pos h
  have up : 2^h<2^(h+1) := by rw [pow_succ];omega
  have allfit : checks.all (fun q => fits q.left && fits q.right && fits q.small && fits q.big)=true := by decide +kernel
  have ready := List.all_eq_true.mp allfit r hr
  simp only [Bool.and_eq_true] at ready
  have bnd (v : ℕ) (hv : v=r.left ∨ v=r.right ∨ v=r.small ∨ v=r.big) (x : Board) (hx : x∈xs) :
      side x v<2^h := by
    apply (sorted_side x v (ordered x hx) _).trans_lt (bound x hx)
    rcases hv with e|e|e|e <;> subst v <;> tauto
  have key := collect_member ok hr
  rw [gate_col hl r bnd,hl.2.2.1,enc_and _ _ _ _ (fun x _ => by split <;> omega) (fun _ _ => up)] at key
  have hit := enc_inj (fun _ _ => Nat.and_lt_two_pow _ up) (fun _ _ => up) key t ht
  by_contra bad
  unfold Rule.Pass at bad
  simp [bad] at hit
  omega

private def rawGate (l : Layout) (s : Board) (r : Rule) :=
  (((side s r.left ^^^ side s r.right)+(l.high-l.low)) ||| lt l (side s r.small) (side s r.big))
private theorem collect_raw (l : Layout) (s : Board) (rs : List Rule) :
    collect l s rs = rs.foldr (fun r z => rawGate l s r &&& z) l.high := by
  have cut (xs : List Rule) :
      l.high &&& xs.foldr (fun r z => rawGate l s r &&& z) l.high =
        xs.foldr (fun r z => rawGate l s r &&& z) l.high := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldr_cons]
      rw [Nat.and_left_comm,ih]
  induction rs with
  | nil => rfl
  | cons q qs ih =>
    change gate l s q &&& collect l s qs = rawGate l s q &&& _
    rw [ih]
    let z := qs.foldr (fun r u => rawGate l s r &&& u) l.high
    change gate l s q &&& z = rawGate l s q &&& z
    have hz : l.high &&& z=z := cut qs
    have cutOr (x y H w : ℕ) (hw : H &&& w=w) :
        ((x &&& H) ||| y) &&& w = (x ||| y) &&& w := by
      apply Nat.eq_of_testBit_eq
      intro j
      have e := congrArg (fun v : ℕ => v.testBit j) hw
      simp only [Nat.testBit_and,Nat.testBit_or] at e ⊢
      cases eqH : H.testBit j <;> cases eqW : w.testBit j <;> simp_all
    exact cutOr _ _ _ _ hz

def fastFlags (l : Layout) (s : Board) : ℕ :=
  let bias := l.high-l.low
  let nzF (x y : ℕ) := (x ^^^ y)+bias
  let ltF (x y : ℕ) := l.high ^^^ ((l.high+x-y) &&& l.high)
  let s0 := (0 : ℕ)
  let s1 := s.a
  let s2 := 2*s.a
  let s3 := 3*s.a
  let s4 := 4*s.a
  let s5 := 5*s.a
  let s6 := 6*s.a
  let s7 := 7*s.a
  let s8 := s.b
  let s9 := s.a+s.b
  let s10 := 2*s.a+s.b
  let s11 := 3*s.a+s.b
  let s16 := 2*s.b
  let s17 := s.a+2*s.b
  let s24 := 3*s.b
  let s25 := s.a+3*s.b
  let s32 := 4*s.b
  let s40 := 5*s.b
  let s48 := 6*s.b
  let s56 := 7*s.b
  let s64 := s.c
  let s65 := s.a+s.c
  let s66 := 2*s.a+s.c
  let s67 := 3*s.a+s.c
  let s72 := s.b+s.c
  let s73 := s.a+s.b+s.c
  let s80 := 2*s.b+s.c
  let s88 := 3*s.b+s.c
  let s128 := 2*s.c
  let s129 := s.a+2*s.c
  let s136 := s.b+2*s.c
  let s192 := 3*s.c
  let s193 := s.a+3*s.c
  let s200 := s.b+3*s.c
  let s320 := 5*s.c
  let s448 := 7*s.c
  let s512 := s.d
  let s513 := s.a+s.d
  let s514 := 2*s.a+s.d
  let s515 := 3*s.a+s.d
  let s520 := s.b+s.d
  let s528 := 2*s.b+s.d
  let s536 := 3*s.b+s.d
  let s576 := s.c+s.d
  let s1024 := 2*s.d
  let s1536 := 3*s.d
  let f0 := nzF s1 s0 &&& nzF s1 s8 &&& nzF s8 s64 &&& nzF s64 s512 &&& nzF s2 s8
  let f1 := nzF s2 s64 &&& nzF s2 s512 &&& nzF s3 s8 &&& nzF s3 s16 &&& nzF s3 s64
  let f2 := nzF s3 s72 &&& nzF s3 s128 &&& nzF s3 s512 &&& nzF s3 s520 &&& nzF s3 s576
  let f3 := nzF s4 s8 &&& nzF s4 s64 &&& (nzF s4 s512 ||| ltF s8 s2) &&& (nzF s4 s512 ||| ltF s8 s3) &&& (nzF s4 s512 ||| ltF s64 s2)
  let f4 := (nzF s4 s512 ||| ltF s64 s3) &&& nzF s5 s8 &&& nzF s5 s24 &&& nzF s5 s64 &&& nzF s5 s192
  let f5 := (nzF s5 s512 ||| ltF s8 s2) &&& (nzF s5 s512 ||| ltF s64 s2) &&& nzF s5 s1536 &&& nzF s6 s8 &&& nzF s6 s64
  let f6 := nzF s6 s512 &&& nzF s7 s8 &&& nzF s7 s64 &&& nzF s7 s512 &&& nzF s9 s64
  let f7 := nzF s9 s512 &&& nzF s10 s64 &&& nzF s10 s128 &&& nzF s10 s512 &&& nzF s10 s1024
  let f8 := nzF s11 s64 &&& nzF s11 s192 &&& nzF s11 s512 &&& nzF s11 s1536 &&& nzF s16 s64
  let f9 := nzF s16 s512 &&& nzF s17 s64 &&& nzF s17 s128 &&& nzF s17 s512 &&& nzF s17 s1024
  let f10 := nzF s24 s64 &&& nzF s24 s128 &&& nzF s24 s512 &&& nzF s24 s576 &&& nzF s25 s64
  let f11 := nzF s25 s192 &&& nzF s25 s512 &&& nzF s25 s1536 &&& nzF s32 s64 &&& (nzF s32 s512 ||| ltF s64 s24)
  let f12 := nzF s40 s64 &&& nzF s40 s192 &&& (nzF s40 s512 ||| ltF s64 s16) &&& nzF s40 s1536 &&& nzF s48 s64
  let f13 := nzF s48 s512 &&& nzF s56 s64 &&& nzF s56 s512 &&& nzF s65 s16 &&& nzF s65 s24
  let f14 := nzF s65 s512 &&& nzF s66 s16 &&& nzF s66 s512 &&& nzF s66 s1024 &&& nzF s67 s24
  let f15 := nzF s67 s512 &&& nzF s67 s1536 &&& nzF s72 s512 &&& nzF s73 s512 &&& nzF s80 s512
  let f16 := nzF s80 s1024 &&& nzF s88 s512 &&& nzF s88 s1536 &&& (nzF s128 s512 ||| ltF s2 s64) &&& (nzF s129 s512 ||| ltF s2 s64)
  let f17 := nzF s129 s1024 &&& (nzF s136 s512 ||| ltF s16 s64) &&& nzF s136 s1024 &&& nzF s192 s512 &&& nzF s193 s512
  let f18 := nzF s193 s1536 &&& nzF s200 s512 &&& nzF s200 s1536 &&& nzF s320 s1536 &&& nzF s448 s512
  let f19 := nzF s513 s16 &&& nzF s513 s24 &&& nzF s513 s72 &&& nzF s513 s192 &&& nzF s514 s16
  let f20 := (nzF s514 s128 ||| ltF s3 s64) &&& (nzF s514 s128 ||| ltF s9 s64) &&& nzF s515 s24 &&& nzF s515 s192 &&& nzF s520 s192
  let f21 := (nzF s528 s128 ||| ltF s24 s64) &&& nzF s536 s192
  f0 &&& f1 &&& f2 &&& f3 &&& f4 &&& f5 &&& f6 &&& f7 &&& f8 &&& f9 &&& f10 &&& f11 &&& f12 &&& f13 &&& f14 &&& f15 &&& f16 &&& f17 &&& f18 &&& f19 &&& f20 &&& f21 &&& l.high

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem fast_eq (l : Layout) (s : Board) : fastFlags l s=collect l s checks := by
  rw [collect_raw]
  simp [fastFlags,checks,largeRules,rawGate,lt,side,Nat.and_assoc]
def fastEnd (l : Layout) (s : Board) : Bool := fastFlags l (sortBoard l s) == l.high
theorem fast_eq_end (l : Layout) (s : Board) : fastEnd l s=threeEnd l s := by
  rw [fastEnd,threeEnd,fast_eq]

end PouringTails.Three

namespace PouringTails.Three
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Words PouringTails.Narrow

theorem end_sound {h : ℕ} {xs : List Board} (limit : ∀ t∈xs,4*mass t<2^h)
    (ok : threeEnd (layout (h+1) xs.length) (boardEnc (h+1) xs)=true) :
    ∀ s∈xs,¬canEmptyWithin 3 (state s) := by
  let ys := xs.map sortScalar
  let l := layout (h+1) xs.length
  have hl : Canonical l h xs := canonical_layout _ _
  have hly : Canonical l h ys := by
    obtain ⟨hb,hn,hg,hw⟩ := hl
    exact ⟨hb,by simpa [ys] using hn,by simpa [ys,enc_map] using hg,by simpa [ys,enc_map] using hw⟩
  have lim (t) (ht : t∈ys) : 4*mass t<2^h := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    simpa only [sort_mass] using limit _ hu
  have massLimit (t) (ht : t∈xs) : mass t<2^h := by have := limit t ht;omega
  have passed : collect l (boardEnc (h+1) ys) checks=l.high := by
    change threeEnd l (boardEnc (h+1) xs)=true at ok
    simpa only [threeEnd,beq_iff_eq,sorted_columns hl massLimit] using ok
  intro s hs hit
  let t := sortScalar s
  have ht : t∈ys := List.mem_map.mpr ⟨s,hs,rfl⟩
  have ord (u) (hu : u∈ys) : u.a ≤ u.b ∧ u.b ≤ u.c ∧ u.c ≤ u.d := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu;exact sort_order w
  have facts := three_mem hly ord lim passed t ht
  have sorted := sort_order s
  change t.a≤t.b ∧ t.b≤t.c ∧ t.c≤t.d at sorted
  have strict : sortedStrict t := by
    have A := facts ⟨1,0,0,0⟩ (by decide +kernel)
    have B := facts ⟨1,8,0,0⟩ (by decide +kernel)
    have C := facts ⟨8,64,0,0⟩ (by decide +kernel)
    have D := facts ⟨64,512,0,0⟩ (by decide +kernel)
    norm_num [Rule.Pass,side] at A B C D
    unfold sortedStrict
    omega
  exact scalar_safe t strict (fun r hr => facts r (by simp [checks,hr])) (hit_sorted _ _ hit)

private theorem three_left (n : ℕ) (xs : List Board)
    (safe : ∀ i,∀ s∈stage n (seed xs) i, ¬canEmptyWithin 3 (state s)) :
    ∀ s∈xs,¬canEmptyWithin (n+3) (state s) := by
  intro s hm h
  obtain ⟨w,len,ends⟩ := word_of_hit _ _ h
  let v := normalize w
  have lv : v.length=n+3 := (len_normal _).trans len
  have lt : (v.take n).length=n := by simp [List.length_take,lv]
  have ld : (v.drop n).length=3 := by simp [List.length_drop,lv]
  have en : hasZero (state (run s v)) := by simpa only [v,run_normal] using ends
  have norm := first_allowed (normal_normalize w)
  have hseed : s∈seed xs 0 := by simpa [seed] using hm
  obtain ⟨j,infront⟩ := stage_mem (norm.take n) hseed
  change run s (v.take n)∈stage (v.take n).length (seed xs) j at infront
  rw [lt] at infront
  have e : hasZero (state (run (run s (v.take n)) (v.drop n))) := by
    simpa only [←run_append,List.take_append_drop] using en
  have hit := hit_of_word _ _ e
  rw [ld] at hit
  exact safe _ _ infront hit


private def boundStage (h : ℕ) (g : Edge → List Board) := ∀ i,∀ s∈g i,4*mass s<2^h
private theorem stageLimit (n : ℕ) {h : ℕ} {g : Edge → List Board} (b : boundStage h g) : boundStage h (stage n g) := by
  induction n generalizing g with
  | zero => exact b
  | succ n ih =>
    apply ih
    intro i s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨j,_,hj⟩ := mem_parents.mp ht
    simpa only [child_mass] using b j t hj

def threePruned (b n : ℕ) (p : Block) : Bool :=
  let g := stagePacked b n (seedBlock p)
  Rigid.allSix (fun i => fastEnd (layout b (g i).n) (g i).board)

theorem pruned_sound {h n : ℕ} {xs : List Board} (hb : ∀ s∈xs,4*mass s<2^h)
    (ok : threePruned (h+1) n (pack (h+1) xs)=true) :
    ∀ s∈xs,¬canEmptyWithin (n+3) (state s) := by
  have init : seedBlock (pack (h+1) xs) = fun i => pack (h+1) (seed xs i) := by
    funext i;by_cases e : i=0 <;> simp [seedBlock,seed,e] <;> rfl
  have bounded : boundStage h (seed xs) := by
    intro i s hs
    by_cases e : i=0
    · exact hb _ (by simpa [seed,e] using hs)
    · simp [seed,e] at hs
  have weaker : thinBounded h (seed xs) := fun i s hs => by have := bounded i s hs;omega
  simp only [threePruned,fast_eq_end,init,thinStage_pack n weaker] at ok
  apply three_left
  intro i
  exact end_sound (stageLimit n bounded i) (Rigid.of_allSix ok i)

def threeTable (n : ℕ) (t : Table) : Bool :=
  t.rows.all (fun s => decide (4*mass s<2^t.h)) &&
    let s := boardEnc (t.h+1) t.rows
    s.a==t.boards.a && s.b==t.boards.b && s.c==t.boards.c && s.d==t.boards.d &&
      threePruned (t.h+1) n ⟨t.n,t.boards⟩

theorem three_table_sound (n : ℕ) (t : Table) (good : threeTable n t=true) : Covers (n+3) t.mask := by
  simp only [threeTable,Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨hp,⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,ok⟩⟩ := good
  have he : boardEnc (t.h+1) t.rows=t.boards := by
    cases b : boardEnc (t.h+1) t.rows
    cases e : t.boards
    rw [b,e] at ha hb hc hd; congr
  have num : t.rows.length=t.n := decode_length _ _ _
  rw [← he,← num] at ok
  intro S hs hS
  change (maskWord t.rows).testBit S=true at hs
  rw [maskWord_eq] at hs
  obtain ⟨s,mem,rfl⟩ := (marked_spec _ _).mp hs
  exact pruned_sound (h:=t.h) (xs:=t.rows) (fun u hu => of_decide_eq_true (List.all_eq_true.mp hp u hu))
    ok s mem (hS _ (by simp [state,total,Fin.sum_univ_four,mass]))



theorem threeWindows (n mask h width groups : ℕ) (s : Board)
    (hm : tablesMask (windowTables s h width groups)=mask)
    (ok : ∀ i < groups,threeTable n (windowTable s h width i)=true := by intro i hi; interval_cases i <;> decide +kernel) : Covers (n+3) mask := by
  have all (ts : List Table) (good : ∀ t∈ts,threeTable n t=true) : Covers (n+3) (tablesMask ts) := by
    induction ts with
    | nil => intro v hv;simp [tablesMask] at hv
    | cons t ts ih =>
      apply covers_union
      · exact three_table_sound _ _ (good t (by simp))
      · exact ih fun u h => good u (by simp [h])
  rw [←hm]
  apply all
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact ok i (List.mem_range.mp hi)
def threePacket (steps : ℕ) (p : Strip) (z h w groups : ℕ)
    (ok : ∀ i < groups, threeTable steps (windowTable (p.read (h+1) (w*groups) p.first z) h w i)=true := by intro i hi; interval_cases i <;> decide +kernel) :
    Packet (steps+3) := ⟨_,threeWindows _ _ _ _ _ _ rfl ok⟩


end PouringTails.Three

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Words PouringTails.Cascade
def m7 : ℕ := 0x80000000000000000008000000000800c088808900c88000890d10808c98c0819d85019585cc8100cdcd108cd899cd5cd98d1cdcd5dddd8dcd99dc8cd8dff9cdbddddfdfdddffbfddfffbdf9affffdffdfffffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dfffffffdffffdf7575d53f5df7557757f7757f55f5551d55d5755555555415154454014011001040004005 <<< 829
def m8 : ℕ := 0x100004000010010000000000004000100100000004000000000000004000000410000000000000000000000010400000004000000000000000010000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000008800080000000000000000000000000080080000880000080088080080800000088100800808008108000188100800c1c19800000908898c88889999414418988858cd8dc888dd88c988d8c985c8c88c98d9c488c9dc81cd98c8999c4dc9c89055dcd8c08c5c99dd88c9cc5ddddddddddcddccdd9cddddd4cddddcddddd9ddccd9ddddd8dddddcddddcdd9cdddddddddddcdddcddfddddddddddddddfdd5dfdddd5dddcdddddfddffdfddddddddfddfdcfdd9dddfdfffddffdddfdfffddfffdfddddfddddfdfffdffdfddddfdffdddfdff5fffffdffdfddffdffdfffdffffffffffffddfffdffdfdffffdddfdffddffffffdffdffdfffffffffffffffffffffffffdfffffffffffffdfffffdfddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffd7f7ffffffffffff1f7fd7ff7d57ddfff5fdf77df7fd7f7ddd7ff55555557ff55755555555555d55555d555d55557555fd55d7555557555555555555d5555555555555555555555555555155555545d157555545045555145155440505440501154551010455105443001045041010000005010440151050004104000000000000400000040045 <<< 1749
def m9 : ℕ := 0x200000000000000000000000200000000000000020000000000020000000000000000000002000002000202020002020000020000000000020000020200020000020200000002000002000200020200020200000022220202020000020000020002020202020200000200020000020202000200000200000002202200020200000020202202020002022222220022020202020202220200000202220220020222200200220020200222220202020202222200202220020022220022022022222222220202222222202222222222020222220222322222002222326202322202224222260326624206222101276262227222226663323227321326236302327623232626327653220732233662072722437227163333277663373266763666667623267277375223667373737373666667333627726666267763733273273736762763773776777666773267763773367667755777377377377777373677776727676776777737657776777776777777777767777777777f67777777777773777777677f77777767777f67777f7777777777f76ff77f6f7777767777777d7777777f77f7776776777f7f7f7ff77ff7f77f777f776777ff77f7ff77fff7777777ffff7777f77f7777ff77f77f77fff777f77777f77f77ff7ff7f77777f77ffff6777ff7ff7f77f7777f7f7ff7f7fff77ff7777f77fffffef7ff77f77777f7fff77f7fffff7777f77ff7f7fffffffffffffffffffffff7bffff7f7ffff7ef7fffffffffff7f7fffffffff7ffffffffff7fffffe7f7ff7fffffffffff77fffffffffff7fffffffff7ffff7ff7fffffffffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffeffffdbffbfffdffbefdfeffffbffbdffdfdcdf5dff9fffffdfeddfdffcdbffdffdfcfddfddfff55dddfbcffdfdddc9dffdfdff9ddfdffdbffd75fddfff775ddfdd555f5cddddd5dffdd5d7dd57df5f77d55ddddd54f757df55f5d755555dd555755555dd55d5555f5555d55d5d55d55dd57f5555555555555d555d55555555d5d5555d55d55d555555555555555555d55555555555555555555555555555555555555555557d555555555555555555575555555555555551555555555551555551551555545051155555535551455555111050451515541441405554015451541451405455451410455450055041145511044050551400041455440510015450440000000000040044010400000440000400001000441000001400000400004010400000000000400040000000000000000000000000000000400000000000000000000000004001 <<< 4227
def m10 : ℕ := 0x400000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000010000000000000000000000004000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000400000000000000000000000000100000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000400000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000010400000000000000000000000000000000000000000000000000000000400000000000000000000000000000400000000000000000400000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000010400000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000000000000000000000000004000000000000000000400000000000000000000000000000000000000000000000000000000000000400000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000400000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000004000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000004000000000000000000000100000000000000000000000000000000000000000000000000000000400000000000000000000000000000000004000000000000000000000010000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000100000000000000000000000000000000400000000400000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000100000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000400000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000004000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000100000000000000000000000000000000000000000400000000000000000000000000000000000000004000000000000100000000000000004000000000010000010000000000000000000000000000000000000000000000004000000000000000000000000004000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000400000000000004000000000000000000000000000100000000000000000000000000000000000000000000014000000000000000000000000000000000000000000100000000004000000000000000000010000000000010000000000000000000000000000000100000000000000000000000000000000000100000004000000000000010000000000000400000000000000000000000000000000000000000000004000100000000000004000000000400000000000000000000000000000000000000000000000000000000000000000000000000004000000000010000000000000000000000000000000000000000400004000000000000000000000000000000000000000000400000000000004000000000000000004000000000000000000000400000000000000000000100000000000000000000000000000000000000000400000000000000100000000000000000000000000000000000000000000000000000000000004000400000000000000000000000000000000000000000000000000000000000000000400000000000000000000400000000000000400000000000100000000000400000000000000000000000000000000000000000000100000000000000000400000000000000000000000000000000000000000000000000000000000400000000000000000000000000100000000000004000000000000010000000000000000000000000000000000000000000000100000400000000000000000000000100000000000004000000000000100000000000400000000000000000000000100000000000000400000000004000000000000000000000000000004000000000000100000000000004000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000100000000000004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000004000000000400000000000000000000000000000000000000000000000000000000000000000000000000004000400000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000404000400000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000400000000400000000000000000000004000000000010000000000000000000000000000000000000000000000000000000000000400000000000000000014000000000000100000000000100000000000000000000000000000000000000000000000000000000000004100000000000000000000000000400000000000000000000100000004000000000400000000000000000000000000100000000004004000000000004000000000004000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000100000000004000000000000114000010000000100000004400000000000000000000000000000000000004000000000000000000000400000000004010000000104000000000400100000000000004000000100000000000000000000000000000100000000100000000000400000010100000400000400000100004100000100500004000000000000100000014000000000000000000000000000004000000004004000010400000000004000000010000000000000104000404004000100000000000000000400100000000000000010000000100000500000000500000400000000000000000000000100000000000000100000000000004000000000000110400004000004000000400000000000010004000010004010000000000000100000000000004000000000000100010004000000100000000000414400000100000000010000000000000400000100400000500000000000000004000000004000100100100000414510004400000004000000014000100000004000004400000000000010004100000000010004000000000000000010004000400004100104010410104000000400000100000400100004000000500010104000100000000000100000000410004000000010400004400000110400100100104100404004500014000100004010000004000100010004400104100004100000004010510010400100104000410000010000100510000004004004010000100004410510004100500000010100004500010100000104000110400000500010410510000004010000000500000514100000000000404000010000000100404000000000400410100000000400000000500400010000000400410000000000010000400000000000400404000010000000000000000000004010000110400000010400000110400010510010000400000010100010000010000000400000000000404010010000000400000100400100000400000000000004400010404000000000000004004400014500400400000400000000000400000410000010000500000100110000000000000100010000000500010010010400000000000004010010000000404010004400004000000000004010010100000110000500000000000000510000004000404100100000500000000400400000010000404400010404500000000000400404010010000400000004000404000000000110100000000000110010410010000110400410000110000000404014500100000000010000000010400500400004000000000000410000000010004400000010100000404410010000000400000400010504510510000400000500000000514410100410000004010400000000000410000000010000010404004400000010400000000110510100010010414110400000010510010000010000410400000000014000000014114000000000010000004000404000410100100500410400100004010100000000400404400100010510000000000400004004100100114000004004000104010000410100400510500510504100000010000010000110000104404400110010410010410100514000010010004100010014504100010010000000410100004114110404010400000000000400110000010414010000004404114410400000010410000014014414004400400400410000100404500410400010004100000504414500110400000000010004104504414414414000000000010110010010010400000000000100100510010100010100000404004500500000500000100000004010400410404110010100004000510410410000000500400100100004400000000400500100400104004000410000000104510014010010400010000010514104010100410004010110000100410100000010100110000114110100010010400010010004100110114400000000004014404100004500500404004000504514400000100414004010000104114500004504000410400004414010000404000500010014104004010510000510100404010500104100100110414110000100110404000010004000010114010010004410014014104004114014010100114000110004414500400500510100110504404004100510500100100104400400510510110010400404504100110500104000110104100500500004000004000100410100004504404110500014014510004004010410000110014014014014104110000014010100014510500100104100014000510010500114104514400400414500100504404400004010014010004404514114500010000404110514004500004400500404004504504504114004010410104004000514104114000404000414004010114510514500014514010500110114110000014010000110000104104104014404100110414004400504510000114400410004404500010100010510400410510104514100010404000400400500100114504404104504410014504100014104500110400000414014100010114010110100500104410110510514014110010104500100400114010004400000114004000514100110104400010510004500114100400110510510100410100514514004410404000510004500404500010514004404004504104410510500104400000004504100510110014510010510000110110004510414100400110014110104410500114014004104414104010104014100010000514104010100104014110400514104510110014504004400400504110510004000104104400104114000014400104100110410404500104000510400504100514514400510100414514114410000404400100014014100104014504114410110004110510110114010100014404104010414100514114010410414004100014500510504500410504000010114004514504400114510100410100400014114110000510410004504414504510014010410510514010000114504100004010410114410104000410500010110010110100004004510010100004414100504500004010410104410004400410504114010414100514104404114114000110400110110500000404504100404110014114110510100400000404414410004410010504510400114000500104004414004410104110500410100410004414100410104004014100404500510104510004400014000100510100510514410110004100414414500104110500510004110014014400400100014400114114514504404100014004110000500114500004104400510114410504404510114110110514500410104114010000100404000110414100514414500404404510000400404114400514400114404010510014100414510110114014404100514500100110504010504000110114104110114114500410110404114514114100100504010510114510104004500510100014404514500514104404000110404414110500500104014500410504504514514104510114014014504104014004510100110400114014114104114110114000500114514104104110104510500400510114510104514500110014010100504514114000500014004004400104514514500014404110500414004504504114010114400510514004114514114514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514514554514514514514514514514514514514514554515514514514514554514514514514514514515514514514514515514514554515515514515514514515514514514514554514554515555514515514514514515554514514514514515515515514554554514554514515554554514554554515514514555514554514514554515555514514554514554515514515514554515555515554754514514535554554514514554555515514514515554515554514515514555554514515554555514554554554554515555555517514554555754554515515515555516555515515515515517555514514554535515574515575554555555554516514555515715554557554555554557554755554555515515535515515554554554555514515555574515535515515516515517555555514555554554554715554754515554555754575515575516515555514555555754555555555515555557555517515515555556554517515555555716555555554754555515555715515557555555555557555754575555554555555554575755555755555554555556575517575557555755515556515757535755535555555517555755555756575555515555555557555517555557555555555717555757555555575555555557555557515555575557555555555557555557575557535755555575575755575557575555575555574557557577575557555555515757575555575557575575575755535555577757575555515757555557575555555557555777555557555755575757555755535575577755575757515755555757575557575537575757557557555757555777555757575557775757575557577757575755575757535757575715575575575757555757555755775777575757575557577755575757775757575757555755555777535757555757575757577557575757555557775755577755575757577577575777577775575755575777575757575757777755575757557757775777577755575557555757555757555777775777775757775777777557775777577757575777775775575757777775577777775755575757777757555757555757777757575577775537575777575757775757777777775777777777577777777777557757777777777777577577577777775757777757577777755775757775755777775777577777775757757717777757577777577777775757577757575777777777777755577777777777777577577777777777775777777777577777577757775777777757577777777777775777777557777757777757777777777557777777777777777757575776777777777777777777777777777777575775757737777777577777777777777777777757577777777777777777777777775777577757577777777757777777777777577777777777777757777777777777775757735757777777777777777777777777777777777777777777757777577777777777575777777777777757777777777777777757777777777777777777775777777777775777777777777777777777777777577777577777777777777757777777777777777757777777777757777777777777777777777777777757777777757777777777777777577777777777777777777777777777777757777777777777777777777777775777775777777777777777777777777777777777577777777777777777777777777777777777777777777777777777777777775777775777777777777777777777777777777757577777777777777777777777777777777777577777777777777777777777777777775777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777775777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777577777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777f77777777777777777777777f77f77777777f77777777777777f777777777f7777f77f7f777f77777f77777777f777f77fff777f7777777ff7777777777f7f7f77f7f777f7777ff7f777f7f77f7777ff77f77777f77fff7777f777f77f777f77f77fff7ff7f777777ff7f77777f7ff7f77777ff77ff7777f77fff7777ff7ff77f7f7f7f77fffff7f77f7fff7f77f7f7fff77ff7f7f7f7f7fff7777f77f7ff77ffff7fffff77777ff7f7ff7fff7fff7fff7fff7ff7f7f7f7f7ff7f7f7ff777ffff77f7f7f7f777f7fffff77fff7f7f77ff7f77ff7fff7ff7fff777fff77fffff7ffffff7fffffff7f7f7ffff7f77f7fffff77fffff7f7ff7fff7f7ffffffffffffff7fffff7fffff7fffffffffff7fff7ff7fffffffff7ff77fff7fff7fffff7ffffffff7ffff7fffffffff7fffffffffff7fffffffffffffffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffff7ffffffffffffff7fffffffffffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffff7fffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffdffffffffffffffffffffffffffffffffffffffffffffffdffffdfffffffffdffffffffdffffffdffdffdfffffffdffffdfffdfffffdfdfffffffdffffffffffffffdffdffffdffdffffffffffdffdfffffdfdffdfdfffffffdfffffffffdffdfffffdffdffffddffffdfffffdfffdfffffdfdfdffffffffddffdffffffddfddfdfdfffdfddddfdffffdfdffdddfffffffdffdffdffffddfddfffdffffdffdfffdfdfffffdffddfdddfff7ddfdfddffdffdfdf75dfdffffdddffdfddf7ddfdffd5ddfffddffddffffdfd5ffdfdfdddfdfdf7d5fdddfdffdddfddf5dddf7dfddfd5fdddfd5dddfdd5dddfddddddddfdf7dddfddfdf5d5ddddfdd5fddd5dddddfdffd5dddfdddddd7ddddffd5dfd5fdddd75dd5d57ddfdd5dddddd55fdddf5d5d5d5fdfdfddfddfd55d55dd5d557d5d5d5ddd55d7ddd557d555dfddd55dfddfdd55ddf55f5dd5ddd5dd5555d5555d55555f5d555555d75d555dd55dd557d77577d55d5d555dd75d55dd55d555ddd5ddd555555fd55555575d555555d5555d55d5d5d555dd555555d557d55d55d55557d55555555ddd5555555555555555dd7755555d5555555555dd555555555555d5d5dd5555d555555d5555555d5555555dd5dd555555555555555555555755d55555dd555555d55555555d5555555555d55555d5555555555555d55d5555555d55555555d55555d55555555555555d555755555555d5555555555555555d5555555555555d55d5555555555555555d555555555555555555555555555555d55d555555555555555dd55555555555555555d555555555555555d55555555555555555555555555555555555555555555555555d5555555555555555555555555555555555555555555555555555555555555555555d555555555555555555555555555555555555555555555555555555555555555555545555555555545155545555555155551545115155155545450151555055555111445455045445154145545015454515145010455504554411550505514055041444450011440451101411111015451050040055411040404040411111044415005111151001404450450404101501400400100011100451001400441011000000040040040000040410000105010100100004010000100000100000000001000000000001000000000000400000010000000001000001000000000000000001000001000000100000000000000000000001001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000400000000000010000000000000000000000000000000000000000001 <<< 9267
def pool10 := m10
def pool9 := m9 ||| pool10
def pool8 := m8 ||| pool9
def pool7 := m7 ||| pool8
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open PouringTails.Packed PouringTails.Words PouringTails.Three
private def block10_0 := threePacket 7 ⟨9267,1,230,1895,9,8,12,12⟩ 0x80815e1f0141902b2f809df04b03c0cedcda806046860e40f033b609607821d720e44c10eb82581e0814c1761f040c409f0f8185c0558fc08d9c1f81e0488e36b8702377daa800126585d87c0c24425c3e0475683700023aa16c81819d19e2c9c04b1057c3e027321ae1f053a229307809d384a03c08e949d606047361280f023a50db17811cf84a03c04b9016cfe02744c1b09023f91b5c38304e85b87c04e805aa06087345160f0239c34b07811a980407c042c82ac3e067386b8030239c09a07809c894383c0ce5ca6e14087f81340f0339a40f800204f04d87c0400425c3e027295160a0450309b0f8080004b87c1819827c3e0e71617e1f0838b094078113785d87c08e1c2501e0a7d755101024980ab17809c384a03c087e48272e0c70e4fe0f0138c9b5c3831c21b100c08d785cc3e067064d3030437f27f0781210cebe1c3c00425c3e0c6f451297060850a70f861f087ed5c1021429c3e066e025a090a369277078184285387c04e342601e085fc0b80f042759b5c3831b193783c24d602681e0a6c0ba3150a37b0cf0f861ab93783c58d542401e306fa1165f1934226307879ccd4440450ce422c7e1860a0565f242d6054078619284003c38bec0203e5c5121200f062df0930f9b20584d87eb8acc2bc3eb853e0001f7d11b908ab8d93790783d5895424c5e00 16 16 6
private def block10_1 := threePacket 7 ⟨11407,1,234,1887,4,9,12,12⟩ 0x1220f93e6aa4add98d4e250e4fd80d45f400a12a0f94450a907c89005283e4fb588e2b27e81ca17a43e0b507c95f83c8af0fbca940f26440000f903c0a107c9c860bc8690002741f27da56a0793ee29280d1fe03801e513eb3e0147c615407904119107c9f6b1cc568f9c3e41f26240000fa12c0a507ca0586083f13c62441f682c6b909a3e80e50bc9f284f01e420c2b41f22621421f90fd09107ca0887283ec9f90a24347c20f20a93d70aa03ca8305e83e438c2441f27bc68a07a3f80a003d86c84883e8d440a45f27c07000193eb09107ca5004e83e4a2723a4361ba1520f90bc0a90fd90b61c80042a43141f27b413807937700607d1ec94e81e41bc2741f85e64334394d90a507ca1a04683e4b207d29767640e22fb0b60a907c9ea04c01e8f406f42347a06c207a0900a507d1e604c01e43102841fc0e431a07a4ff0b907c9e714c81e8e782442f879813007a3ce42a75c88e85083e829c2641f476c5b14bc3c90910bc9e3b0e42ad07c2880f47ba13a17a41b0a203d1e294a81e80c82b41f86f613407900509507ca6985c83e4f082900f4a2c15a0f93c129503d1f08208becf080a45f277cc2b0ad37a06a03f1358ac00e4e82712870 16 16 6
private def block10_2 := threePacket 7 ⟨11757,1,230,1815,4,9,12,12⟩ 0x1561861f943b00607c89084983e4e980ac5f487c7060792391970dc85f06783e4abc2ac1f272038d43956789f07ca1601803e4c4c32c1f2878ae50d942b0d307ca0007183e50fcec00321741260f93371692bd0c584d83e447c83c0f287a7400194000b203ca1e8e493e40001ec5729923af4393c40cf0bca0c85801e90ec49c5f28060dc0794350bb07c97805b83e8fd02c80f28721b617a400dfb00121bd83400514829c1f27aa09e2fa02409307cac004b83e50cc2d00f22ca0fe1f95430cb07d09085583e4bc833c1f286202007943e0eb07ca199cbfce45741fc3f283a1ce0f94620a707d21601803e4efcc26872a9310e1fa41e07f0fca0b56d52f030425c1f27200562f942b0a403d21485702e4f141801f224439e07942c02b17c8b185583e4db0b5a8727f60300fb3ea1911fca1357942450936241c28c20562f90ed0a707ca1185201e4fa00703f285a14007948201007c8850df81e90440881f46983d143a2d70bb07c83005383e90900581f483c5560794230c307ca3200003e953031c1f2af71460f941c01607ca1087989ed3427e68742201c60f941f2ae848a0e14c4068d802ac2f483013e0f93ed02b17d20b86783e4fc824c2f0 16 16 6
private def block10_3 := threePacket 7 ⟨12005,1,206,2017,3,8,12,12⟩ 0x802969334ff82e01e9fea2004d40017515a80274e074fe837c3e9ff8000dd0d30c30fa7a216e1f4ff98bef69fd97983d51c8ab0fa73a19e2f50a82ec3e87a86587d2ae0e70faa891561f40942dc3ea1981b97d0d30f71fa1ec1063f4f2813cbe9f796783d35e9f4c3a7da36e1741e02fc3e80005987d3780a71fa1dc1063f40e826c3e98a51de5d0a71d707a7e21661f4d982ec8e99485d87d5468af0fa1cc1063f42f027c3e9f785b03d4020372fa57340b8741b42dc3e9a683f8fd03219b07a7ea59e0f4e4819cbe82e05987d3ec0d70fa7b60865f4be48a32e86405187d2a20d70fa5c134a3f4fa837c3ea9884d87d09c09f0fa7ea338034c6e78f0e9f580f03d5268af0fa19c1063f49a06080e9ee4acd9d3f60ab17a7d23e60f52d81ecfe87c85d87e3d5af9cba7c4334034fb4668069f20a987d32b0b72fa7c42ae27478e89f0e96e5c24013e719a01a7c41be1f50bc15d1e83406987d3e346e89a5601be1f4f6cb1c1e9038418fd29b0e30fa7c83380341e02bc7ea0607f93d2a509609a7b8c3f2b4df40dcbf0570418fd3e21754fc7d807c1f4eeca5496a7006187d3db0ef0f8 16 16 6
private def block10_4 := threePacket 7 ⟨12203,4,258,1989,2,8,11,12⟩ 0x66274390e61521c9c809526516c448728f03c43942d1b22cafe46d1e4ea400072804b778943b31c00ab059d064d7123e521f43a4390bd1121ca050100e50a4c80029ecbef0942903a5ca9a4950e508c5c872850314390ca4223c8520ad0e509cc1a7284c64000a83bd7846108d10e555066872106234393f81421c9cd8851651c0fde5283e53439398016c8a2220dc24fa0528728363645956c94a1ca868a10e4dd0668f2000764195b49121ca2c81d2e5010d08326f6334393f012a5c84288d0e54804c87281e324390af1221c977f51ca57a70f61281e204390fa1421c94e5a2ba4334568f21d0304393a413a4c8a30711e50584e872560594b90ca0fa3ca128c10e4e600e9728be2a01941416a1caea8890e5070c4002710837092dc2b69ca8253d0e50c8748721d81f47941630c00a0089c064e20428b2b351a4794001aa1c8a88810e4348528f281e3243947410a1ca0889c065049a4c027c62e479522b4f848358711e4354528728dea9b294dc1c21c9d881d2e44e04e8728162e43937e1425ca974890e502866870 16 16 6
private def block10_5 := threePacket 7 ⟨12393,7,226,1721,2,8,12,12⟩ 0x18414219a358430867d40f2398bd04c866ced14a39a298588662b616a1988c8f08269a815a59adc4508666747af819eb8448e62da17a199e004c8e6244132598bd05e8669941ca199be870866c4514a19a778b4d862ac13a19aee4548669501ba19afd86e8e6cb513219b0a44a86665c33a19a724f5606980772019f48389e62700f2399fdd05e4675a1323985e8508669881ba19a2f84c8e6bf538a098d88608668f01ea498d60408e69841ca199ea85896630617219a6095106682147f818000349269801ba199e30488e698416c09b188708667605479187484a86697c1ca19a518708669837e0008570588667f812a39a1f8660269781ba19a608a1a6627c14219b6fd1fe069301fa49a2180a0269d420219a068988663ac17a19a5c85c866b9408a5996ca1964697000019a5e8ac8e62b4142199b28708663bc15a198eb85c86696c1e219a5d8aa8669513b381ad285486682812a398de84c866970d3901a5c8748a68c52d921a208588667cc12a598d104e8666e53f191a5b87086696802409a4886c8667c012a2985c858866cb332e799a3673cf4 16 16 6
private def block10_6 := threePacket 7 ⟨12585,8,242,1973,2,10,12,12⟩ 0x8a21fa0627b214a0e28e211a06259744d20281d9074820c41220621e810a0e2c6111a0e223417a0628dc2c20626ed25b1828d88c4032a5540724286418a0e20ba1820e2b6114a0626267693c22c213a062aa53360e282007a1628003a32027ba11a0e269e3560e200014a0622981620e28dc0563725502ba0622ce0fa0e29fa04222296412a0e22c01020e28e761b242ab513206223218a0e287690944222e14a0626d40e20e278f49120285e1820e2b4114a0628820ea12259c310002c153160e22ee0fa0e2b3d13a0628c0cf709294a0aa1621ae1720626821da0628cc3a680269a4792421a61720626223362e225a11a062b426f52025a05b33428c25d2022b981aa0627b21220e221e12a0628da1fa0626842a62e2a9a17a0628d87660628422e61e287c0000e28b23fa0928c05de0b21261120626ba4792428860540c27f344d2025ee1920624f756f2c2c450e20e28600080e277e1521a2b4914206227a11a0e275e63138175b3a320122419a062a0c1e20627d20c2322af113a0e21da13a062bb731e1e22001720627bc15a06290d46f20289c3410828a61a2062a640c2162b9d1120e276a0da0e22c01020e0 16 16 6
private def block10_7 := threePacket 7 ⟨12775,16,123,1937,2,9,12,12⟩ 0x94e00000310434260a354df030d2b9eb1e19c208b1851d81b2508dc86a4214e01008c280e1a91045d033230ad850b461424166bc28634c43c4e6a64058ac98724a140f0cc8c293a2191851c818250a060eb4613131c48429422992050da73a30a124e346141006cc4220c19938551a74210a418e88b156c8d48422843b53851e28bc788a41f09113d812c84293a1fd5842303e2109fe06646145f0a88c2bd91c1084fe4432309fd8e35210830d08c163f4ca44397a76a70a1d0844a14dcbea8c282c1e108519a79a30a0e8704614332621e27b41c1184ec832230a1107c42146708494276447650505838230a030544a11610e4842970077184338312708398644210000e08827c62191846482f230a0687046138c1c68c28595083c51f434210a2c0c80b142f0c48425bc1e108540ed7088ab746c4214270b98628e041d182d8a900784a907042133d1b4842a120d92850dc2a2308d105e4614c20f896293608318532034210963d420f15868d88428001b1184c0067a90a190524616768d08c286a1813051333603ca2987a42146a0949c288e1e10856da37210a2a87e4b131d100840 16 16 6
private def block10_8 := threePacket 7 ⟨12959,32,226,2159,2,9,12,12⟩ 0x1d648e3049cc44ca0a48530cd13400a108276812a2057442d400a2808a8014b502d10263b9233c432834420a15d6a55138012900223e13210514c78c80a0f00c0414600750826f96fd6c43083442087c8148e152f22e9a2c1b12a1054ee68c20a281b984130d1350827f662e30507c204409569db8415599f89e289c04229511c8e6089df06880554b08d102866326105115cce0ca8d02e8c1278b51aa273e69f344fec8a0309ea0528414451790026b01023c50ccd94029f56336110701d718288e0e210414839420aabdfccf15a789d0828733461052d40b44099acd984143c07508277018a284c928ba68882844841506c01ba182d4173c20002e4009d903c84154408518203839e124f3832400a008488c0c7f21d9a1b8734e304f342f400a690d988146626a9e29aa29f24510443410b02c4c841451bbb0026d54a1344c8c00000a2301b0414190751020c21520051d2afe98a138388414539b7182a527796c50446424880985880148e23718220e38e30506c05820b23d2bcf143b10d042b6734e30544ccb6689ed8488c13920790826eb38e30511c1ac7c9e0cd184141b00c080 16 16 6
private def block10_9 := threePacket 7 ⟨13147,32,234,1895,2,9,12,12⟩ 0x2f67461053c56a614a4283c8411c00ad10295e31e104a08f8a7899a05fa0140998f0825a436603536cce6c89c28b88014e4197082bc43d66646c864c60a9c8d9cd14b51bf18213e39200561a6cc606325264d0c6a0c1142baf1520053b16840ca598408c13c118f082a796b70450c873ca0abbcd38411fe44a9a29e217220426c09470a985a2d3142205914278813a1052c670c60a778f39413e99a70826f032a00473468c60a458000313d845a00285a08220452468c608588568413940172b25908113c443c4d40098787c8c08000950017a238200584e75c20a750b18d96650b1002cec1ba0053a455ca05bbd154d091d1cb01a7942e200558852e488981f98416099cf082bee136924e9e63c208aa0608010fc07d1e2d1f34e10550aea678aba8148813c309d08273432e1052a02a460ad609f4914dc29b03297a02e564c64eac02a4686c80158218f202a4440f3c50f41e420adc8128e116f10508295a697345380114b08ac0d98c156813192253f735744db464400a4486c80149e1af082946050102e3e8aa6864f0628011a9087272b371a20058d664c60a6e02688134818d000 16 16 6
private def block10_10 := threePacket 7 ⟨13331,32,296,2007,2,9,12,12⟩ 0xb9e4101053584a84cb67d49cd150c12a022afa329345226610609cdccc0415280ae1a29bf2e0104e24d9278a1da596113050d60824042e83044ac500e08a30fa0c14dfba00029a2180504e0cbd0608c90ba0c0a8c1d59e194845b34455c2b820a64398c1948d06e1822a243c4045d818820a570da8e113e0ae00298c9b406382c6526869480417939b9800822e00c41056302a0a09ae1319214c557b81a9960105e4ea47a8009e0d414d144a07e18213218400593a69060a178430c14c222582280a014204b81106e88000bc040d649fa9a16b60bc10593401870a4498c4f15939202029b034b344fae60020a5f0fc01950f0002d27f14c1344b2cdd020a6d0001694bb6a88528c40de044528c906089e8d20c160b0ca080 16 16 4
private def block10_11 := threePacket 7 ⟨13453,1,194,1973,2,10,12,12⟩ 0x959e0d096ae94060fea0a1d665eae53ae1fea3e1520feb883362fe2bc3ee1fe0e616a0fe9920a63ce77d7ae0fea7a1620fe9980963aea646de10e27a38e1feac21b62fe35234e1fe98666139eabf38e1fe35c36e1fe0ce16a0feca61422bea193c60fe30e19a0fe83c11237e6fb4d42be91f70321e3b436e1fe8ca3960fd69a8170017a83a60fe9f83b62fe7ad3660fe76216a0fe9f62c6a1e6763b60fd6ed48325d76b45d25e71ca3341e0e807223ec013f60feaea07a17e6fa36207e9e639a07e9f015a1fe99f92321e99f6572de9a82462fe79d36e1fe32c36e1fee6c07a17e90c35e10e8ce41125d0f01da07d6b21b62fe7b23d207e7dd3d60fe94407223e2cc1d20feb2c38f21e2a83ee1fe6019b919e9153860fe60c3b627e6ae4880969d832207ed4a58d25ea5542e1fe0003460fe87419217e7905432de85a2ca07d8dd45b21d1900f217e9863760fe35c1620fea2c3d321e2361a20feabf38e1fe6bc9c73de8d940e1fe76a98921e8580da17e6f43460fea3540e1fd9d27b703194a17a23eb1d45d25e99e00021e9d421322eae53860fe11c39207eb7c36e1fe0ec1620be53030a07e8502162fe9620540bc 16 16 6
private def block10_12 := threePacket 7 ⟨13634,5,154,2271,2,9,12,12⟩ 0x91c3ae5dc3bc1445b87aa0d8768969eca0d7d21ce8dd21828823a9683607f4bcbc2a8e93874579aee29a2935b3cf78f748b0673beba850217c9cd0fe83a4511ba770f613906ea2841d41d2241751b9b3ce3877335361b8e60a09a45d3c08fc3b573d3a506e0d9d70ee8de99b99ae990b20066c81c057335cab0ee098102adc3a8fac3b9ca0171072dd27344ea4b54f41cb487f41ba420568f73081df0ee8f32ce4dd5349108bb30c568774d42a494d05785d05a4003b49b9c4ce38774ca9db1ee99365159d1d8334539a90f787748005d32ea0f3b63dc44c72c7b9f28269171d9cbb8ee5f03be1dd3f4a1ea3a738000875ca9eb1eeabb1de5dc0ec4341b8a086c876ad6a96a0dab81026dcaa915a93a3b0d88372cdc88c0e1ba4563dc5dc3043ba3d0839773ee1cf0ee7a865159cb4421c8f8679058f736b9bb1ee7a42325dd79e3d43b89c0708774a907546e6373763dd3be77c3ba3b0269173aba2b1ee6657a349d08411ccf40007683685315d06e58439a0dd1d1acb2396c0ef8774271d70ee8e628225cee68be93a368d68374322d71ee95c65159c7ee6ec7babf860ae6be59dba0c 16 16 6
private def block10_13 := threePacket 7 ⟨13811,8,131,2203,2,10,12,12⟩ 0x8dc4e52e283e412202bdf4850e299a5c961aaa73e50e2c5b0b122273b38d1e26af1f52e16935882019973ed1e28f6179262988ed50829d93cd1e26f421d8f2cb33d50e2ab57202c24ba9ee402bb85662029e208527a29f4122028f738d1e223a3cd1e25364952e224a6d1362b5040d1e19841c804598c189242a0f4f50e29ac0bf102a8a22d742a7b5050e223838d1e2a7d202172990748242aa84af1228c62252e211246d1e283a2410e298427546299060c2c2c1f1311228521b9241977ac206195409d1fa92e09f1015c549a2019802252e28fb3ed1e2bd946d1e26cc0b1221a61000001a082310e26de09522986e1ce01571c40d96203a1192a258d54453297a6a523223e4ad1e279344d1e269c0b53521800b91621640b12229763f526262a4050e2bab4c50e29836f22c27bb49c2428f78b50628521e546274b84d0e20001610e24284c52e27581e546234a3ed1e296e2b9262b7342d1e294740d1e29042258e25343ad1e274a4050e27ea3752e2a3fa2e242bbb3c4082b6249c2428900a720251436d1129662515b277ca04442aec5542c273a74220293f4cd1e2a182510e2a061452728b96fc2421fc3cd1e0 16 16 6
private def block10_14 := threePacket 7 ⟨13991,1,154,1965,2,10,12,12⟩ 0xabd1e3029aa814a25e34809a23eaa53f61fec0b94d4dec798ad25edb13d61fe7f84761febb443925e68f43f21eac1a7351e2ba1520fd1883961fd8098760fea6c09a23e21009a23ebbc3d921e70da4f29e81a3fe0fe26609a23ea1409a23ebdc43f21e65f43f21eb7620e2feb363d921edf95db25e9bc1de2fe2c04161feaa4fdb0aeab20fe42e8a151d25e4f851a27eea015e2ee0003d61fea3b7092ddca343925d97e95e25ed3721d18d2804161fdd7274d21ea9016277e3701ba13e8da09c25eb4a36e27e3b81aa0feac609010eaa811a33e7743ae0fea9c2020fe3a81ce47e32e0a217e08417a13e1943ee23e3f047a27e62e41e0febba07e32ec7754f21e33271b11aaa03fe4feca756b2de31a4361fe9e210237ebd645f25e79d1de2fea9c1ce47d9f14e921d53888725e20e20a11e8e21de2febda4ab25de031210292f07b60fea9835e47ea6600011e1bc1b20fd17a17a07da7c4d88c289809813db734d125d1803f61fe9143be2fe97c54325e3463f61feb1207e32ea9c2020fe7d596b12eb0d67f2de7143b61feeb556925d71588400191615e2ee72e3ba07e8243ae0fe5743de27ec9b18f29e93b8c321c 16 16 6
private def block10_15 := threePacket 7 ⟨14165,3,131,2417,2,10,12,12⟩ 0x9324782168320871367100d134693074e2d6b753f021584150e255c161c15b69163950f680027b126b342953f699643421695d38d1f59c93ce215cea1191f6ca449a3660900b123680c0f937623c49127622276d1f692e2d557610e5772369ab6da396a6c3352767084250f57008ca001c5b40d1f59a800003597211d3c64d349a216a01aa62568406f22d620488d1f61de2590f69261592b68ad4c527692c3451f60fc0e94267fb72225696e56b2b69220d134668b49a546ae03ad1f66281cd69665d78d0f692247821592078c0099960f53e64a63cd1f59d54502558fa1c712691c46d3c55b15222156432e24161567ed0f61fc1712361324fd12660c63a2d69189369167e942d1f64b295c2569161415167bd49c25687d3ed1f68e8189776b613ad1f69cdfc21069121694f60ea5a92767a13ed1f6ac93ed1f68f21271067a53cd1f690e51d4961ae0b123685a4342168b50d53a65c83c50f63d4ab621690a2252f6a958342d6a1b52d1f67883952f61bc22113620a1d113686d3853f68d8087235a27500215dd33ad1f69fc57a295a054e825510846d1f68d64bc2167824852f584a8b20293f5a680f60000b1234 16 16 6
private def block10_16 := threePacket 7 ⟨14337,1,79,2171,2,10,13,12⟩ 0x14011497f3a92ba887b1384b25fd8c458e71e95c07092341692e08f97308c23fdb524811fe8a20be9bf50c012c47721499c43b3464811fe4242f6c174d590a43f5c9ca844bb1d64611fec361bc9d7614a9b1479f608d21fd41905c9eeb693aa16f0ed08a4bf9e8c4f06bc4e018d1fead645612f58c12e4bf8a503da4bda964211fe9a20cc966dfa12b0874c4840a27d02e3c11fe78c08a98336415ccaf8a689c23fd1c417547e9fb2108ff3fe0b8491a100a6a83d4b64011fd71d46624e93d03948fa938402d3d3267cc31e90a10e8cf38ea8ed2f80008823fb53c03403db112b08ff4f705353fb2301ca47d9de4811fda3e33103cd840964bf95a0b823fd12e4211feb3e10ca3edf493d89777a49423fccf85cb2beab4250aaf42f90047fa0fc9823fd24417d47e1d607291f14e1ba4bf5a688c40034805194fe60244312ecc6955887669c8423fd85c2fd56ebb12a395f1d6a310b7a8f05aa4fd31e2d61be6fa23c87f40110a4bfabd4e6443d3c0acc24e9580be9bf564109087a5204aa37d46c3fda2da303ba820ba990047f9924aac43d2362d93fe00e16e92f53b20e8e39824bb053c3880e523d7b74838009b025104b69d80000bb4602592fc 16 16 6
private def block10_17 := threePacket 7 ⟨14505,1,296,2261,2,10,12,12⟩ 0x8693e81fe2001042be6f022849db3447d21d31414047ea176a92de93c4204069d53a81fd8028610051d800c23e2823a81fe91451e2bec9808c13e80c47d65e5ba55427e2803c81fea8c03c43db4948f25d0000742becf73681fd47c869041a36a1795ed273a81fe78c14047d1ef3d321d77e49a2be9d600c23e648b2149d95786d031af21502fe8548dd25ea023ab25eb1031037e6a47052de14810c27da26ef10619e20f032eb263d125da3d40105d9f84c62be50aa3f53e89541d25e8d80382467ea14047e11802038d97e32921d2904481fe9040743bea9444325e3027e80fed960c836e92b3df2be2c41802fe8140a441da1e689041ab36e132e92d2191bda22959001a224405fe6243b121d12985303d74f3d321e95811842eae241721e8583d125d7ad4b525d8f60d449ed7f3e81fd9ddabd07d2881e415e7dc2f02fda0d09e029d293881fea613281feae602432e9fd6793de83a44325e3c36e132ea3e0b41fe6c649a2bea9ee5d4868362e81fea34a3145e99400034ed133294de3c601417dbb14e321dafe0303ad6643950012823e81fda300ad01d59c5392dea9003436eacc32921ebc53500fea0e0444ac 16 16 6
private def block10_18 := threePacket 7 ⟨14661,1,282,2201,2,10,13,12⟩ 0x2fa27492ed58190002662486c3fd5601ee8fea611bb0ff404298c87880029c8fda663761fe39c40392f55607f8ffab6066e43cf0c4d42bea220171c71610fd87f59bc7c243afa2a4f2dd6fc444800d5400009f97f05dc3fc7b43761fdc2d28792ed530cd6cfab507be4bd1ac45125eedb36798f38d892d078af87ec3fd82413a5be4ae25e96f5030f8487af4500293c1e82f61fe85a32b0ff5af0938bfba640a48fadb63b4001a960fd0cf4de0d38df85182c44bb12e88000136800d11f3590fb91fa8d4c5a5bb2c816703172201d0bf60c933d97b8840742fd4383bf21ecd604923f2551464b79ae0a5857dcb803a47d6ec43e800e7b299cf78b38fca3fb36e4cf21da920811bf1420e587f80000c447d5200c25fe7020ad10f6c58ed87f6b0c29a27b04c26244e76225415ecd7930c974910a744fd0f837a41ebc91c707f1f68e7487a72831c5fdbf63b61fea22008136b7121dc006a2010477b3f611b13d33c2ad92f0930208afb2f470cb3a3988710317e82010b74b300609369e8b320f35080f25fe9c91b70ff3d795c4c7aa0a076c8b10087300173d52090f3e8933c875b750e40035002fe6fda6d16e86e95e17689fae5c8f857dbbc14e47c 16 16 6
private def block10_19 := threePacket 7 ⟨14817,1,141,2271,2,10,12,12⟩ 0xb2010737e8bb4a31fead23c421e9ba3fb37e678bfe25e9600d324596f54a2dd76e5612be8ff4a31fd6e092e0019e640821d88c92e001d1e2fb3fda7f0ff04129a4e31fe8ab4631fd13024707d89a16d43e1d44831fdb1d52a25d97e0a3245cf239e001a922bb4bd13f91603d39811b24e9ce9c82dd6d146e21d8d412f45e3305031fe27c1f721ee4e0d74fed754831feccf99e25d7f7a55071a8c33bcbe00023f13da6900809db280a32468d216336da7f6ce07d2c65bb2fda8965f0792400a723ea886fe7c2abe46c25ea3f19f39ea864ab4fda847dc011b5244625d6b853a21dc5a44c21e9a438b37ed4b1af27d849923009abe89425ec55b2451d1301a707d7feadc2de8974de25ea805fb95eab14b265da7f7dc0112b20a723ecc20cb3ad9d600001dac244625e2ec1f727d4bf91607d7583b747e1cc1db47ebdd6c12be95a12747d71a55025d9de40821edd781625d0c38210711c21db47e20c0a723ea4602f1f6a7614f33e1f33c421e5e23c421eaa80c747e79058d2beb2244625ea2765e72d86a91b001d8b18328ed1d4431feb3c0bf32e6e33a31febc96f831e9317c835e3b20a723e0401db47ea6c53b2fc 16 16 6
private def block10_20 := threePacket 7 ⟨14962,1,145,2245,2,10,13,12⟩ 0xbe401493f4c0b1e9a7b560bc257cea855821eae41ca2b4885088c1f5ec0b3843d28046825d0cc0e183ece10edd1fa4a563c43db4a19f2aeef40539b6d1896f8974d90ae64fd05248e25eade0dfb674b31108978b90c3e4bd1301b357eaee0d5926cda06340c78dc87e3fb80801f0498e91b3a3f5812c5897aac814e6dd7f036747da341f110ed308e7c7f9c18bc257d1041c367e16e1939fed0980000f63109a043dc6811343eb3824712f4a30fd49d6b60ea608334648c54edc723f8fed2995d0b74b9014647dd0213748de4f007026ba81834afac7565cb9dc7a1b738e8741778b74c587809fa6d053e8bb5848e9071a1d07b25364603dd03b2c847ef3ae2093800185f38916eb00a4d81f400012e69d4a910899dabd5c603e97a028c8fa5a495ccbac1257225d94625b97f518064d4f8bd0d664fd43a1d747ebe024712f501025c9dace43ae8fb57c6ba029a5925f8fec3e98908768805a883d5801d747efad23412f549109887aaf8a0ea7d8620a323ebdd28b8ff602075d1f5c112600032067cd43e2161bb93ec5724c0006ae94129ab81444225dc3f2f095e8e724b80c4d4c8d443d1c034f3adcea0d8014ac28f0087ae44a8c5bb1a8938084 16 16 6
private def block10_21 := threePacket 7 ⟨15109,1,77,2505,2,10,12,12⟩ 0x9754a31fe9165cd2bd9f175009d51625b8fe9827ca25e2945631fe8cc13f4bd0141b707d9ec0e3276860af455ee1d4cb4be4b28ff37d01829f07d07e15f25edb414743e9b68092beb7786c39d98005403dc3615f47d7e099200129740421d42d99225d85611925e5fdbb03dd9e957003da368982dd75599100112e62f27db3c0c20297aa16f4be27222b2fd9eaa98051ac13fb1fd9e66b807991e40a57d94012504114c56727e45299225d9df00008dbe21a767ea8e36044589e98e00dbce5e31fd5d2b8600145c2fbb1dc3958a2dd0001a74ce82411f3adb4f59c21d8a2f7a51ea0a42621d00826707dd2979c31daac1340599a813b40d65b975109aa944821e83d51e25e8fa25f37e7f64ab27e6eeb9621ea1a1df7d59e0b3e0298864ae21c 16 16 4
private def block10_22 := threePacket 7 ⟨15195,1,174,1623,2,11,12,13⟩ 0x2bd1450df8aac15c37d6c8bd901057ac5bc47d6714a380c584097a25d6c5083810589a8de54e61b2431e75baca5e25d79989f0c79e0454c27d5c0ca500058483645ce7042048875b911da02126f28309f9b2ca144be5a5aa18cf52b29ee21d1dc1c107fa0106bc65e3f251412f5b261cc0416e205b0e39b246d46cd4e2ca4000574c08824e7691e288799881dc47e85bb988f755d8fa007d6760cb0979b1cac4d9e6362948b7a416bba31e6c614f1eb53508960015d7a5e89747b51040fd80f8e50bf93ac8e452d6b52a481244b039c25e892a1107f5a1c19a0417441650ff537f28000135e04308f45307041fd512c3992f9d8c7544fd451c8581f55ae4fa2829312718978748a050be6a18e50bf5592a4a29d4492fb09fa19c4542fd6bbdce81f59e6a5e25e78924b8975aa697a25d60815716f8ea0e9c37d6300fd8245a4637447e40fce98c6471c41c07d2c90dd11f8d3492e25d78ead98b7548837447e6b800008d95eb74621e6bd0c71fb98502ac2be50532c8a65fc67220016bc14d12f5fc472200164311709f5672a8611d2440530cf952df4e6ed0001c107f4b14d2c27e6c3da28b7471eab80015e807b10fa32889625d672aae8875ea02ec27d6b238282a55844044ac 16 16 6
private def block10_23 := threePacket 7 ⟨15327,1,208,2413,2,10,13,12⟩ 0xab014c3c6d52ae941f45b03b05fd4900883ad0a12a90008d30a713bb87870243b15081102d94f2c896ee3012cc876ab04e17ba14c19407d8ef2949b754001789f623d2780032a46b055ddfa21492e88e01908f603127a013f0a71931da4a21c814d540b313f6ce811a0e3078a891fe96739c99756707619fbad892243a95a93907d98600015b5520681b7679c31a27b6c2a1925e16e07c266d541cf810685a2a73bd8d04c125d7012bf90ed4d01088f69b827a05354026478da9f1d080293e156497aaa45d04fa13c17407d95e07627f303100c975974be24bb21440b2bea9c0d2466d4c1b0c0a65ec966cbc4fc5401fd6cc499800d4d09d1e7a94809042a22c3a01fdd4529a96f5d007619fa798a0e5bafe49320015d228f15edd4010c0363d83b0cfd43e29541d294473000f2b113c97a5901b897a2ec3cc07dd602700ff57491007f43702b81fb1dc1902eea440ba25e83405901f63548c03fb50c63107979a237b2ed451d34104f081088fb5380ff031b0223790edbd8ddc0140008011fc4ac57223eb8557a96f36e03113f6a18f0408344c15427e32e25e13ec9995fc8764a8198afafcc92b0017fe02f11ed2d0ddc1768981586fd6580ec45c 16 16 6
private def block10_24 := threePacket 7 ⟨15449,1,135,2509,2,10,13,12⟩ 0xceb1e98008ae0594c7639489435a1a852d27e8dc08aabe82811140f67f837a6fb0fc48c001af823912f36714c17b69d12080229565f849d00005a8becf906748b8150f62f3a0bc95703d83831710f49f02ed2f427034a1fb4e4fe26a61b20f693e82922240147610923fb4be07b031a701b0c7ecdb972097572886043c4741e147d71d2d310ed3715b55f9e38f5a6fa1de99601db4a24c12ed361d180056b130d35a99298d061b8e23912f0ae0244cb5f3134010b4d4eb459dd442c8014d659ab17ba20c9f8cbd4d11ca65de9a042820c62942897b9c44425fd2f41d95ce8112648fed3b9af05765980764fd6c82f13fda6e00000e9281c68f7a89178493af5499c085a621f4c773499258f15d74aec53a19c1252be87815cbced3010f8006c30a7657b4aca3406984d0f897ea30a6101f72d8652abd25049654db0700200e9a60f449fa0501da9fd6fa40e21e8a65b616e8e426100c60b8662c5b524188031a084ab18e86b08f41f474815a47cfb00fd4fd66528f10e952142897a950bb45bb2b655625da56110b4f42b1782c7898cdf04bd42011956d03e11e83e90017acafa28c7a0afb4a473c0012e210abb751887c4bf410887a07b5041a531c 16 16 6
private def block10_25 := threePacket 7 ⟨15573,1,85,2145,2,10,13,13⟩ 0x5cb1778b7800012f33d44899b097581c22f60e142052cf353d29e200113009bc9f580cfc004960617cda7466c27707d259065d5f93ea56225e7a5052d1384600c332d136a78025519a4331fd7b008e80a45bc76295d58f9760875e5e1d429e71a88dc9f57f67f30415ed055d7f97b04a425d51310280457bc0e336e602091e1b580098a02960713a88754144c50017ce9608b75ffa23c0296c90aa56d845422f31e3ac1740af96001fb69d5aaa75c0c420828727e5d4b17897432085e0495ff169f77a1ca11747d3de89c8d757840c925e566059d2f53b29d900113903fcd357f6a360e91eb0c4cff57d87740a95fd08edc792f635241d1f8a7600f40e847b1fe57c47e30b99cc18f43e62f93215357eafbc00551b124dbf953c84f37d584988097522e9762de53b8f4b5757d2c0407d60a92ec7f80e40c332d5f79c6004533c1ff6dd56b09600c54ca2532fd670187087460031327e142051d5f55a027c09155802349f9574b9e25d7d2000017590415747e5cc053d0f554660c2dd7fc93c097954821347d1e6262400541261c54e5b79664af57d0a8a01945f0b2f1388142232fd67496a0a754aa25367e6ce083db357cc96b0111ba0cccff9fea18b64d5e002200f57cc16745c 16 16 6
private def block10_26 := threePacket 7 ⟨15698,1,143,2115,2,11,12,13⟩ 0x5294e601656608aa48d81d0e900a5ad485021d6e7b1308749644322fe7f896b107588f86407d15008e8af56489d00a162a2a709792982c244d62543701060c29821fd1030ba87f438c3d22fe62772bb8d921291c54e0000a48ab5b3204403d62f3b11c7549892c0015699548df452737003d478cfc2bb998c26a47d0e717a81f463023a2be54fa9409758bec5c2dd6640d29b3966afe031d10143503f4fe6c002dd4305d500059e43125ad552acd097462490a27e709247087587301e04159c11298f4b153580616342a40b7588610801d29e35c0b7587f23c0116214e9197586f81407d5e205c8e399663603d174624900058801ea50e3efaa731d595eb9431d745ae50c796b41aa38d1d204d80f45cf1e853961eda280a571911849d5aeae008758401ea33e853a0087f55b13600fd7058e692f8e4e93744914b11e81f56d013627d6da235097522eb922be61c10499792d4a9c25d0fd15681f55fb15832e61b6e9177573e00002d12f14c8939aaa5ac41d0f713e81f53c16605ce1cd07e93f58553900694d6af317b5d68d0e0016192b7b918fe794c2dd41da470004b5685021d5ef0180125de81ea4fe4af07393b43ec4fa07d1a00da8df584a7b40195030c2993418041a07c 16 16 6
private def block10_27 := threePacket 7 ⟨15815,1,186,2245,2,11,12,13⟩ 0x5f7867817595813c3ad579aca89755845ec4cd3f923a8005d0243c2fd4f9a3a8005c6e55641d3f94c982e52b03c49fd5f73d78104bbf0163561b70650cf572856209d5f91a733f97d28ca25d6010758104e8037c2fd7232398005a9f39e9ad1ee09103f562011c4155f623180853b080c28d0ef13101f57dce6c8025a3aca997453933e0494c70490cba0082a447d5fa25881857aa95c27d5f5d6700042d82a427d4d60eb80c47d841c8fd57427e89754023dc2fd571386824480c2c05f55f548200458a01744fd6842db88754f811c5055f339280250bf1e231d62604080a57cc3e270e58e06913f5932d1a2dd6e325b0ab5c262f80295f234d253431443407d0000370d396b12b639e5f11d73279534ef437d5d98298195d3a35c47d61f12b80c57c08708dd5ac03000f432c26437d1814cc00c55dee302bd5ed1c180c54746bc68e4648df0bf511ccf225d1ce4471274fb0ae621d5ee2473174319104005625bd08f7808c61c2fd5ed557800532431c50d4d64ca80053dcaf22dd00e24f03f41a03242be56c1071c757bc0120495859fa8db96a6aa265d1814cc00c561c3ac71e1570d711f4fd532600160d3680b25ed40000c15ea1e711f42e493c0fd8928df0bf872ccc3180 16 16 6
private def block10_28 := threePacket 7 ⟨15925,1,176,2245,2,10,12,12⟩ 0xc3a16b3eee0c2647bdbbe48a029bae0d433d2b043d0699f753965d12219c07dc1a1f48fed2129f62dc2600303dfc667131d4b81670499c038c95dc127c9041b1c08227d8543e700918a1f82fd2279b1095d7557971dc105cf0413f00cc3edaa35e321dead1f82fdc1a7b4041d881c463dc09bc307df251f02ee00007834d7459b107d98e1d478eca93a827db0a21735d2e82b83febe010454d9cb5eb25d82e88b43d18a509141a9818836daa24df049a3e21473db26287031ea15832ddd9f96751d4ff72139eb2422079dc01c3707d2801f82fde1e2cd011b5261a2bdc040000499721e865eeac52d71d0841e407d1681c82fe9901ec9ddc23f7000113608836dbe8607079c741482eea521e06cd9d29b50013645552dd22c40623d7808e1b9ec041ec67ddc25552dde090d443e3d606832dc197ac0419e18ed881a049b3001e912b83fd28a9b30fd9b009e4fec0033482dc3d1171dd00007834db1628335dbfc0b83cde0b4b121d9de29887d66c9a9061bcd2683fd19c8ca0d5b825075ee7d425c84e1f25832debd0bc32a11e821407d13a20060e36a2683fd2139af08d85b4d365ee2e48d4692759b907d706aef31c 16 16 6
private def block10_29 := threePacket 7 ⟨16038,1,115,2291,2,10,13,13⟩ 0x4de98a09758281ad5ae1e30354e3532044323d5f103653d9bb421d71d00008843f56ee19d28d41a1b781059641ad38d66000005755b01594be70786252f562c0bf0fd3b694c99792d062871d4fd280821409843536e601044523562ca1e0315180dc6074fe85da00176d83851f594602812d83f82d4d35806aea0294ef17662b42b41c907d5861648b75b745ba21d53ba0c107981037b8715032828005db62352fd38028281857080a92765f2c78ec35ff20300cd4b203d545970c11133d08603048f55d02d58ad5fc83c4125b1251065d5f986201746d42c537e6010bb5cb51b003801d569a4cd2f4fde4c30017d9845503572e02c01d600af217398641295bd5efac083f5eee12143e5ff1635834f0e5fe21d25698013757fa82804980f84652f409422907d5fe2b526b4fd64c700169dafd0c74b76a0425d54609056f9a4ab4862d56e027812509092043d5fc129c02576c0d942d5f589102757f02399fd7d213100a44c86312ed0bd03fc0f524e2052fe5410c661757d6c8007d5ec04550357e87cc00175495117b588661c2dd5a989564780dc0f942d5f9b0f01f52ea2f241d5f62108124ee42598fe05f0ad4ff52709ff0116e115508794a01c167e59d8cd4df43bc2052fc 16 16 6
private def block10_30 := threePacket 7 ⟨16151,1,237,1723,2,11,13,13⟩ 0x88a169843aea206397f5ffa56c18e87d815e37d91206e00520000dd8bf5cbc738054b3c5a3471d5241174002d320eb2315cd6749048ba14c9233e749068d3db0032d10b74ccc24b17eab1933c05161592e131a93c4bc02a5afaaa698eb0c13480015998dec57ade9000047471c1eb17ecc503b804180b8aad87aed9336097615e0ff27ea9793200497260f1082ae091cd0015cc8b9c683250c89e27d6e407686ba66a278097549845a000be1c446a9d6ae95e82bb21e4af0f7616445a020bb7933839d72e25d0062e600d59979a441af14eb97d36606935f050ccbae5a07d00c46681ab32eb6ac36a03166093f0cbad791f3804573c09721eb4e00880415ff0719462c5222d0005986cb028ea8cd33c09d349025c67ca52145a7f5862945068a64135434d74294584bab8c2750b75cc6a9607eb72a438a5e68f14605bb2090ed0d753ca27820eb0440d405972b0e75472b125a6812446003b1a6b4703b80312f4098c93ae483a702456881bb47eb908de80d1221017c65a40a2cf85c54e0ac12debaac2b4031729076d0fae475ec01f5f3e24b1beb7d88ac02934e13a85bae7a0280165ca05534e33e944f041d1e50e6c1fac282750b75c9031c000b35841e8fd721b0580fb09721589f4cc8997054a6c83324ec 16 16 6
private def block10_31 := threePacket 7 ⟨16253,1,79,2267,2,10,13,13⟩ 0x63823bc0461ae2e957e49e2add0f575e66621d3409b2bc5841c10d37d70798f0c75beec522de63718c61750625c015d62405651359307cc0a956112a89740dc25d07d781123dce5e705da25d5df0bc4a3567260229d59e96f19758cd12803173e0d0a30439c26d0fd67b15ccaf53f4a530011fa0944bb5dd06ca2dd4400f2b5260b026f0411320bd547573a19003d5e407856358ca3c500163309558f46a81950fd3f5aded155df81f60311c00954bf5690a5802946c09260b87c87e95bd69e827847541421947d63420e01062c61d96cd453a8383755361e165d62a05f80c54c8b035bd81f80001758c0363d865e796699756e264c25d59e0424eb58bccd0001147146577589467a0e96398ba4bf557c2620091f022351f587204409d47b91d95f9c8a35841d56290a0d753681a152d62f09f80a543c2118ed7219a208755765214fd81d81a02d5f1e1914ed6298f900758583b9f6d5ed8968075b2a64b33d0a110a43f57685b62dd6261c181e527c2c99fd5a502e00d62ce2292fe5b4042545582006403d62a0b766b89981c128d629a06047584e7913fd6259e4c0a55e415d57d62e1d381e57f81b537e26e08651f52c048c2bd62809365b800017948d1632918b256ce2292fc 16 16 6
private def block10_32 := threePacket 7 ⟨16359,1,261,2425,2,11,12,12⟩ 0x9604fe0389ad03b8df6b047540623100be43d10e7ab07edf5135ab3ac9971457bb12c842dda1a3aa1b6d472450286d0056cc1b7bb87407d19420317f4eec1215946f075c0fb7cc3ae7be72934b34e84f25909744b82bc67d4502b66edbd7811024d07a72197849826c79b7720b60711b192c58adee056010674e23173b6fa7981adece4b22f75f0197abf65ca7401e2f113ae2ad964464024fc28d18bf41c80bc47ae9d4d291df22452000d5400e8cf448887c0fbbf229669dccc1aa018f2a23da7756666c00fa3c04663fdbd9313000d3893010772195284bb7b4bae94ed522231fe8000d381f6bb886c51b79cd440794561fc3ac89f0df83f7a845cc5fd6845fc4ddbc100001eacb29da97689a6a008352406e2b59f03d511e8a80aa8c16e903680623ea9a3020 17 16 4
private def block10_33 := threePacket 7 ⟨16431,1,109,2481,2,12,12,13⟩ 0x4008f89fa0e848307f58ac5fe5d6aed47c80712270fd88fa615a5609757ec41e27e9e993cc0015ea2ea169a11c2af01f53c192018eb68909423d645c60073a72e5f602a535c41a4a2af426e001103116188ba17a1df03f57643de15f2121bec7bd5c0d6101d232c2e31279166b7838eaeec8d813d4d723590fa988a5200053beaf832eb46579029d39f29f0602bc274601e57989d645eaf0720007d07908b89fc2266cb0bf42803ee07e9c6e77d2b95380f78062db4c760f943bc4be05e8720b2c57d3cd5260052bc821b1e35195160068b028b8862d3c63710092a1c16f159578249801e9b7ae8a59d6050be006307d0ef0df51009f802cac787cc36d5df43e8092e201971d74f30c6215e9a92b5055d5d90f800e270a9de0f751f14b0042a3ad904afa00007786fa82a27e0285f1259617f2f0178c5fd5d64b601d2919ed824f5794818014ac803fc3ad5ec800009abbe74c40e940824e29e9c556e805d67507f88fc32a81e4e05a4abc412e8980e2c47d3c7a780002b600e70d35c7ebd818ea738dbc7be567c60073abb9a2301c4db76822deaeda69401962026d8f7ab8c0db0105b8247617f297978865d5d62ea00f2c1e14717f57644de014925a9a44bd4a312d06ba2020eb0eb5775050020aed11ecacc 17 16 6
private def block10_34 := threePacket 7 ⟨16536,1,119,2245,2,12,13,13⟩ 0x82a89842fd5d4898c0316720d3469d61e813004921a9f5c49262a070436d46aa94807d6711104cdd46331b00014c00b506ad74e9a0821d575a84ca61114a4cc0a17381090f49246a8f815d641145057d54413c800950e87c447d13110e41fd1092956a3564b8b340311170a4481d19608042fd24b04a45ed76b181800166e2ae14515dc92402bd77514b865e1f708c42fd451a4f46d166d07b467d66684c00495708a843fd6c481d811d21c0c443fd66d26dc0115b007a47ad666b21807d07a047437d5f58a1835d6608bc43fd12f0fe41fd57706e482e797af585dd592937829d6728d0467d59629900a9558cb2d1e566207980b97f689842fd68715100e943f29a05bd1b203d417d4bd0ea4d5d3cc293006100002c434d54b109011d63704744fd662858004161bb1f1c6d63181680cd6a704f433d86d093c04196c837447d138a8e003d4f11650bae80c83b443d49017ec2bd21626a849d662aff402966613046ad634800013d25a02c434e5f204344fd7389a9021d5bb0cc494d46999280b92e005f453d643228010967d043433e66407448b55cb99e031d40b9760aad6e4137829d52288042fd103063407d23c0b046fd65d0910089194111455d77194c81ad6b6160c9d158e292004127a07f48cd07d08f407d45a8b8457d45618e0008 17 16 6
private def block10_35 := threePacket 7 ⟨16638,1,172,1723,2,12,13,13⟩ 0x84514c471d1cb022023d78807f069d57528ec0012940ab057d00007f02fd7cc040057d829318c04165306f074d2b208a007d863856037d6d70c8407169b028032d77f88a409d59e17d0b3e8c184c04bd1f40f9823d27004a043d8bf882c09d78515206cd5eda93404192b8a302fd89728d802971505e033d769b15c07d32c0eb0e5e7f913e465d9c3899409d16a03e043d5c428c801d7830ab09fd77aa13006176c04e045d77a810411d27fa1d03fd77b88f409d6d214c471d7c40a5c09d15e06f047d6f48ae441d2e501f034d8e5a8bc02950528d6b6d71d979c21d08306f047d58e2b2407989d89306fd775b18c07d7801b6c9f27998a8c62d4b3a8c411d246a7d4589702a90803177f096080d51d1ab425d28605002bd5b428840b174103d03cd773b0c407d6d21010d5e4d6b4a85bd67e969429d2b907f02fd659a8bc00177d0f7cba5775adf40ad2d401f034d7ef800004974d036047d1fc074007d5000a14c1d77848c005969d14ac2dd772852408d62a062051d4fe993421d77b0f8087d775084c0896a187302fe11c043066d573a88407d77a0e2087e945836033d28ba67c2e116a09f03fd775891002930c8ad8ad960d133c04973388f067d8a0172425d63c968c65d76b97480497781e706cd7772624011741050037d68b28a4094 17 16 6
private def block10_36 := threePacket 7 ⟨16740,1,104,2259,2,11,13,13⟩ 0x6861ff4152d1a22023f50aeb1903eaddc68037d5adaa380825d450e95060b252912eb5204c8a6d67c2364092cfd3810cf5d2a55f2a692384e02fd53898b40f24ce2c824f5c5c00f03e947d97a43e2b6038071ad1a02581359802e45eec3cca1c0295a38a811fa33e56481e519828c3ff3448f32e5968507cc0b2a7d3419cb6198511014becc36833d62888c427ad101e41c358cca9b068899845034d1ab8fa443a4b765ccff94de6a039eb40d97e07d81589c05fab7c171804452c1502369c915861616340770cfcbb365b9a7596413d02cb14890033d61baa2c062e1c22b49458a429504e800016032d6848cb00e2cb207a0df516657b0aeacf21a693d7bf943c002ca73149a15434a85074821cd3a4bd18f2a2c092af521943655cca7904294e4bce71d46e2a1400241f1d812f59ef17504eafcc5009fd49629b4212c3f0a60cf5342a2d2aeb28038839d8978994052bba4ceaf359eec8103eb75d96255e71b03b089aeed348887549225756cb91821a05910808008fae3b3098a7577c0ea28ec15c18404167f2d47aa2cf369781f521238120eb3dc9ea04512b02c065ace313184f5e662b04feb40913604965f08b073ad1a000056583260932eb3b0fee0a957d1300c9aa075308575654146236b3d13be010 17 16 6
private def block10_37 := threePacket 7 ⟨16841,1,187,2145,2,12,13,13⟩ 0x6d70858a85674178c2bd45c8cac58955c17400b970b1a804e26d60c94a6d6cca3080dd25d03e467d1f593a821d6c6040433d15a056413d5250d74d7d6d22098041000032433d098081412d89903e454d6cd1ee80a961822145dd2d2a8f009d71501f436d60d0cd40c960a082445d647976015d6ed07949ae717998065d6b2b1d007d90685b460d5c629280016d209b46fd5ca98b025d65f03e44fd62ca91c10988014f841d00b12b40fd44d2f425de66287f46fd6aa090835d705030437d6a1000003d8960b447ad4189b1821d653068452d1d211e80695b22aac8814c798580b95c307d498d19d11e8001603a4dc4bd6ce80940b95d685d465d65284bc0415e6257473d6be22d80496db0a5062d7090a3003174689f43fd7dc9ae82dd63f93a898d88e04f004963807a431d7489a8839d39f19f055d71a24780e96cc1534d5d57f157c2bd1ca06cc53562613e808124109f457d0bc97704c16cb47b098d4c828e80498da89342fd5b18f801ad699040445d74408200314a2236489d468ab2807d68709043be2b7b2fc5bd68c03140495b9083487d7ca976c00165703b842112e0ff40fd4a795b871d67413e00a16c833547ad659872813d0c608b467e6fa13a865d6bcb13807d6c707e49cd6c1044801929a052437d75097a829d7b594484cc 17 16 6
private def block10_38 := threePacket 7 ⟨16942,1,79,2427,2,12,13,13⟩ 0x6358c0062d380347c09565a23c88754682ac81090e20f4451d630988854d686036434d5ebab300317d30a949cd517919809d257086447d61e8b9035d8fe0d843a162c000005d47206f46fd6922b080318a59d2039d0d50bb407d25f08846dd86181900b55551224b4d651b33007d5a6948c8c107794dc119767b91051d606a09c1195e04d709ed76515180411e60c244bd5f30ab835d5018ba457e6551a3534d73318b815d56c171c9c973514e804162f0afc4d5649b41007d6540e34b6d79914e004d13c11243fd437aac805d5949b2889d55d00101092d7204dbdd63a09e80d140f22443fd68308380316579a9833d06e0c281c9000217912175e118807124a21c4a095e895a0aad1e50ae46cd4d9ab0000165111f504d09f05f40fd65a036434d74610e007149d04d447d6c400101096500c30cdd8320ac004149ea4a87cd6728ab835d6fe8d6041d78511b80116a108d477d09d03b417d23103f442d64e827811d188a4b4df14589c4021d64e4bdcadd67111f404921707f451d62f41880f1099052c5456432bd80610d7ab4ebc9627b4a807d1930f645bd60c81680455e905a466d0c004643cd64c1bd89a564208080717171e0872d4f215908d136e24c087e64b137cae50e028d4095135080469d63019d40d120c086447d59d991c0a0 17 16 6
private def block10_39 := threePacket 7 ⟨17041,13,149,2489,2,12,12,13⟩ 0x16105f863cb981c71cf50ced88116a73877c5cd62508d00026ffc891635104dd8044b2599fc9dd61654700022363330b3590ad14046b664fcc64d64744a0032c9484638d5913a90026b2446ec66d7412170082af818f14342f432e086b24884c86d6394510032d4933b35b55048d2106a91a46846d54e50c826258c66f31f43b013e10680b084c64d63240600f2c218560d5470c604084b23982d70e2230e9889a1d612308f45a03e634eaca8a280614261c3909a94162007b5b651ec2bab5c994822d0d31098c9a1fa8ca0305915a40462c1689c40116516630e5aa7f5e609b46ec22a23aa651af004964430593da1301ef01358eccac37f0e307dc60d0bd4cf816aa99cc4b3444bd4b4020ae1cae85fd563a03065a7df85e2ab44f3582014a14479c93d62282581121e444714b5b00000034b8f1bc079d000073841ac8240643e88481fe26684c827c20d1b30838b1b0b2077004590079653eba459582ad7909098c9ac7f75f012476419e22eb1d2af804945713991db13407a006464c5861e69c56a1804d17106f861a852a8e00c53f842e4e685c0a1c28d178171879b09a4ea09b53f04b63beb1999e80c164e0828b4cfb41ca17257f84d01968c283bc4cd63957c00327bca374af4f4cc0403ca51528c3cc 17 16 6
private def block10_40 := threePacket 7 ⟨17142,11,101,2249,2,11,13,13⟩ 0x6d5194ee6ab6c59d03249dc18720aaadcc185254eaab1caab1f01540125b8a2f35ea89e84fe05577096c5342d955098104ba80ff232c0655500d56d32d94e64dbf49c1c1561447614aacc0e407a56cf24500427e41d9ad55b32d5002aaaccca06356c8326c172a9c1a99695adad0202aa5887b6f456010a980d24aa52d9cd5a0ac0011a90985de5f552d99040a2bb019f9e5596050611ab2b81e63855662b08082e4c0c919e5b10852070aa1d6b4b75492949826abb00ab965447023f0aaaf145e649552e18c00a20003b56bc5b22d6402ab53839e4f5913085000288a68527e5558ad802eb0ba39c8365da0d84a3a6424500205cac22f24abea15900011630d6d8ead8a2a881e5076d082aab53c1100f51650c4c7aad8914201d4edc5c3662a55958403989eb4e09eabaf2f609d5d3a0ee264b62e17000d1ab942e372d29674015583411f232a4a8cb80c16ea14f0aaae2d26d18d5c741eb33ab6619800210fb1c7cceae0914201d607a1cf32b23c0876cf568903640ea4de0c5941613826603a85d01c636575b9cf856ad4e1662d25f7453c00c8a39596589649898866aa4a39f1d19b1861b41ac134ddc2f57a592b4e72d8200001559fe61e29a8f005f6085515180d7eaae62ae00857a68ee4c289c05ce054 17 16 6
private def block10_41 := threePacket 7 ⟨17242,1,103,2186,2,12,13,13⟩ 0x5580ec44bd1c585740fd5e08ca491d20594bc2bd4c2a6c051d6bf9d642215d4874456d1fe11bc001639cb189ed6fb85081dd4e991dc60d77cab840718e804d45fd0ca89d40fd46eaf7292d68f951002982a91c8a1515ea6a41fd852075835570028f001170199b53cd8430d600dd2cf880447d49399500a98c2092475d47615f015d72609848fd6ee80181311408bb454d2df85541fd7f01a9871d9218a202c95b99374add6ca1e0021d9fc0b446fd6ff35580717c48bcc9716f7a1580a9274a2b523d8e8041c05981019a44fd6f88b3035d80fb1b061d3ed2c5c1614e9af4509d25787541fd737241c43d60198dc2bd2e188944fd0001cf825d69c89347ce92784e456d6ff801c09927bab106296f782a00616fb9b58b2d6f482340a1882912036d5fc898035d54385f461d8342ab80fd55290e4d3d7fc11ac0714332c1863d10a971427d54e0cc46fd753800013935f8c24c6d48814a815122a870c7863ca2d2c8b109a896412d83a89d4abd5e194e00016ec098471d6b7093850d29c851457d6f0a1180a96f795850bd652aafc1095c9a6c051d26f2b540e165636b47b1163a3040fd6f69ea1219717183825d22d84344fd6661e0831d68b13545b95c82b5000173789b48fd6ef04d80951e5aa0851d6f1053005d51d85344fd13685d413c 17 16 6
private def block10_42 := threePacket 7 ⟨17340,1,151,2505,1,11,12,13⟩ 0x7c026f18ba68a2a85bd9d483acce90352502d0000ae933bc518e053c7cb1923ff13627e039674288ba58c288341fd02c884a1618f92b0098262c91c7aec74480fd8bc4e29fe1ee69605163b0840f5863997c57c7c419a4fecc740602b67225eb57864865427dd8c57062e891ac00010ab2208dfa6bab501fd9c49fadd6b3827c0495b5b7613bafbcb486bc7a7a0497ab7a6400694984eebafa8b57f057d6b237269e89662f08d58608695fc49400010d4744aaa8eb4d36703977a92899fc6d42082ac1f831258ec12ab60213cbad4e2cbcd08d027dcc69f4996b574e814f0c009395db334f541554d6afee8ab904f202560a0a699790420a823d7dc20a5fecca86605566c136a23b88c07819c6aa9985bed0011a08d43e994b27b0ee29043d9ad3daf3f07b0b90314e69c617eb1b48c06bd8584a267e6a6ab002d66a665af7a97de004bd470d0489eb0638c0591b32b890fb2f230821565442289ec5c1000215b611698f8e10b047fd5b6a1c98ecca8b80252aeb6e58fa0598441fc3141e254f08223c02559e06e93fbbbd7d063d89c5a2b9eba428c0490a80e4a43afd53a053c2783f271e3620ab01f480bfbbcab7fd8985bc6c06a23fee0c64010e 17 16 6
private def block10_43 := threePacket 7 ⟨17436,1,121,2889,2,12,13,12⟩ 0x90c4d30ec2ffe4950ae692a8c6644db694880ddcf506f875d4f8d3237e4ee15980b6dbf178cf5db782230082d964c34ae6edc4400c697a0b7c4bdb785bd00631f139429d6dc59d003e96f0734715b52000030245810b10f6db44f404ef7110bcd9daa229f0bdb69e32e23b6d4c5e01ae90008bc69eb782c794db6dad1e01f447832e2c6dba4ba80211d409d88fb6d28e00276dd865654edb61580071fb00a58abb60a0740476dd836e446dba47c0001b7423ba5ca0c033301f7238a7c556ac8ab94089bb50eb8d3b0ec45a0975eb8c1e586c872b900016b8695140357c14008259285562f6dba32a0029b701c999bb8967700c77af436e2c6bf294d4059b144c0897a0005a10af41f95ed68eaa72b3407decd0eb8d3ab484b93c86dc4a3c488d3f92f0011b6c32d168b6c2da801f5b7484e69e97709e0148 17 16 4
private def block10_44 := threePacket 7 ⟨17502,1,129,2519,1,12,13,13⟩ 0x20510dc57ed124de0005a2494687aa8bcdb012f682046c56e87e2af01244c09f59d0acf44940c768825f24e708c0c80234398109169aaa463c1af771093889ad0441900f613e28725386c01a60bf5c2040c4fec5829c01b662e18313fb08ca0410f31a166cdaee38014015d8c49c031f85682360ff85387bc6ded0212600c5a142c933d8f3863c27993b05c464f05816113a55a04181a1863863603f370169d5aecf304900f4e6494c2438660f6613f66e22110221b34d08145a050b55aac00d53007f1e805ec4ee88b29b0bdd080d363af832842603f447101c8fe25658100645746d3113b39ce083e776d9bd089ec6e2a70125a0467f357b18958807552890b857ea4c32b0e543dc0e313f8bb57c005b4e40adcbfe00024480cc95e8c3276b53c0d808f6d5173871f0e414c8084f8cc40a13b09064c20f6018a70bcacea46e8094a1090d174891134c1710f8aa2931ecc000000cd5ca5f01979bcd51816f476a0c095f1a006800559f46495e181c031607f088a518fbad8e2a70304458905147adbcdfc12f4893068f968d056c01548c863a3ebb9e048c1af575a17c3fed5007d00854fc36f277a21cc682a76a18b5c4bec581fb04e45401cf1a784c82a607f67a1be137705612e005576a8dd2f884984660ce 17 16 6
private def block10_45 := threePacket 7 ⟨17598,2,109,2532,1,12,13,13⟩ 0x13a8854562e65250013d96830e308a054fc8dcf6a6207071a1a04fe0004fd28662ff85b448e09d691a6bd2ca2bf59000dc44217710e8495314203150944c5dae2504100eda423993f9b7c8c7c0491999771916c6b43a059c7d6c585659c50ab00610f32c96dbeb91141004d88a147132b47a5681c56f90a2c47ad095f001dda3b1702ceab845f020d4e709ec67aa0560f02bdaac46c284b85c00008738b16613b6b6c2b7013c3562c3116b9a0d481ad5d9865c5bad326d3811d3ccc83331871438e0dd5ff84cc5ea9ea38580edc7062e1c6b73cd6818d51392ecbbad1169d007c91a1d3132acd0a7032d48814f063ab3817c0835a2b2303f0a1615e00b91ad88e0666a882a8812d3c423d237b3f9d0007d4d5c168d9ac5f18700ad46c2631e6a52ca7607d00025aa147121023811da2258657981046761bd52191b0a12800343814ca161c3196bacd8a808f43790ccbcabb7579026de1c24b1beab0067420d5fe0f205daa2121b1b7da1a7d2438b570db416d27f86c4642cf96c901bd79437b19e91955d80b54798eacdfad02223005d4842ed25b834c2be0fd5c30920496f2814f010474a2c33028c0d5cc06778a8aec6faeb724680dc41214f116b4498a407d7550cecbbad0f57c017c1ae98a146ba28cc414c 17 16 6
private def block10_46 := threePacket 7 ⟨17694,11,77,2305,1,12,13,13⟩ 0x1fa096866aaae5920305c505ef53aa84171c0551908ac0b0ef9a02400e633a20319dc590ab00fb6934bc9376cfa09f036db4c97e1c1b89590409173d053c4d6ef20490045c483eb3a58b9820e0ab05c086c456cd52d280f579eabf54c8998c560eb4f543f90b6e1403f00f618a1c7155c734d1c19b47a1340966e1640000a56403452f589e895606b1c6078c636ebc036014618e99c19b8bc828e0eb70f23dd04660c59b00d4f924db3458f9845616b242080c676be859501e5d185372a5bf94f9c17b25b077c6d738a06800357a812f131b83cefc11b46933e672ad5605400d596c4201558710a6e0b35b88b146dae0a4430105c312953f38ad833e06b22a0bac55697c3550124ee4b6a141800049e06b5b28c68bff08758e02e5c40167195af7c4f419b22a0bac556db608500d5e1451e2c7b8127340492c4b633416de300000cd9a016b191b87001c0715ef8ba0aa641b18381259568a62ad8b3820e0ab3daaec8476dfd58e809554afc9492b4f09e431b12307c456ed1e2b600053bc32426fa78cd3c3836730c6c8d672e373046cbd82231a1abcd6740bb11a0c2c556a503af01247409be9d68f595c00716f985205cee0b14181d5906302181cd3c0680437051445242e0802901849a4ab25b5b1fc8c019a 17 16 6
private def block10_47 := threePacket 7 ⟨17790,11,83,1815,1,12,13,13⟩ 0x4dbb698f6efe825a01c606454c2efab7d66809b400056445712a2aa0da55ec6ba1bd907031206b35c32c28e6cf73a080a5a1ada42b1b8c86a828d2e005a4596d2b38900a45c49969bdac357100957b78774636b382bf00d621e4ec2bfbc2164407137b3248e925cc2e3852e45026c25ea7b969c0c18c187f46a711f000014605457936d9310dbc07578a087482702224b0054b982e51d5c44409c07b61a2c74fa76181520015eb41b1159b2ccd069e18fc0f2c74b036070008604c821746800031209b36d33d4c76ddd5a58075a64249135af5cc2809b5329590a8701437f01254c466022dc9a8d1019b76006844a704d00e02a6044399381c71c0540a31040b94a06e7b1b20084de81fd19d93b09f208b9e19374abac1859901c6a6a18f1acb2f84901454ec9494afafe200a0265f2536a3f9c28cbac37b7e204484bafd210200045502e5155b80167802b7c0c2c9afaed00b200660e621d1adb7ac7466c57b808e45d6f860a300660343fd3bdb35cd44123b040d508c709017101f4c182e51559458bea06b4681bd555735e15302455aa5c4283bec4efc15b572a72679300a66700d602c54436a9170a160bf54cb75d53b1d225500f60ded9417dc001bc806580a2df64170049d301246282e5155b34cdac18a 17 16 6
private def block10_48 := threePacket 7 ⟨17886,11,89,2649,1,12,13,13⟩ 0x5a5046c4a67535b2007523c5c13e7be3967c09b10a0bfc5568925530555ac67c224da7e49301fb652b4b89b6cda3fb00a5caa2171ad85685be16b64d99f87462985b0805da1901056987b81f60ab22c06c876aab656c0f45e4c60863baf0c57c0cb685134d3f6d146c700a42c01f7179b388030085689066c5a71625a681acf60bccb31b3d91200556d1058c556df44580225f9a2b31b9ab0011811568339992eec740bc0095116528198af9c5b419b55fc6e100684535e8135a08ef128a83e830606b5900d9094a1da26c0035054901125bd956d406b3473e0b7a6aa21640064e804bc414a174cec13b64308cc616c2a5d60464df82cb2d5b0749b414b6cea11c3d6c1c08802452442af2759e9565a0cd0c92c4e852d0a34b80f5670143165ac18c7c119632875c636cc612200958892a85018d0167806b69e2510706c9601a02d518059a23a898d66c08b6354899566ca61d800059922ef0f5bd70ddc19b18407dc676d7318607ed35534d343b3b5aac02b45a3690836ce8a3301159d69470f5b3fc00008b68d8f81026c5822d0544000143135b1acf3011b1d208dc6f6bae0820034f50a5c541bb7ce9415b4e108887faf802d204ed14a4c619db3ac5480b350fbac20de2cf31000056ea2af195aebc6181fa 17 16 6
private def block10_49 := threePacket 7 ⟨17982,17,109,2471,1,11,13,13⟩ 0x2938a2cd7dbad3a2029515172dd3d92c61809d818ad496bdb5e49a0b70a51c5a0b55e6b340af3641b8f83dfb84aa0196738d516f5cc47c80e56ecb6c0cbcb8cb620296ef12fe03d72c66064955c0a28b45a7a5ba12f35c1c853e5b8ecae05f663d115eadb993d403d47e257939d9b6a001ff6a1033c92d2d8bff01d42b1aa558d5666a036f8c4059ca1dbb28360312c7077cbfc5380e709f6ec2197aa5b8d2ce0496e8045ca8e3a67721cf596067c97db3016a0016eb411a2e558c48c10f5e092c129db122fc18f7cd8c35815b7ecfa05f5f39635fe510cb4203567d93f960da181282694a4a7b8dcdbce7f801d497c117e1400025705f37f36a1bfdac85720b92938a2cd7dd048740b56e81df7b5568e69d4c9320a8d0eb5e2a6da18f1ec94f8f8e43c04003d6e7267ff7434013710f1440a0cf3dfb871210f43f870cc3dd2e1a011f6e64526a9d9d80060412318a8cfbc4245335ef235120e41db752aa0415fd520221d2706cc05959c96b8cc608469a0395058d3d6a5c3a0400836e423beb6cb26279085813b6893659e00da1dd6070d1974d8342b20296e3136d69d9620100977681055295106b49019447878ccbe44e4d230f233186d8fd964000007782ae0caf5b2229018e 17 16 6
private def block10_50 := threePacket 7 ⟨18078,19,119,2641,1,12,13,13⟩ 0x6339980617168097057536832d34fba64e5814b46606e461658234602d5b3ea162d1ae981140e53f72dc6eb2ff4371042c81c339145923c5e418b65909489cad4666c00c465a52347aa4f568a0616c490c4636d4000002a5490db82cab8140420616a910bcdc64c45b601150ba1f91a5a500d4045136015e46561d43030095aa0ae97d184f022a0db6ae9760d5f0c611f098d9b818d1b1b4e11d00615acc48df9e9195a500c471e2cd31a87356b008b68105846666285b000347269425bd910567807f1850924a46f2325a82955482a62d8b13c99a1c56a51fa20f60003b100e51622c114da7c0a802d33052340dc71e42b0052d79658934cb4153a80eb70fa0c0686b0415917057723451f9a3396d60616a3144554ed395c500047acb70279b514f5e08106f07f4686b942b000c5a88aca4fbb8c001a08181c8c84bb6c3f128062d71c7a0201be3894c13b22c36b9ec6dee5bf81859422391c5ac41c4c16d61f94f8afaab626c1bb5a80738523b4b0e7805116e09c4636da41360036148ae22a98530c620db4ea12811be5fa59e015448c7a90edbe396a035d5340e1c7e24b659c01a5a78615385b4c58ac05b56eb6a9016cd214a036497823420e92096600934a08f3cf9aca059e012501688d5d69ea569c14a 17 16 6
private def block10_51 := threePacket 7 ⟨18174,13,101,1853,1,12,13,13⟩ 0x81306ec57f1b004300356ed23f51894e85ae0674272cc15c2c325ba00a40002631bbc27d2cc15737624e655abb12bf025df0092c2dbbf58b4c3177c78c38aff06b23c004e1104732ef8fb825e0e726d070c69f2cb14c065e4d22d3153ba4544e39d680b8f326b0788f200e5f3c24b1cbb10d6f81739190b9ca8ebe65c8018565c52754994483de0c791192e095ef3b14c02bc5183663b4cd545d42ff841272a38e9775b101e630a47e205cc9859c1978a28be4c5ac8928780e51c894378fbd443000d76328bcc78f38c1f3015de6074166cc1a189c06d382b76361ed5f66f8085ef22931b39500c7e1275bd27197bef5a16d01b564ab5154a9a7062e07f330092c72f08201f0234dfc88b4ebc6b8b4605d83d20a118e48a3aa0184f9012e176b2c0d701fd2830a1c67f06c9e700c60f05d7408bd800ca0f74c23750f4eed636101454383322dabc5ce8011783b160d20f1381a900e44fc137153927149e1e75e42e2052ef945bc00060e8b0f55f9c70bc214783b1a18cbf0d03ff00963882a02c2bc5c5300af83935dde1b11c2b700c588651556a97085a61a73d407ac66ebb25c401b578246e3f5b8c00000917e908f07d2f1125102fceac9c042da79964206d83716816ff049020016d4b2dce26b949c8b61b8 17 16 6
private def block10_52 := threePacket 7 ⟨18270,25,129,1721,1,12,13,13⟩ 0x48a3760bef3585c50156260878787c8600000879a916407fb28013e05fe3c85a41b49568a8e0278972a76076fb62cc00b61ca1cf18fcb2cb5035f366089c63e55551c80853faf14f66c24cf3415f86797785fedbf193077c89a9bc24dba40b480a92489bd942747c5ad01548566304bdb1816e16f17f304dc60f1126548156128f907b794705be07361c18619aac7e5b20045c9e4523e9c440474055773a1b1d8315600e0265f304bc2f5c49526c5af7ba8d446a2bff35c8095b285a7377c030938497448b741a06f4e18f05fdf54714192ce1570404f7109dd1f6a9025c1014606c30616f94d078e50fb02850c61f11247b80956b6f516689d4569808b83d06205a6cc25a6003683a2371a7ae48c500e52ed0ed0fbb1063810175f7e6e018dc824df817f66a3bcf8d310e8500095af02f7333932046608f5b686bc5ff496155007507cb4525ec64c35011f84b10cd05f1041220145154dca687929012e1675c9a2605d718e0e407a5d1f1d27ee9468d0e04f7fb057c5ef0a66de01347a818f14bbf6c4d418d735133d2aa7663cb13a5d0090c16caeb96cc2756d28ce8ba25365860004ee660b2fcb4cd3540ff72e8da06e67455b281d5e4298e2a380004ae14f88916d0f62e242d100358702b41ce94b051e502 17 16 6
private def block10_53 := threePacket 7 ⟨18366,11,103,1721,1,12,13,13⟩ 0x8989ea86e68ea5b903c62a079553aa270b0e14b74b05445fed9d6290555c8ce042d9c4e59dc06b8a71a1d38b1a6398015508c241195cd9c59841190317a0a87280000028d6d46515d7ceb4dc015b3f33808de334925380f5c3c19a186b5097bc0b58a541bd72b13a15f0124e743411b595211921eb7310c3c6aef3235d852ce10801515c68c73825b6bf2260662df22fb019591e6a2335b47cd9864d8a3143531715e0860086080295195ae7d73064776e0fd0c1f13872800d628899f90ec4bd26c06765f95e07371f304c01ee84a3851b1800029a08b7c551a1366c3f3610104f54a17325ba2c4c019b69114dc76b0222be00f60814be3c9940868a09b7440fe0bae5d05280416e3a2911b5b6c56e40bb593a909a72c905bb8005d9229b226a50172817530fa47890ae5e2b301b577c8ea57395b12c206b8781ecc9b2f77181066d98235922dc4d07f042589d25b12965352a786351381891b1bc8cd601cbb8196192ea7485c101252a0781795cbd51d006b7b68bc4a173501520ba5680c2e246ba10a7ca2d89b4255b56a015bc01f6a8620b218c8a8d5419b5c6a7dd0baf825d10164b2ebe6b95c70c0580bb92d9540a8673e2ef0324afc30912db2d0b6614b89937a64be9e05cc00948a81ad1a993d82e2142 17 16 6
private def block10_54 := threePacket 7 ⟨18462,35,103,3085,1,12,13,12⟩ 0x5e2862680d734b2406bd3c43b97d754cf0416b8da2e11146cb800c045c10546a7f7188000073d3e0be8bad39574e095b0246198172c802a061c0e3a1bb772080d0005aaf37e163c0009f20eb5b014d0b840616f00cdbe4617dc4634cc1c2b37c870711572d94841118d72cf172efd4d3411bc0a2aa284e3486f46f522a18490ac910498125a9a0be8b2ed5885011536c41aacac6647081558e61080c568182e4115b1c5f7188ed589240ebc0651028567f88a00198084f8d177a0c5e02439b019f99256d8df8049c0463f28fea5962009583120c8daed186801cb6761808bee3c8af818d4d47e5bf16a21764025a302521507004bb62e96963700b0e8585980058882289aac2f8e280e5b3a314242f0d927e3bdb591048cae0e49801cdb7f7f73c9f0545660011fc1548f4d07573c0ea 17 16 4
private def block10_55 := threePacket 7 ⟨18526,29,107,2695,2,12,13,13⟩ 0x5aa2e200996dc1e497b5806153057d5cf879462d0000a7428d54b881466d6fa093c001330c1a39b96f41b081752b6092c81d8388b202ed1c19cdca090dd075421d26a21d619d20808e8001614157cc310cb0e3430d3ed9c14c8d8790d700e920ea4a980d06106c418d5b898c134d6bb16d807962d14e53d158a1a08819198338ab3563e0c400a96500e047717d49d202ed58b06906a102219980991f11604f0d7598a5c8515281ad0afd96816881e1248079462d128040410d1ff33871e5515b4e80c9070ab74d814b4aeb831d91d28207157ec8f5c24159723059f15ef8b0c459437892495d7158a482ed8b2ad9875d67f00000ed6d42fd96b96ae8aa00018cf879469d1301b2c2cd62f20804a5670040c0016d31ba963149d17f83515738cf480d82c16805ed82d95c8c050c3034410d6d2270e44973419e8091511050458d82e8cd02ed6090dcca096a204d80016d1275601d57716505493d39bd08b56e708c80d10fda22d5d97d99c682ad4bd1e898b16de0de00b13a818350991581d888191fb0af490d64b84d40216cf19bd2f50af03a410d7b1893468d6e000600d941f8e9c76973218bc2cd601d6c8e096c618700498328b0c8aa5b60ef8ec56c233240995b71aa0d4152d16805ed348a7b06ad6b21e280613d80db86b56c14c94098 17 16 6
private def block10_56 := threePacket 7 ⟨18623,31,107,2103,1,12,13,13⟩ 0x5bf2e88127028447c59df6430c01ebc1103a7754942f101fafd61d1194603008200cbf555194a580d864c242ce4a40998dfa20b209ec0ec60250b09216540f70243f2c0ceac0ba204297503ca3138c78dcc50250a13d8f7dce66d711ac089a3898d7af8000106e035020f96042b3d010acbcc064357d718bc2c60003d29dbd120ba802ab78830231b55d9b8876731b19e17ce01e0ae00fc078dcae2b6fb96601e6ba614f911e5ac25c0b9b75ca30689800004810666c27ea14e0145bc0189c7084c5856ec8b905b6b8c2849dc68785f6099bcca03512b229040410675414e0e7658813a0809a3157e2d76ee0c2836f01842db08e0061f9000b63c7c842763e8e38496a395a5160df7c6f40489a152592e5a1693280c71592f811fe02a9e9098afb55243cb5fd9ce86a6717550c6f5478b61024c3296f453b809a75c2232843121a5c75a5a602dc048b7ab1b2ab1ec055b0a5325100e09200e042d6883543c12190924126abc27ea9ace04baa00cb00c4ba4c376207584b229b50ed2448e0ba202281e9004f9b20803a4106ef7136910dd485a6084a7509545b57648cf03a644e60adcfdff0cf601cb8053445937e5a0802e674a16a8e4cf8cb90052c0287887d560996e018269d7111a4c4dc7ba010b75510469a 17 16 6
private def block10_57 := threePacket 7 ⟨18719,37,122,2121,1,12,13,13⟩ 0x721a6b424e4fe2b0a9c5ac47a702ebcf051c35b849188468e51212313fd5f26c5006c0d1386d0d5b61a041423a218017fe23200904eab409fc2f7a7393145cf03236db8edb74bdb022c51463c5d79209a1c22eb5125e8becb34bd7018aa619b360379d03d416b03a1550c7df763250d7b2bcc2a68b62c2cac132c5957fb2d5efc67103387888d878378a06643d26646632f861a805d018c0b0b36baf1e826080ff2a90eb0c1c9c66de114bc2461c5b71b30c7816e8f47adfd7e03494d00a998985587b7121dec5fe5c81df0cde48653d15795c1a355273251b6c2d24fa0f20dce0302e1008bc847cc4a77ce0b8ccc302659b2995cc0597172c45090a4c54fd16c55e319116f0ddda445bb028c090ccca8789a800010333d1ed127e2ba8bc078997944c8d7716182411b0224f94955dc800504aa6f8adc85580ea7e428ea0114d127e1f8007034903176f7df7c4909444e91b7f9f4055d06e9068af0879646973c0c3c17ad5623f1ddd8988ed0a88000ddc4d782308ec47f4216d88d24cd871b0349a9d1f724b7aa975468e9d5293a71def416707c95585fc47782004e43bafef6ced295fe45c7000bf344623ff59a1a9c23a1d04c7231dfa263000ac042532a638608b5459e95218e8de5f890d902ea440d62570 17 16 6
private def block10_58 := threePacket 7 ⟨18815,43,131,2211,2,12,13,13⟩ 0x64d8af46f52720f9c1d521dad62e593892ea80f13e1a4b18317bd9df07f56dd9568bcd6b016580017fd325d6fd2551edc2956681a089fd6ec8d482b58b58b547158120c9037556a9b253e192596c80ad80d390103d3262f282e94e628209c57ef16000797fb2abd99d26c0c141551e61ae45f55b90a48ba1a4c908cce187f18606754ba3c2fd7900015982516efb37cc2993a08c8465a4e0968a3d7f226900014573dcbee639807bc8fd9248b305856f1b8f2b5564aae701552bf17a4f6d7f04a8001162d16089557f78c1864da150938a3d78b00000e17f723dd65d1f408241b538fb8e9aada3208b81015a697acc1915d02542857bcb702a516ba0ad02898fc9bf0bbd617b5681f545310f8af17ee2384001326b8e35e585f0d9837587b89949555081c897e16858ce47859761b682f558049416354ed2eb80494dd08906595ae94082fd365b0a078d7e724800791d4aeeaf3d19c04a41553a1883467570f1c7054960190208292c106241551fc304af055ba92688e58b31858f910c70a741a576791d46556bb2e50161477433b7f56db8c481f58cd8d70d7d3032bd078161989786d1440ae880ad2dca6922416ac1ab82917298cacdc964f2ef81f16c498b0bc97e50ae00497ef24554b11ff03a40d59be0c78d117b604581198f1a1b5660 17 16 6
private def block10_59 := threePacket 7 ⟨18912,41,83,1815,2,12,13,13⟩ 0x8b70bc01618010d40da963296e05bd60030d303d41b1c6c085305933c8f12d230314e982d87f45fd59e1b8054d6964e7a4759c99f6823d646182147d7c118a181953fba10f752c60a240fd71fb8cf5c587f00a00793b92bc29c12a32f4d82560710a10d16a82f701818d13da62426a79c40d8d8911e10159686179d7d1247052411d7dfc38e4e58470dc809d8fb887463d66a0dd435d1e8a9124b58ff0000069798b8d31c957a19982295fd94347bda8c898846d8368c00691301052411d6accac27296f730600313aa0a5495d9e49d102fd3dd28ee64578113286194bf2005fcd77b9ec450109299e8c2d8c4841807d87f08346ed2e3052421d86fcbed7c56721be8171960914cce9b1e8e082bd952124cbe98b701101318cb2baa2e1abfa0b027d8c82ab69a95802f58179a2789746bd7f10c301998ca33c13699e51c080b949faaf0ef18a3b670c2d65cb570afd00006240bd708a81684165a2b1028d6cb31e89918800b387617153078c7d86ca3881d55ea463d64d99717e40f9837a589a41807bcf025d8e194f487d8621db00018c731093092410f501893ddb9da31da4f1de01bd72f89f46fd84f9cc81ed2e5b08f0118deae646c159f97756b9ac1898846da5988f467da430ad010980139d2e595a530e80c9b3f0a0c6498fb0f30780 17 16 6
private def block10_60 := threePacket 7 ⟨19009,43,107,2223,1,12,13,13⟩ 0x7030ac011224e51f502482caa5055c0c10baf396b62f681534b716097adc8296c121b2b088076b80e329003302e4123cacadc221045c1e05aa4e31df94001b6adb2619be618e0f30d4a09a09fff99a90c3811200019490ec7b2c021b5c42c8da7db3ba306807b02a64fcf3dc0c218250b59cb9058553e2fe8bc2a442a518f47d037102dad6660d415809000008273b73e602da722e4161af0037e3a37f4035c0dab599cb4bb47b4708112aba0ce86ad788172877b000a1e9895ecc05705d8fe162cbd78b7970003ef8215094ae4d424a11996514705a37e50c10183022300b0edd6a2a32b2ba248d07af6770be0a9a63d73c705e48e7a803ab1558a103565c1b8c216dd61d20ebe2400f30d4ad5c9a44b16d130f401b01e258a515bf405c044c16ca9c9237d69a982b71501168f6c7bc209075bfedff70757b504901828e83c5947548a6a219dc3fc8b64b16670e3013abaf9d347c48e01f505187c0a8892b7e44bc809ac7814813f6586562109c0615075311e31c380db1cf13d14f4fa08ee15ab4653485eb7eec32000242261b5fccc64151055c00caf86218ea17182eaa0433134b49fc314112ad157e29494371d1010a66e11c8f2d1f6bf60e59a0857a32b6362f48103012248a2cdfce18407597d4ee26b4 17 16 6
private def block10_61 := threePacket 7 ⟨19105,59,135,2735,1,12,13,13⟩ 0x6ef82d00de0b22839c1e1f67840adb94166ee4769e10784baafc32532545206b1085a5d8d8085d71d0000022d2986cc43e2306f81d9b4507f65896ee8d3827600f517525c65c25502db930e42dab78701b003af322f30f2c7e6bf6135aee080e5f71620e48e12e4a400334683e2dc02d8b246b045b6f618c008a5ac73a25ec8e22d815db53605f00d4b29944002ddd38f0ecd5b0bf4102ba8d0fa4b5181b0dc0aae465d9414d1a466b0c891290527eb7a216f980a07609d8b3db0a2de0cdb641a2b7a16649550062d0f2b99e945f8bf214ac65051a59b84c0df021268d84afa7d140c4003baf3c6a65c587d0b4042657318092ade36ab415588297857f769400280c26a55e72c4c3906da0988000d6265b49e3018022e3e5b129450825ea15da08846230b3743648412c120fd8f8cac84d028cb8f181f8156d319700aae7b736218c8fcbee14aaa9187255717e0a3823224560ae09438c76c0f6a19cc8865539f24a0b8a4c6260970c71c325011baa5cd4ff377b1b680031bb29c1a74388ad221e91903a43f162c2f50032e36616d43537251a167848d4494094afafac1428ee73420f52426691bc93e0baeb1d6d32f2809a9ca39c92c5c66c562d5b61579855b70e9ae00161e35f660a4020175025b9f1ccca0e 17 16 6
private def block10_62 := threePacket 7 ⟨19201,47,113,2435,1,13,13,13⟩ 0x67800a0035701ba888fb70c0ee81b31faacd941351719741438300e004ff74516482e965585a033b599303000d76f43110eb7c4152006571b21c8e677cc97400a13412c50d5586e155025d625c454ecd33319e80312d812d85296ca10d4669202929c3b587e817c0297cb17bcbb36002fd428364a9bf838325219641033d7a940ad97288c082173b8417e0797d995940012a2085c3b396d97783333cd1c644a56592fd8079496b0a989771d18182492f41ce0d516e88b081537ff10403eb054080c0a37c8401d0457bf52d800d244091441b64c267821d2a48d3c5217ae00540697b54b00bab63b9fd467987489b04b3899197806d7bd9ca865f1c794800d33cc1f6cf8b56694d02d330229309257b009e83394f2af4037376413c436578eb3817f585e00000656958d183fd76f27380f9570ba588b77d105f01291dfb09988b4d219d0031000095c3e369bb05080b55c2928a3d5aa3e5c1451d6b1ed7dd16f052c0a36153a50dbd717091022b45993e87616b513c8a5d45c31f8bbb1b123c80d95e7891c3236f1b04831f82c90a036b7b62c780294e532197bf63194800d323b0c1c4a36dc17400653220a5c3e3838097040d575cc9d3a3550afe802964611806056928f402637331ba88756a514001ed3d33fe10d31de044c1431fb29184a4 17 16 6
private def block10_63 := threePacket 7 ⟨19297,53,93,2435,1,12,13,13⟩ 0x7de963404b0cf52e90b61a616a0439f9cf16f417021d48162248162948dff6c42461a33ce2c7735c23268002c2453a53bddb82f21579e6ca8072d2581808e52b47220102400050e063a1052d70697d32008002c623c9209dbc41f2206bb107c27e15971c900724a4691356555870d09bacfd52553580c8be843eeba1858ffd70c63a1708e0d8f37f915d9d54002c2135f15bdd1853c532a670b9872968b304813a3d763fe1260b077f04aa060ae851b1fd096808adfe7616396028356084b9ae1f31db9bc1708152f022a091b47d46b414ead8c5ce5bfb160000022ae29d04e5dfe8724204a148b566375211c58152b7031919adc1aab20638c798635e38d91b180daae91ee99f5fdc360228cab055a50b6b31b5815a9c57ab4a2dbaa3b608fbac047e3976a617b82d2b55604acd46d033b04b92058a588f59bbab80529e32c69a34c28c383269659c895eb83a304010a62a48fc87c46818f0abc1847f83d165719f04930e82f49905eae97009bbe9184ca8317718580cac4e76af63db16c362afa505cdd525540313003ad358005805fe872e07abde0e245ef40e1c29852fe43ad164dd2e3c403b964994f91365b18f8052d231c496b56184640faa9785e46235623bc8232aa375ef66e04a08206ea780dd4b44 17 16 6
private def block10_64 := threePacket 7 ⟨19393,47,95,1871,2,12,13,13⟩ 0xf810847d584b0be85314471dc89223fd3b6bb25a1e18d00a91420fd4be56b29c007c58e51ae9365abb17a06e15ad479b67500005f414578c0f508a9a948b502a5402bb631e136319bc2853fdb75ebd971a1c801792c29c10da566595a8969861948472552cb0d0079594beceab998880c80f17d21ce1d15904a3341098252774a512d916241458c7b2c7245a1b8d68a216de128cc716a42d3c5053fa08b872194704504b96ddcdd66757a02e681591c619f4c859b11d581717d78c64ac5809ce845599023042db1989000008136611f4df542931b86813f12ac2a71823155012932baf72df124703541859159d40cd986f0c6c2b1884a9e910524f0ba43459002d15e756eb30980e19bf95e12ad1ec17a424540c0ab4aed9e430e00018ff26ea7598a501bc2258279148cbd84ebcf820557d9bfc7f98550ed85752fbb1371c17c00b300a93a59568aed8668be045599bb26c6ada601cdc1498fd27667219279430a8d7960b74b6530515a80b9909bb310357dc98485a56704d2fd0d8f1231004988c3b7aa998fb88f0361680a9d894594f00d810952a443fd2929998cc4297458d50c6162c97c84c59811158b6d2d005742858fa310f0b99ac1a7c3a99c49858f998f9a97c1e920229d139532c1580519527bb87be17ae28e80c98a40eb4d48 17 16 6
private def block10_65 := threePacket 7 ⟨19490,80,103,1917,1,12,13,13⟩ 0x2f806bc6fb0752840cf63f0c2ec209a214903df7599498ba2f2b130044614668245a80005a20e16894cda9aaf6e000003d6303a237b94f113c34f1790ec4aa2f051320005ae4e93ea9c8086600e35e1aa7aa5f21026d0a3d8bd00fef3c6b83b60c58e533bafcb0fa2659bcdc903052f0bd652b835189917ac7c7352178026e3e06f7582acb0e040773e231b26a6c7d3c780de16aa7e50b9438d62061803c3826ef0f30dd00a619a40428da50189c26b7260d34993086561134d20cefeeefd3785363c35c5bea5636e6218516ee1464842e2a7313bc06768fb29702f21c4ef801e2e43ab2f9c08189811b816bb592c2fbc36d01de3d0db56f8ba081040c71c10cf49d31625f38a0663c43f313976848a1012abb19711e5a40aa00bdd60a7a4c8aed4b842f16368d045c3058195148e3c879f7a79a78bb2070 17 16 4
private def block10_66 := threePacket 7 ⟨19554,53,111,2801,1,12,13,13⟩ 0x3659030fee43d58381c5d48fe38bcab44e6c3990e40dd4e3ef402fb05f591afd15b2c52d09032f4a8bb9282ecc81340db4410ac92ffa8e98b460d4cc99f8bdf0e81360a55190cb3c3a84685860b33973090bde3281670715cc4280297c5806a64f944cbf064aa25c3261445e9c60e3e1a370aa43554e83b993d6d9c1780555d38819803ac7031c3050afab7eafadf809806554d6406307b3c4ef023f107307702a1b25a30195e4256337aba64bae1c557d0e409aae840f602753ad38aa1daf0057c235145921503adae68fb16c0c6a82a3bbe109f82bd74b2c3229335200301859523b933387496648496d42705132efa9cf0045d288d483fb938b901751f3194c8862003c43165270555420a8d978806d28d2baaaeac7b3d18125a783bc2eeac2576426754f156cf82f600420004be704389ac150a1057d5353b7902eda218e05c5cc239b3d2b6a0bae0f7187add2d2a3bc39b83dc000a7ea3b86101fa16f60b98f8b56e765030074902edceb8aed4b80067937abf0d0ed442f388959023982f8b728e6c399739328713ad9861380353d841344ab8a04f832d22c32ed50ad360ea069502717a75b8e106c410d2350dc4a0e96a1c70685e50530216b4aca642db7432d166daffc0000154f051d6f12a8d5898cc6 17 16 6
private def block10_67 := threePacket 7 ⟨19650,67,127,2819,1,12,13,13⟩ 0x46ccc11b029722cc01150b4ff68fdc008dd40fd697a164f3286347716e4a0828c1e6b940da017d75827fe64ed9b26581548d0e23dbdafb0dbe5690002591f7ad260a80b65b72cca5f1bc84e6c25f8170d887bee280990b156ae6e73d69930fa8a7d6adb932fcad5e32d00f5a64b4c6be8cd98d192970cc5a16aaf872ba0d54226b3fabe90158600670fb8fcc832dea36d3144adaee8591a400fa4105754272532af2209a00360b07243df9eb11303397e6112d082e908bf0004cc29a7802ae597180a95993dd7c8ad6006301f5e304af364bb21428171567ccaa64243c1ad08d57ee3091dd874174217b4c59470bcadaa0a201a591aee4bf8aca8ddc0d15141df94da8f73bc0f0562ca7e58596c0e642796ba3ad2d66f4200001247804e53218738bee8e34991fed7ab149418076c6a4cf1beeaed0cf05657959194ee306426d066619e2982318e8861207b74e426e0af02f39d835584eee0a1bb1288e48055f291cc7dac1c6150175d34f7c89793089fc8711eeb32969ad3017109353144f039e838025a07b0ee30f71a688a1d1174460aa7a660bcb019c1b55d389b8996a536428085d2cc8cbeea1d58380a35f58ff5012f8c13f04ac8b09435b9b2282ac2f9707b27b2f31d92930aac40cc55c3481c4e5c55a 17 16 6
private def block10_68 := threePacket 7 ⟨19746,67,121,2726,1,13,13,13⟩ 0x62c94b474572a04d41c91b7ad1d63565a16481837f8891c4935372f0c3c92713c19d6969a867012956742d19853da9c800f96500e046b95359d704a578a0b7c52b22d9d7005970f34e19d5064848c13b4993c10dbf5478b105e958e9b605518890cb84093b542b604ba1083e418d5548c3c43b3ab31b8bef034a60d27f0e897981ad49e4561e7112884bc0a359e0f045e562312382bb67a9a40bf17ab8e382495924c713e975e800002d7828c145b511f8ffc47f269b7a9b8d7f582580513c5c1020cb7cb29d81234289eb85a54f7bb7045d67d1bd06d56a61cb030b790b3d95e77650b20093297bcd9e6914bb1a8b0d07093c47455b3187805d403b1c19335db9d0831971e91385bf7a69800c5d8288f284531759af411b3dd4771e65782bbc00095298bd05b98cd07f43116e20a845815a09910a156b9466122d6dc8b582935a1990898760c9a0809100026d4a057679ad41b1710beed48130bb11803d024963c5cb11c8d806fd5ee8ac84a11a38cb023d786b3ed82117b84cc0db6201428a6b2710ae812b5780b6c4c32bd88a022178aa3f119d708ac680396529c886f177a3190543807157892f4202a982fd2e53c65e59754942864160a8e1863d6a58fb85e96a39d8ce3d6a921a842b7889c7cb234fdb1300016599f90b590c91edc80c 17 16 6
private def block10_69 := threePacket 7 ⟨19842,67,145,2039,2,13,13,13⟩ 0x2db31a81fca2ec80e1d569103060a1256e65032058dc97400eac3952ba3bc63ca5d6062acc537f90c18d117f0290b4028449f94ca0c4e00625dc28414a5825ba602da9e68eee5fa67384ae0aab1fa50c2151b4903b423c8000e486d068167d902d2d3314b89758051510258a69620306d5800e7c09e254954cab6982d8ab853c9efc97e40d55e0d9800031f6540295186a8d0068cb840b723345e9a6e60dab59228a0cc596e8000072c7d13eea0b5efc2c613d26e734396e191fa5f054a8f75514ad548e278d1d029c356a1fb15e81bf00c8d1bcf1847161cd2ac17d32952e813cd28d23d0228a72a21702e5ac2c3801e286524f8e398f7b9d85dacbc0be42c55c505100943165668b3252e203000e4aec6452f46632861e31b2c8f1688bf17e630d807ab2458f085e59bc78609039031478a0589d048c2b8bc34cfc5d75ac8c34020299e86642353ca2b741da8d0d25a44e60f271b0462fb016e0b7d99d038418c9541966c58491c7220062bcf1688bb16bdb830632a001de8e59586861003031e66562155267092c05ad0305802d061b4a9c084269011b87f584918a0080b5c6502af95ea47ce0712f537639b2a8d0148875caef9ec02824e7cd215f2337261205299132d24638c80826c09056543401382e0f57281a95fc317594cb66865821a5b4c7251b225ca62d0a18 17 16 6
private def block10_70 := threePacket 7 ⟨19939,79,178,1762,1,12,13,13⟩ 0xad88fe502a55f2a9ac34ab61430c0cc59dd349146217641e73211a49c8e88206b06eabe94f7117ba58b9c7028c374773c699a2d32e6af1caee629362a45454ba201379686f842d4224b3c9a657bdc5f88c41eb44163a994e0d229b2bca30dde35513e28a601cef1177e7175cca29f246d83c6726d78fcbbc0606f39339a255fc2c2f022be0e6a72c399084e045ad6a99ffa9626664b634bfec60249f0d4832824668464b62b66c20f70ba973551f5b5311ade8b276a3183998ed965ee00ab121ff7ea1268ab6cacb9ca1ad14365ce02c0509a599087057419c745badee77f79fe33c52b179b768ccec25310a8de9baae6829fa761562c92fac8ea15f0ab97c800010e5de2a7a94e1763350cac0104e256b3e28ad82c72297d252b642c2d4224b2d5dd3a29702313d1c75131b41be618622f00498918938f3b66839c4db19d18e9ad5f562a72ecba550225fb31b9c38126981773f9562e66c108adbf0bea7e38af09e075a8131a3148e70a0f70bacb318f59a3c0687a492a0002b418859c25ed630a2d590385da890a744f71216bf6ba5bfe729000bae450c463473937d04b4481841b36f5a1a5082b9add43e077ee89fc5fa8b3568ac3e92e2030f5bd014df55385d0e14c62637623647ec4222300ba28468a5dc 17 16 6
private def block10_71 := threePacket 7 ⟨20035,92,125,1856,1,13,13,13⟩ 0x321b2786bf8c38f90637a061aa4113319b1d98cdb531c681194e04125ebb9d19ce0c636691b6c5f91e4887c0e949da8fd2b995c85281979ff216887d7648a6034f3018a5c4d9385988426344e3d49eb73ddac280b7af58f8064780e98a812b6999638a917249d782a7977b23d59f2db9cf800b7a717d86e39d087e42df4f83ce10ad66b8a6821733f315182788394e885796596204cd8118e487239b11a588f394e18505536a7b5a97d19a981e00138e09274975b3d17d027991a148848175b9038243552c3f21312f8ac941875dd956084b9610bb00f984e8b5858345310d466b44d3cd1e1979d9dc00171faa73115737d9ebc1997678ae845b3dc98d0197972b17d805bb18b783730001910c51aee97b82bb456bcc9c3f2d396a4049971a52509598700000018d71d6cee783e9d6852f4dfb2286e9751b1c001f31930c92e1a1e88f8193436a2cc84d8990b4826184b1e1890b97a94700c784a383d66fae893e871fc8f8774385905b24829364dad08519b8b8c100136acbdb1eb983790b810388b9a884f17bfb4243a37290e306876811d603b9364346976f8789bf40af78a12c87bb2e6b1f0a07434b6fcc2b4538e5001f33c31b580b9ce8eb8667320af795a79d8b0c00973ba160875172c33c006d3d9aa9d56968530140177e8146ca5e 17 16 6
private def block10_72 := threePacket 7 ⟨20131,73,344,2098,1,13,13,13⟩ 0x4162f4d2973febaa5f092ce9d440bd765bb2da8345712b40df000172862d34d878c2b59ca936460d7ef995c69d910af1d8c375bbd2024171b92fcb4189123808354e82d988b94968014089633cba56ffa9284fc1d11a527fd5fd5059dcc8299be893c59f45d822428d542c4ade377b98e3c0a15ea0bc073594e2f3c65f54c1a7480d366959c361529c291fa1a858b7c34599c11b8aa1b0c08e43d16394579efd85b90b427975a38e9bab84a88e45e573a09f057790c188477f717cda0b919e490e405d90ba90509f2c681f004f68b974ccbd6e739286018560d906af6428a8c241376b2e57db30facac751615a3748b5992af2cb1961d8e806af8fda4740012cb2ea98698b811249097921140aad71195ccc919a18cf079f2b81a24a3b69e4db941395787b403d1d127a4f8b2779c003ef65d39a55eb8b3847c3e98abb90562faf512cc29f26315605a917e8ef426577b33fc7b904b80001478c23069a1b6ec8ec41b93c6b110adb81b879c2d12afac355ed9f68f6c3a54d641f20ff6981a1cc838a21178aa19050c0423b64e112075f7af911c2b967bcbe1ee95f699ec2113cc92f088f5d19dcc82dae708c0641745946474d4bfc162191333964c0dfadc2790b8985fa6445fd3c4b6a507b8199c2016f505417206b78f9fac50d39912a87dc 17 16 6
private def block10_73 := threePacket 7 ⟨20227,89,443,2767,1,13,13,13⟩ 0x50a0b888219540fb084155a0e4824d3a9415a0bf4cd14501a52a68fe065365b1710c89288295d6d75369090aa53a2408213f9c209700018c98e287eb52d0c7473f51da5bc63551d194807d7ad31d5861551854854f497b8894ad13f10185458a70bd888b51716f8199139adc995f566302820b53d08a464f90511c8769a118e6c74370f07205d56b245c124773d13300415a394a082f7c813807c58220b706b963b18c87a53f941b1f2b7fd08085bd67d2c1874f707a9f43152f93879c5d8c519d02e93d7322d79531f0a5016950196e08a1753881c4b132927255f161812181b17cc2d7595d6662e7c0613c53870e1118aade030b2b395e087517c2a580b95993715de11d304d02e90000cf4683901888c20d7eca90cb7d79800000c54c62e2d9896a4310004173b14b8b9f1312b9906d86d0ad87df1d00cf87397b4af499490ba151c15b63191d061f51f28682053b5b861e719549aec5653151ead05b101069027d1f62c195e913007804c11a38e4c7319c133f002542fc371d3971300c00d52c0b859a217f41848c7d97218a875568609d02093babfc20dd69b85cc3dd6d28ae879914dadc8fab748a640b9f88f0a500cd527b87dec38fc93500bf581980856542136785e574d8abc7ad7568fa86373a940660c14df38002595bb09c455e 17 16 6
private def block10_74 := threePacket 7 ⟨20323,77,235,2467,1,13,13,13⟩ 0x8bcb18067335ea43c8c98ca00280c1421c3e622705509341276f013187b1777ac0051971291ac8f517f1c38a15550b2119af5691ca006d895113c78d33815d039916129e138577130e803d87735913a532801c4127663b5586556703df42b97910a7460f6690fc01f9243333591578003d81a93753ca5f45875a200387757153c6d96d0802c0c129d33858e962818242658f795e84ed68196e026b6c129e07c96b912380dd49838f962b72206683f1a5994348c52ed31682c90f711748775311d5075d1d6313d98b84e00b811130c29f962558c19386093243bd90d12a097480d742c43c21d79c4090c3f56173abcba53dc1390ac56cc923c7e500017980851fcb2819397e8126062d36c3bf8ee57d11a40ca93cb29c90fd9369ca80af338b9c55b598516d83614d78ccc6d576a2c005857ad8be861b37500000cd54044c9ceb5f099d40c19bc8da86bf75e0e683a987d082045b53d1cecf4d42343be1dda49197801994f96e05e11ce113471f3ebbbe9f0f85214d000121d33059094f122480815e118309a3889037020526ba90081597317f81fd711431d6659aa0d782896662b196191cd14241a716613c08212dd87103291f3b1ed98d73b9ae82f7564251866177027986057821c007659b60ad83697a43bd96ad758185008b216176ca4e 17 16 6
private def block10_75 := threePacket 7 ⟨20419,87,103,2091,1,13,13,13⟩ 0x6fd8cf42ed57617e078569a331806570155c921b7001e704618e597d8509b3219184ad66ba0a86632cc1bcc08f511c5aa1e1a770d003e1684ac286932942aa8839a219f14ba54200a183559432ced52d73a0f002257b39f686c118d14882a983d9e88f4776926400f5942342586986c8a7807b9deb04871377620f8f5527230796313b30f504b586dbd0d8a73590a28119477be68e213b919106657b69544aa978997cc69993435ad9356ab17d013158d99ecc5949a34419fd192a908dcb15a0e580a163335c58f53f219c02156ce0a1851951f9b8c5fdb811d84ddd77b1e6046193e2a4d4933510dc85097f71cc883f3ca2b6883546a41e1f4d11715900ad50346861758d10b885497842c115036432888ca59b69ea49758d6068810593c3b654236bc1fc007d3e8307d7f329315843e3121966099326c05a017d519474a0ab7471e589ab2720d5456b77314c81715cdbf856257cf3540089818bd6999588195d82e39a812b85217fb33a084db810fdc75d7df06702197c93d11af785e90c82136e2a3a0eff3a9190038d45f3e40d551b61c3041d80dc05583b727000000156c33046ef4cf1e50c596709910c9300010802d52b432e595fa2412480c93e53769b3589b2a701c12c030b8b994880b8831970d51853959d0106874d1c32d2561c 17 16 6
private def block10_76 := threePacket 7 ⟨20515,89,139,2035,2,13,13,13⟩ 0xb83a164bac800017a08b50a4cf1516b242158041143cbe20b38da642cc188492abb1591336e322014d4953945728cf3883630a66a667f2ef2f1166c81d96e90d60670bf04a6413b557117984321ba3138279b8212787a8aa659b084f570263632bb2dd0b981592d7b3c9994c27ce3416f558444e1dd31b01ae031d286112c87abad85641f64d72cf2676b6aa5840459a9c96605c95304a0a4275f209560bd25a167633c582019280d8b1f96a8b1e62e65f702a282f1ad8aa92c113a81f4a9722b90ef58c0d621d52a956e50f8172519107accb1455a2dc4b3c62000b28186c9b6f165d0cb017895ed9563484ca86b00482f722a914fd3990e00130cb21b12b9d509832a0002c6370f974988c10007dca205efce9d661001c00c258b67533ad7e79dd01e4b26d308339630a52c129a7b742d9d29a4915300be98f1ac0c2f685600000aa98f7be272c 17 16 4
private def block10_77 := threePacket 7 ⟨20580,109,133,2703,1,13,13,13⟩ 0x5a0be894339ac098838d174b3b99938498000001645d9516396cdb3c0f976d7b2f8dd587e1ac808182d31114b384806cc2f951ac021f714d927306558410d206255c6a1dc075406463a16796d20407397301c388619dd0ca067d0852c095d318628f0151212b37d7894d518e09c100027c8e253a4a948c991fd92ac8296851e3062144f43421af72d0a8827958eb12cdd119b166081d33cbeb1f69543b1182417cf3b5979b1ea045c1078da0f007a378d0b685c195c146063f7028ca864f1a6b54993735f8e484e932f1ef0ee361533a84c592c98788a133911700a53e5c70215d7391eb0f45230b65d62d73415c8339803999cc4977a18702111e4b3c99ef5e715e82891af99d4a552cc22f0aa982a93808a15331830735600cc3d643590080823976b916079b7c9032809544cbc3162985617d06791ea352d935a8e05c81e153c9b3c8fd223339898922a329c98f9800cd008d8232c195bf17b0c3c067431236ce1d17698c0bbf6feb070dc94f110901dd19b330194385c05302297ca19bc71d16d281898926814847b184d1f281c93c5457e2711a109d44f372599407877bf897432957c9e2cf3967810942e576cbbe189982701b80cd21f2ce962135dbc599f54c14df9f517320c000251ae32f58eb7b00b584b93c03960dc547018b8710 17 16 6
private def block10_78 := threePacket 7 ⟨20676,107,415,2545,2,13,13,13⟩ 0x8a017f8cb0b3308c050e4e20ca83d92a1b8373e49714858c38cb7922c23da8d40ec07e72c723510121560bcf6032ba808580aa5bec4e52e92a383690bd95200ec88708d682f4098505106b8c030fe5ac0129369bbb1f98b3757c87194afc2c91c4abba39e0079716c8c5362c2f10887b050cc67f3ca31fa21f11094c011c4744b54938c344589d0fa7e5297a27500f19c986905a4b0bd7c451243fe9f4587af8225e0e894aac1660b2c1b87b40de4fa86f11c336fe0250289380ba51006b34885420c55c53245fea23c0b101a16921498c9a8000fb07ae5a1245a1f22d740f900010ef27c9564bdf037815e4c80e587aaaf9a10f07c94511af093aacc90fa2b2474cbc5674b70a000025180a8ab07ae99f1a4cd1263845aa2492e440e300191c92f5d9c2bc3c7241655b909f0533b1842960bd1858300c670bdbcc0c1f555aac2c660b29a261008166d1bfc5d4b4ec85034d45e28233002f545d800616aabacdbcec6a8c14342531c61b1b730c54b5055d4072b31644bd10498334522d09182232a426801f931d2100f6c90b17b45de61e451f320249e35309e1429c1ae252c1ac168099543883d22b301e13509214308f245fab3985b81104c70de474e362a1c302493a6adf8b98c1e05bc25252f845c205afcf1040ab51e1aecd99cb90884c2ee661c3561e02c2e28e17d8 17 16 6
private def block10_79 := threePacket 7 ⟨20773,111,269,1767,2,13,13,13⟩ 0x1480e407d8dd5052822c4cb6a9856ca69c1a4058136031dda04d9088e037c645e93e2eeb0d219e8a955bbb594638cfd88d83a45a7d2c36f72e86786822588a1818bead9f0bb22f65de6f3e513b02611d0b21a202ee188cbf31e1012263327381efa13e36014716b192e497490f0e5c0004f02d2c62730e226213d95dbc489fb4be80d5065a6bc6f531ed2ef53af87d99f2346d9c88e38e2e0ea4b8cb9f59931db39006e58758a1060ecd7043c1d2621aefd6eab12a2610b31ae19490740c858cc419c4dd0599311a95f312847135532059b298881b61455fa26fc20b2b5085c34813eb31ed98cda9082807658450fc85cb35a1330551ae00d586bec7d93b465840005cf32ab01a56595815a14446300c808f240de51de836348acce64019a180c1c70f5ece74a5c0f15d813b25aeb2387161ec963b1e2073abcc88ec2f443f24ca1e6b3560c503897053efdfa49c18a080c44d8033219d271e63f2149958240114ccb6000005e5a9f02d825a67002b82c525faa395fac20982c65652b0b51599a6c005c843d3f8b2999e2c77872e0255b4497d22c4da81d40f459370d201b8d0a996acab6b1e6260aca9db7d1bf39ae21350420954558eb2a533424204f2cac9063c0d67636e0740bee8e4a6fa64ac0bc0a436721df91518ba0c5061cadaa23d12f56663dd18b2e713ac14a8 17 16 6
private def block10_80 := threePacket 7 ⟨20870,137,253,2967,1,13,13,13⟩ 0x4393c8965567d1cf0c9543a97f4c5d2b009e80fd4c4c445dbf8c800000712519e90bfb1072b20c6d44523d4a1168315c82154a444ddded6050cd00a119716b4a3f5feb75c5c1063aaf965186a07304593ccc3122298e0095035547713e075d106273c4e72e64055fa99878ad440175234c9b2f69b8c981c30509ccc78193e18e0c9157516907c788f0b084b1375c4e228d507a04406527abdf9fa572b0f348051ad9ac4dcd3cb31d800139645f217b4db1648a9d76a950075391b0ca84098ff18789076bf1c841d544eb499927948204006d4013d2d6497d39f047f91048bb068f2492a103053a3462211f10104cc21f404ae4cb8189f174850d3703d69dc917f1d481617d229a547372d02f8099520210cdc94cc1cb89315ea13eca559351d480597483511b037cd09282594b1c609f994ee3f5855d7571c3076752993609ff1a8b3dd9758109cb44b900016d05d17440e388015e60b785fb2fa0a083c95a3c9e1f9530234c01913c835348898021c48c890f7321cbf74dd1cb02e1504ce5d7535523e501d99820d887818c489f853f512d039f916cf17100b561642698ff2f615f813982aaec963d7a091fc23d66d18a49dd6b3399c5357c033b59a969e90c463d25c39e1d271000f8c61f5d19c9072524532700b579f372186f5271ca8510 17 16 6
private def block10_81 := threePacket 7 ⟨20966,127,404,3100,2,13,13,13⟩ 0x35a43b6214b98c1b216849207191d8aa8730f961149b9e0c5fa86ec0a813543a2bea667a7c922f80312e13b7ca8c9a5da5ad365de65d92462db62410ef118e30d1764bd50d4a25343c4a6e5a022f71108bb96bece5cba8ceb4ab633854b70be7f92eed0df85e126a3bf0df4984608641254585381c520a905c82e136044c2156a2ec9a206c56e824319cafa938e99694fe4fa5fe0b08cc8e2aa4408c5167fb0890f3893176b11e479f3c388aa4d15bae191138298064e32c97b4818c24091455aeb0e5e261e916e23f74148f0d58c17287d0887d8e8cd85f8806f08632c912d0ce90c9af29966bba8bfa45c46c667d01c29759f03fb173e0fa86e0a2308e633b4ec0d4232c2f5c26f8ff1902884c390bcfd848cfc5ca61d91762d62373947923fb064428a591daab115b9615d13729b89dc2c4d079822829eae9089855c4d2eb4d0c728fd5539bd90c980000c2bced6d8c6967f61751322f194f5a8090c792649d48001446ad859aa353191279267731515768984464a2146623c452f65c132b21f530d90d1799897c2609c8e1070d15c820c30cd27971648f190c6aea4bc0cf4ccba3a8568e76203b289d7e6402989b15d83eca380bbe5c158fe1d91742a2d7679dea37e4102266923515626e4b0a44a2a62f2f60993c14502104b9cb60c43600059a4dc56ea31090fe8988 17 16 6
private def block10_82 := threePacket 7 ⟨21064,125,205,3114,2,13,13,13⟩ 0x7fd9b5874ab5b5ed6cce5bca10809d2da42a215b543237e4ccc92f1f74ffe5a5451a0dbaf617caa69d6d98b501b4bda22a65de4a66cf84b62c5228e158506dab281749a5e3e71145bd65e403f245b7abbe7558bbd205e8cb808243cc47aeb341a226c590d42ed6229468748bc2170e33c5eb84592072a523e215615258a985e8981610700641de0cf031a2df62bad3952e9878cc8aca5dd470452a67741be26e18db43ed1b58d285a4b36cde83e9432e616318255a82e40116811940060bd5d9d4d1959f61fa1212eb22b395495f78b8456aa6e15f87655fb82dd0a62dc174534fd1bd83b824c922df64ec0569c57d20c304a6920cd55d1845027c99ca2cd1ae592a77217d29166639c0959598b8cc4bcf484043942f211103ea500812c0015738b300008af45d83244c5ecf04942f4323090b954b9a987449d2643501b56fa5161602ba17df1171634ace05e4999e05effe57b228607021ee69d33898239b0011480015f0ae94ce2ede69f20e12ed17911328678310b2c1c18c1f560067605daa3a7e63ff18a49d78cc0a8b4704354567e3240d52bc87dab7d547fb5e8742861cbe662f806cb475a331fb1c509e927b40f1ff489245760835be8c3f2ec3255121080132f45247b09fa4fc07be4364cff6932e4847882a1561aa207cec1559d45a24896f79744b3a500000b0 17 16 6
private def block10_83 := threePacket 7 ⟨21161,157,439,1767,2,13,13,13⟩ 0x90f92b8a62c01820c1be594b0bc85f2d5230b0291287105c90ac8f8a9864e66d04832ab36782190cb149132dd940d3a80a000061563571e92feb60f17715163c59ff8d4583081415d33178703321a77e0a514e1b744ddcce705bc2d860a85242c5a5574fe954167c4591f6ed6500000de5cdaf727fd290460e1ad17b99480a54a81525a00c6644d316de35200d1870115f9f28e5297c52a264c42f06a03c8b31f0c803355d0c30a350d8b98000de56dc4242104f572ab9921a751d40710aeb617f19b626870804427485eb2ce98cb0700188b365db8aed4ab453008f2d15887bf7dc8189c01888668cf075460a892c2a7387c2360f6db4709d033eb38e19b04f60d27e6121a9e276d387d0001494c4ed6a9592b3865c435c0982d317f6c375a060018100caad9bc4424dcca714062f069b31ba98ff2ff04b0b9b5f80fca67cc5bd08f350128b17419c20bf8608e7ac7623c36b401781332b9585d46917c33a940b6de9ccd443057f8c1445d29a66521e71a460850588b4da14d013674c43219635602bd0c1570b1538c90ba455a84754854013076b489627b44d4950648224be55494b345e06e8a69636d634092a9a2b06d8214afb61d910e53ea71d3d42de54e00f1d8e81ee8774d7e488c525544824618c30cc8e03bf9a138a9c4c4be0cc9c2f14dc0b0014d2fce558acc8 17 16 6
private def block10_84 := threePacket 7 ⟨21258,191,404,2210,2,13,13,13⟩ 0x6a6c38dfe0b78d8a641a6ad836c20e34f328f8001995b90152519556d840e58ae5cd31a2ea825f93f9898b7a44ecb62259cfee64a224115429ce5472ca98dbb1442c0ac385c230d67161c60cf2f1c72b39a977c978c3cce65cc9462860ee41915d2d8a9f1bfb16ae192c072a90e22f13f5b463a50812d0721a10352529fa4f2c9de56acb284df04960002de28e033cd7d4a3241fcaae1e2ad29569e55d30221233cd12e190b950ca68a86a23515d5f86e1f0ab2aec2b117d992793fc988bde87923954f36011054289d7a2bfa1595a82420a9e3c6723c8658215e0eb2a8a36d9d4d8769afca2c97398fccee4a549c9299abc67199b4976d17ec4d2a609e22d9a471616d00a26b763c33c9a3e16580488f79568b2467e669531833ad9d50e899b0ce9422096b57b0c4969b81c60cf282e787ba8d85439b4a64b5d4dce7315de84ff029aae8888c2115ccb15cf24be00d5a37c5ccadb315c25c65ceac89a6f3668160aa8a2510af429e56a0d9a07834f980d75eb235a388000d7c78062de113084256f60db39523d80000e29c046d23f664d866331727fd7743e115089cd46109e358e4cee613e2bd060365127e8b628b01ac472acebcafe273661ed19610ae7d268837948d3c25ee697cd1a62b25734b65367309e1130429547c2fa2388048d747524906b7b58f33756219790 17 16 6
private def block10_85 := threePacket 7 ⟨21356,163,563,2288,2,13,13,13⟩ 0x74a8630198bc14d1057c612462e329ab113480c6d616b9601b8a9761c50d567ca4c009327d16c737d97419720cb0a488b7071d665e07a0b82a0883646719468ca8230a211e446fa4a94bc2609ab2657f97399e2a19c338ac25f9d1354b0aaec2ac2ba221314716e23718caea0b4d6c7815ab662c2d32e1f716bef186486d83cca73d534b524e92ca86a827fb7453df130e8000258b3a1df902065021760be2f0f24b981d9d19e98cacc4e861c3ad63e80e009da5bb615338daac85c8458a34ddcb01869a0bbe187a86967f2d4199a08d40f0b9bde5ce5fa4326593a630f10fa0c597fb0f20a9e96a878c3c3532ae867da30895c300015a7209c890be591ce40257642ea1f635a70e10ba9538446e0d2cee4890294680e2e71d730b72dc19516e3ba12016be0c2982b1562d1647bb2dc10d606f99500bb485493f5768c8e686243f1922e9b3450521532c05e2e0b9fc6a02c057b6cac5a62e7326c18f92af10ecb94b19c9ac13c4a40bda69220002ad8e2980d99ace309024b28554478c96326b2ca329900a14f9bc62020cd2436c322443060437a290d75519494ffc2c1694811cc4c5f056a8fad86fb43043a0101292aeb8c6ad1ac50c40051e4ea6807334d5350961557c39e08cbe2dd2c328483a1f11beaf931240541500aba0b90c5f08dc15953bb07f8be2eb975001d8 17 16 6
private def block10_86 := threePacket 7 ⟨21453,241,466,2270,2,13,13,13⟩ 0x71bbbd1ea4d46cbfa0405c845462fb2c1161a971d3fbbbd9f1cc56c3ca2865b44f717b32f7d0a084b15ab36d0b10c33eed26125fa8a334c42e414db8b895c94399ffa928544a00055f51d47f12790619a97d7cc8af0736bc86022210585f011818a6956a69de128e8d5c6cc9dd46ae2904a92be635a31591a58a615943bfdc2acc7c2de1f66e2c6a53aaad0d653b4498af98907f4cf1c47a2a46248d486fead5b64894419b10b94776b68670e6105f6aefd3c52e9866b81a95aec4c9fac92444e626855dd12e5884f256360b41686983039cac7244d11366f21db0a52f4c77dbb0587e871c4eccf40c0040c58deb3712528b464532c980f9a74684bb8186660f4a6ec2d5b726f45d82c3977418080c0a5c5fdefda5f385c61702fd137995415139d7cc1cb4c4b1e47159ec6931ddac0c87a3d559628604428cf349503284a8ac2b2f82f1c8723f61ca986b4000a84a18717c5cbc519125af663781099710b41c51cd5a0ace3815c361cd0b32772618b40d207a36441cb59e76afd64c0a8d31dc200037d9d1594884c0280afd9856d075aae6911582da65822c291dca60cc18dea06403fc645c00006929da86fc6318938f1c264bdd289a5824a3672e369a9ee3a39ab99ecb5f4680a86a19515d6d462ab0772f182139355d15861428ca081e0efd25fb449f141aa5e86fc400 17 16 6
private def block10_87 := threePacket 7 ⟨21550,127,707,2031,2,13,13,13⟩ 0x82f056841cb510bbc4c05ef866e345275d0b20d8564a16b8810ad4201b1b8619000009332d91f018126e7c4d20c4d27024c2625708fef8cf2b4633a96218421280a52d3389843054ed65e53b731f208e08416f5c29e3d6cdb00d400061eceda8302cc923e994187f988cbfcb4f07500ba5334b4d6c720002861c797fc9194cb49f00bdc6884b0c31d28736820360791596c0fa334c2d87c00ac64e015f1b5a7662d78f5122ca5b1718c0607dc2bf598cf7f85e37100d006697fb0ed8bd0bfbdbe6304538ce187352e481a516195aa3fa2382b9b0b0404a632a7ca3df228037d17b169007087e8c6082801665739030896b2920ce0679779be8a0b4bce888443c5c4c4bc26634790c80acd38c2d51afad41019c262695847b207261a544b2897928a3884ad7ec82815d6162e1882c2aac5d40af9588a761710cc9d484303643c3cc2ac2b962d41ad8 17 16 4
private def block10_88 := threePacket 7 ⟨21615,139,499,2889,2,13,13,13⟩ 0x40ac48a318b5e0f747f044ac58534720004a31a191d530b972498801201de510d139880253a0d201d9573cafce548fe985c95860226be265b34418f0ec916c30b596ebbc552e1b048929612fd30c01060aa1559cba20d1296e0fcfde5ee63d418e231f2420ef56839fd8fdcbc0484057f59a42f00bf2b3c82ebc694394198b04b4cdf2b066512c51c2f92cdc3741f0d10e000024ca0fe2e110065a05aa07125df57cae391863175b24b7405683e4467440c02d2a55903c1912db06e829899548104bf5262e58341aed340f9cf116d2d18fd8a21a1a914d59f019c1222de7573a349602961cc2ca69213f062638c14206029eb86cbf7d65e04481f8acecd1a7ea4cecee234130154419c998ae90607d0a35e31703d5c544e400b2c1c77c41792553101b1cad211666845ca82c207828ad83c45d90509d74fd4b85445231e57fc67e22f326e1e513f17f186c42b8ade666b1105e00f4013d2ca62e3930923530919f8b6ac9a254c4bc059e1d7a96a84a42557d800f8338a3edd70b8845ec8ca3402cb57e2417120ca0504bea46a01116d64f8c7f00031bf2e40fe56d4b08927ebacca4261665186aa024234961635fd2fc1168698b8a5de4fa565ec4aa17d2cecae52e199458e2c6c8a02e23b15f57204281d731fb6de97d11dab41db10b05ccbc3d447cc0de06f27f08874614 17 16 6
private def block10_89 := threePacket 7 ⟨21712,167,566,2341,2,13,13,13⟩ 0x3ff3409b188b14cd26f362fc1ad1792b0d84644bd3f900002cea53201906257bc5dd3392b2f3c51fea357b1c5a2abf088ee39b4ea857d34c2e9e55895b9bda145485cc54c0ac14c53df0c0908a6f134587697789880bd4c5f03422d660771575c1311732688e5634c11601ce40846a2245d2836c24b28ae626b621536bd520bce67000a17c56e50a28524b2325913d97aea170734bdf49d2617616a0a80c629e285648993d702043acaaae03f05c5362bf7107aeeb22696a5a8906ac2b8c7d59d2dd2678c3dd14e30239929c5128bab285c8a13cf925e140003f50eb2b4a811450184e08dc180a169e2eb7e4ceebf569aaa7638d1f096b21c70010ae02326f956b6a3a1219aca130d91ad46b143ccdcb8865df05863041ad08fac80848be4d77c06b45e093313445a948f08a33ec26694f6aba98f008cc180ba91ed2e93688c0750c4a91f792415962b1a3497cd3d47b254b93a70b590a28766d38e610469188944ab29aa2d80587a40a2b334690d407e155bc33e224e3c01820c261b65282582e9c68135fd3f08de8958bc1025e28e55bd1b0803267831f83117778f78ab4cb7d7deb064fdeec376facfc236800154fc26e2acd3b821225e49509e94e936145c48b89727a874766c17042217653bf0b48fcb2fc07889514743c960a0ad607da56863d859d22db2591ff8190 17 16 6
private def block10_90 := threePacket 7 ⟨21811,64,532,2084,2,13,13,13⟩ 0x90da36c6a2bad0a2869fa846000000327120f85151989f60ba0b631a76e036112fb486ea9d532582b558b43e6506b7c4812325534efb43c3aea53419b858f816e49d14d69968e8062fa4b2109b148783c28ea999abcfa0e3e439e3154c80c2c6eeb00b27d99a14cdbb69d76ce443063514c2037c268b0f90eb86c562bc256334925439629d61926874232ec194f976da7f08cc80ca96d85e1e357a108891543b01ce919136ab254dbeb96a7190d764b22011cbaf107acc055922893c5faa2d0a825c24f28d9e6fea6d2375196597f0964710b08e1851956190cfe184a8f1761c14d5b7169cdbcbfb0a8e5679a4ad636eda89d57590156991478d9e9b4184e8f853587cc3dbb9fd0ca8b2d5d7c26a452990973c5d9628c7483f7aaa773c9b754c114f8d6e91453fe84956f91548cf2f0b2ca8515665ab797e298556aacb058a10f6868b33f11884bd60c445627ac38c30a23b6f86244201b439ae2915dc6019f0fff512d8c2da25f3e24111baf189ba433d309ab08a189071436b94644a1270b1ac298a443c57e89f9108eb528a6469f628e9fd36da00024f999d7caa97cbaeadb222f1db6ad62810aca04e2c99ad187cb084996d9ec8785c7566c75d201ab28880c8c546588bc34acd3c8ea6275af2b731a6a9c27b9432d5fbad6c60eac222112465e6a777165b0a384b130c 17 16 6
private def block10_91 := threePacket 7 ⟨21913,203,257,1899,2,13,13,13⟩ 0x9beba3dc1ed9bd8a23ee69dee252e931ed2fe0b299c815546c4aca44580d15b1d1b78692fd215c0a5142d126c7ecd7508383d0565cc635be376815886f960d47b241adffc98c3ec576c55e29bb81219b07315acc40e0c8ac29f7c55858e31bd8f0b65015003916e49788a92c9c5ddad86631130438234c6420068964f4786318d6485742525e89522831327009604599a199a8c5ad05c5822a85a7f14f8bcac126190919a9d2620bbd4b1481e4406d542aa1622d528b3452d8b709d84d8c336deeb784dc4d1832e319a3e89ec176c29a0504b49649509055783f802c32bfad79c0947ab8d1b04ab9a1d105e621054e1922c59907c64e706199cc58bb01e3815a4b8ac145bb2d04328052961ec9422d4ce205781925b5b1e182e26e05d717c92e92f38b58bc805982d057f921a8eed41169117453412ea8cb4ba6604c440400064a1a6ae0f85a4169b060710238d314d4c5a34dbc5cc2e334901cd0e8964a31886fcb916566ef35e4c5422aa30ee3641185c7008482c4b9aa99b0586e6888418d2c8f92fc3e53f40a782a4c431908b7270d0c583e332a2299155d91e0000000c4aa018ead6bde6a41aea9b67ecbd35bbf2708cb097a97e8bc95f2a84202fac9d8c646d9a4f0bd8564ba5511a75861f11926bd312d76aadc14c2082804cb0664451a06788330184325a3e51314 17 16 6
private def block10_92 := threePacket 7 ⟨22012,167,475,2447,2,13,13,13⟩ 0x82e3528ff8b5f0a7264d6ed42be0002a0a895493558aba74b08a751ffd09e656cdd0179327037e19018ae8c1c6d8a8ca2db1de57c85221d52c8a97c2eb954b3220e8ee0989cc4b146c84d204529ea8cdc7d184d047046ccc88a405735e7855620c2b642f90fdd5d43438ff4a88237519b621c1a0112250263c17f168e1550ae0a669ecd0886be43c41c22a228d7c681441b7d82a0deb8a22516671456833b29f32a697216552b24b04ba999b0d656ab81f611128e07b22d526a39b2cf78939831414453eb173900a9d83751fe188c9608aeed37121468856e459732c2aa933d1cbd4f4456244ac0003802de657453b2a02eaa66236d9443bc84bf4b85102e7f75359153931246813003a950c39cd750aa08aa65cf54b8f605ce2dcd0fb09c12d23359abebd2c4f4318663438822f40ee423a5c57f00f90234afda09b11650d6196083b0017b842495fd3580d0cbbeeccaba65d7c2161022ab2866c7590001cf8848d318aa85375246c7e520ad772c914215ff17804d8a7e225722e61164cb20e2e0d6cb1cb186e86ec3c0cf7864837545caa093fa327767e376940206d8478a918d867ec99bd11384733c407a018154e48a210ab094b2a57e692e568339a57a4371a115e11548d02d0909323d85401124910b68e0ce09c9645cd8a1189921bc0dae61226f73b727da00003f0 17 16 6
private def block10_93 := threePacket 7 ⟨22111,241,683,1825,2,13,13,13⟩ 0x97d9880eeed1c0afc64a62ef56a5ba340830105816e643d60b0a5483ae00169963d528b4efd850c1a17552c88450b871feb104ad423c529e33c82479019a8b9d3d010cd526143005b670ac8592aaa0810661645bab1e7aace9790c365c4e493324384e093069968440f639097b0df07ba4cbe75e3c9b0924d319217b498dcf44ccc02e03065b8318d832331200706f94352ced6e0cfddb74d80614638629ea6ea5880d916b5c1c22553948c6474166d41e00de2f2b7d941894f614a83e0b10a151217673c56b13133d131a9ecab97a9f56dccab815c0d858f908d8fa27c027305e980bca1e0c09d34e3c8715eba6f8226b08a71214f964cc4062bed1c021c1026a6253a372d58224d18c5a5401f0440b39a0dd1a16a0e99517f279525c190533c1f0861cb749c08426651c9423db31b27473ac500011d0b4cc3bd7b86a64fdabc0478b0bf84bc1713900ca00c8cff5948e4ca3415075b536122af19118859334c28d5240001505302bda6aea6ea4d20001780c5b20b5318d7205a3720c1800ed2ab45e2b5c197917e8edcc74cbf87b36ac2856154b1585c12da141c06304ecb2fa22111350701d405a32b71e914458852ef1a349f013f06ea65e81ac112acce880443d7550798374b454e4a7ce5d38bf63212f539b3c159ae4884841eb3160f919861e00c609933d92fb8f70 17 16 6
private def block10_94 := threePacket 7 ⟨22214,277,599,1713,2,13,13,13⟩ 0x6cb3a68410b6da08105a59d51346b9384d3361ce540e035c0ecb5221f11bd539c6602a130329c4ad7982c4fe8c5cce449d66226f843f816d2d4687cc6e957a01b826cd9f0f4c77d52d0da66b832553a5133d951327068cb8a615312376642120842da66d19b5996413aca98c15e92905667180d40e8ae1d88e42e193303403d8c19c9e25e655f4e9c6b729621a4121d9fd0d08644b87e36101e959ef127d12f224f218b18e311108b49d788643075b230b98cfabb62850d159798fb48fd642cd327986b240aa04d2dd08cdc1e9c6804e84048884c1e68a67c81600d833b12b012e668fc53a2e8b8a9f3e1355bc6bde5ac32ad61424e58c641d20a0dc202cc1485af10c18d220000b0858dad990a49f08f10abc62a54404a12762fb732b03dd67743f23ded0d85741965584f0c7e427d1613347d64fc2856acd55c2b02745a290de8f1d44533e9d29758b5a0c52bc398406185d146262902cd38944759bc506f80c08680b766069de04f0261350e0c609f169e447a2e748a49e0621600ca1131430a69f0c1299118edc320b57635f1db6ac402607c379c4cc23568bb19b0ed6c7c50260005cd921d79e38940d60a499713d3a090c8484083184f3c50a2cc3a1e000049180c3fe9f5ebc2589c3426992480261ada36101d8d883d100b30ca005643ba59c91048eab35455802ec 17 16 6
private def block10_95 := threePacket 7 ⟨22317,409,723,3063,2,13,13,13⟩ 0x52110a0590a1361e30c15a6497f1312f7b41521f16e803103a09985df0fea8fcf0b78aea5c60500301065a67529e8c9182ccfe51425f0391b0240de0491471c485fe6af386f821f52dd1a87f423d95ee96c96a19288aeea8b5bb604e4f9f0ac8bc33f818b03d934aaeb8ad742bc96058964620df07828d182f430226a2e895ccc71c8fe20c52047353a2486882ec49968819400b88ac48ea59c65902ee16825dc7553c1d2c80578120a0721571205cdc3a21d62f211ba121d619b444b609901b1eae45ff8166135285486842fda360438428af55e1cfe28d46dbf2902e5c1470ae1412c4661431fc0dfa6ae486c0fe10d2a4924a96b127100000e4a2460db0dd604c0620a72c8f99a99612af30319ec89e56de5c45e4010610027c1866c5258f12ec494880004ea2a74c4cb222d72b649f73f7981d908813eab2e320d786ab60b306d2a9f5272b8156c1878e44daf0be46c75ebc0580c029be8e7390e5834aa9fb8b25ca0851c59b439222ca1fa05207194d3c0edfd2b7b11a472154c64bb283239c5dc280924730e95bcc4782501f850330ab881a4c011f08710dc9210adaa0795545ac52769ce1e42e213cb1c814c1c369eccc7609340004b082fd1b3a292455a48d4e23cb9fb0cf1c0c818c4f8b0968b22f4421287190a91798e2ebaa83e40e6598cfd532a47b585c4538 17 16 6
private def block10_96 := threePacket 7 ⟨22421,283,523,2360,2,13,13,13⟩ 0x5a346a62bab33dd1052e5d992c483f304b60d18e92ab93b0b42a19c3741d4565d18d8c6af2f0d10a0960633856ed17b0e7c77b5c0420e057aae38b547de5c39ce0bbac6f416c108603647a1d7a8b569d1ec192f3dd98d8d2b064628c401c7323d1ac2f64e19f1723d51a0f4c2245800e25531183910b41105305b1af89bd8e5ec86cc2c6384694a6338545da65a35c59b688104f4b6120a10785f2ac9a2bf34673619e1196586300f4aa6e3371fe916e88e31524154fe0a390001b34efcbb0c3f80de58350ab8b5aecd2390b8d9b59b18f3315cd932d4646fe33006f2ab18dd470630fb2e1b42a6f601463653cd0cb83a34811cd0de954c463a404da3c3c00965922ac85af30b292336190049740b1ce62423801e55e916c8e248c47ce41c9c148cc060cb6095a2b6e61a6fc81712afd8b5c6e192e1eb46908774fa6837a65c71f2ab30c10c608616a5d1aa0e13cb09e64f659226e431a32b9ada9b7950e9f38f54ad0e2631a44c0a30f0cdb45c20490712b2a5490a8a1457ccbed643a62401b326a6e7b76e9371f68f1295ac6f036e66f25682ffab5b5de09115c746161faa514000000535501d8362f15af4360193b205ce24cae43e827a571d14389daa497231ea15adc9d4db8a43d6dc63267126592494a898b7484578083381b8d0a8a865c34ac2a8e49730be6e8ada0 17 16 6
private def block10_97 := threePacket 7 ⟨22528,4,697,2404,2,13,13,13⟩ 0xb0483a86acaa0620b34ba8804bc3ac2d4a5ea8ead5e83aad93ad394c648d35677123937a6b711a0ce5644424100a955d398c1f58eeef48a4b3092af0a8567740223a7192c95c6f458d88443acacb85fe1d22548439a69ec5b4260285681a4c40005690326233189284e05a6c565c4af4366be61e468aac431e22197f38740842ad21908a156f522da102ab3f89c49191ab1354332bf5ab54d064bd8c09759abf92ca9e8996791948ccabd62892806484000141a9ea31822792d7b111d64b7aa6c11a3953d0da99eb2e516e0fbd61b9ad117d37422a0c976c9207018eab118c74849b2b8f58a36ba3e7911a1644e21a1e9aa943dba076714513e33ab5e5b1246550da4c03ac29677533abd82a1804f92c76413031f54e30f49a247ee316a04d70994b8eaa8000c368b363246183d52a9b88dcbbdb8f83d074ac244aac7449a873e98ceaf091df0da9607ca3a8eecb540f82d36009579649af912c3119d7f60eacc9329f218935d6ef212216ca9047c6c66e6449710faea56c1741cd56a505b976458725999a9538403cea6be82a86c915f3235a1c3aa7886bcd19b0e804043ecf1c8fc6349988bd236e36ce252918d6e7c202084caac3903c36444699448b1c10fe0f356f0d09232ec3606944cf556509c99fb18f0880b7d93e933ce9a9e9d994ea760b4bf03a5b22d0a00e5c 17 16 6
private def block10_98 := threePacket 7 ⟨22637,1,274,49,2,13,13,14⟩ 0x83eca8a000581b2ff835e280041c0934000eb984895c4d11c0ff4840091007d603c4302244f2e000007d4ba05be0105a9e6da807d3034d400345c4706580417dd452c07f92e816f80415e78c9e0004868091007d5e74c9e00059d70f5835d5e75c5e03456d3a1db2a25d12a3f1b859c817a8af9537a6b519657cfb4c9019278517a8734ade3738ed175d8cba730952d8e8cb3180844b835a526f8a146d9458a07aec25707798329958d4456321549d909cc5a60d8a8664f5b8ebd39d815ea8b5e5574c815ca2bc14fb254539d4d8a1e58e5159edafa6b09a914019c917651f8e46c544c93b4bf16ddc7122cd5441409a0a57e385463a8526e850c48154f0d9a3b854119844a8573eac64328551c75b952a642cfb482c5e662b19051556a56d1a64f5c6de8d995e2e7931b0551e7329d794b38aa464693be958cd0d47e88fa3484e1635e9e314391bd6ebc5b903eaa2cc 17 16 4
private def block10_99 := threePacket 7 ⟨22822,16,131,4889,8,0,0,0⟩ 0x4020a77093c50346c1010200a502c0426207020101020060a8600 17 16 2
private def block10_100 := threePacket 7 ⟨22709,1,79,36,2,11,13,14⟩ 0x6ae1d1600197e000c05d76e87f21fe849839a1fd68a5d140014b2c6b21fe4edc37c0295efce3c00125b44e212e46185d257d74683a418d80688d20fd1a542ca13d3d6439a07d3f40ee407d21343ca07d3f6442a0fd1f3c1f238d6910cae0794bd4744042735879a07d3b6c3f603d1bcc31a15d73ca2b007d33d429a1bd432c7e87911cac31a1fe3cc4b3e2bd8d2800005d1cac31a1fd225c3da07d35e44c275d775013c11d5bf85f23fd3a547ba07de96c6921fd0003ab613133d429a1be380437a1fd8bfc2e00416318ea82dd3aa479a07d2e5c6ba15d4a4407c01d43749242f975a8de00fd6644df035d6e2fe700592d993a60a15919d0407d4c943bc029365c2042d12c042e66861cac31a1fd434c6504192f0420a17d75ed9dc0011a542ca13d79bc41c07139d4d382dd6dbc9e065d1c644f271d6979cfe00166b8b8f0e9753a26c07d281c44a1fd4b3400005d6971cfe00264585668c17594d6c0d132cc23a17d6574d1835d4bd4744041235edb00a91f3c1f238d4a2409611d4a987d20fd4ff411c03d1a542ca13d75141ec03d2ee41ca23d4b3400005d6d58f203de307c20a17d4b6006801d4c943bc0291a542ca13d65ec6c01f93fe84f035d70dc5668c1201c3da07d796838a07d4b3400005d360873833120643aa07d332c2da33c 17 16 6
private def block10_101 := threePacket 7 ⟨22815,1,77,72,2,10,13,14⟩ 0x1b3c31e2ba43e836cd34f361b704ea4fc47b0fd75ea2c00fa42687dc1f46710b389eb78e48b0fd21cc3de0fbd1b8d2c7f5b6d0ab02cfa3a23707e3e641de2fa3b68eec3f4eb73af81f26021e002977d86e9dc262c863c3f921a20d87ea3ae3bc0e94b447480849ad0dec7f62260ac020a4ce67819175ca0b81fa7b888bc1f5d695a58b092e214737e7f389361fa3c78f2c3f488920383f1b221af0fd49b408003a668902c9f52a900102e940a2eb37d759c3560e29410fac3f9a021e587e8ce216713d7a2886e17a3fa875c1f4ef705e81ebaee7ca069386c1de2fa47286dc7f48d10f783ebae46590494c043c005477b82f40f5a5e74b000b8a419f0fe44487d61fa6b98410b44a0114597ea55200205d267c3fe0fada49c800a4a010db8febaf57cb0013d742dcd1279e86dc1f4f9b0db83ea4ac6c90c125c428e6fa00078ecec521a20d87ea55200205d4c043c00529fe00f00f738d0db83f1c321af17d7ae868a03296f11ac3f48290f383eb4a0e910015c98e442baf330d1c1f563675303ea29c3bb0fd6a6dd20002e1322650f47210e383ebde440f07d758800011a3c78f2c3f5d668bb03e9f4269e11976f06386ba98087800a885f219886c88c03607d5f9c4565fc842867c7f5a507468009d143db0fc 17 16 6
private def block10_102 := threePacket 7 ⟨22923,1,131,49,2,9,13,14⟩ 0x4c603540a92f61e28fe4a5444abf4e793110594b387ea7f4ec81d487d272816adb5aa073d8017d547ca3f568d73807d23703b21f5a5d73d001298012acb52cb00001d7d147ca3f891409897e3fc01060f4000ed91c94c603540a57f937d80144c48ca3f4ff004183d3cd83723f8db83c69fd76f4ebe0a48a01e887e28005121f88a00e487d1c782b27f5d892f765d770569c0051451fa8fe4ea83140a5dc058500149f8c846448dc0ec87d4c603540a630326081976f1e4e07932d0848416725ce80050992028fd6a69ce8005f392028fdeab812c1061fd0d497d4c603540a49fa0f89fd225014ad350c11d28fd24184521f50541baafd7d800b8124a880baaee2f003eabf9dde1f087e4fc00b40f523717141d28305721f8b5c0849fd3150e604e4f4804aa451e483821f49ba058a3d75705d88a52e515ab7e65d456b5f991e2628fd258047a4b474c15aafd76c59b0004f640e487e74e42823f499334d801446872a3f48980e08fd3a9070a3f5a9e7368014b3496aff90791c28fd72cc33c634894052b4d4c603540a4cee0ee9ed2cd9d0e51485a07cb7e75e536f0f53fb03f8314a0472a3f499c05c97d257854aff51b328f0354c603540a8b2e112e7d4fc00b40f527e321190 17 16 6
private def block10_103 := threePacket 7 ⟨23038,1,79,36,2,10,13,14⟩ 0x2ebc8121fc85310e43f5fd718b20e8f661dd07e4bd4744082a0b80e00776010e683ea7560c204942187721fad663b00004f5a1b604e91420d934d8fe08121fad663b0000541701c00f264804609d6b2dd80002f482244ff46950b289ea13e1a92ed4ad008407a4d483b45f4d5719c8fe8e8a1c507d6065174002dfb06743f93b70df014bbc08ee0fd7ad881a0fd30702dc1f5b5913328691420d934d1a542ca27a5b585a49b52cd00002ecbb04190fe8ea07f21faeed89b0424f8b20c87e98a21ed07d4ad87f21fac0e9cd8005f3d06c9a74c1c0b707dbba511c0e2eeb8f941f52cd00002ea8d24d91fd77610d81fa8910fa43fa3a81fc87e800fdc83b1804837a1fa34a85944f589837c1aebbba07c0a1319462215c43788d41f4000ead8989d424390fe42187721fad60badc0064b820487ebbcadd80194ca47f21faeebe5282e4f9e20c87e9eea0ed17d4bd474408439d86f41f5dda92a03e91d220d07d76cc1a81831980e647f472b0c68fe91420d934d4b340000ba976824c9f499907291ec36c4294bd87706c7443c8487b45f92f12148febb6ac2a0a9246449a0fa43c83948f509d1bc8fea7fa0700493b9d16c1544e483e4e3529101f00ecbb04090fe38286d257ae4c07486362ff17497ea5b003401c 17 16 6
private def block10_104 := threePacket 7 ⟨23148,1,109,7,2,10,13,14⟩ 0x6269d78052d6a102c3f47100b78ae9f4430707d224838e0fa9890e10108b7424587e8055f9a4897d7d1f60fc52109acbf5e322b10009f501a70fe80ec33e0fad9b3b0c045e3e68d00148aa3eb0fd4d0405013a9890e101047100b78aeb6803962f901779a3102b9a10ac3f930f1659bea4c621002926d818e47c86b90ec3f5b831713169f041a70fe67483ae1fa78553402a63253d18ff487a3bb0fd4958000223a2f069c1f893611783ebba002019132f84de37aa0d01c00f48be05d9a680013a973176fc76e0fa798032cdb5e2f73d83f4ac60ad03e4c4870808244b031c8f5d240db87f277635b1fd4bd402c03ab401660b753d41631aea8b643b0fd00fa3e03627160eac3f46b20a389ea55065819100abb90392f8791ec7f93371fd87ef5507200014d08380054f5b86dc3f542504a8189f9c1ff07e2d5815665a957008007498809ba1f125e88a03e4f503400527800f1c1f4e320d387ea68403403d2ad1314a3cd593aa400543400d00eabc04cb0fe4f50340053d9d05c010522b20587eb5ba33235d448c8361fa449071c1f52ab1d587e91681cf07d394074e0faef586d0634fdf111b8e8ec41a707d8c705965fa9a100d00f505f1ed87f3dc69231fd784010015251b036ce38f8410387ea73240a35c 17 16 6
private def block10_105 := threePacket 7 ⟨23265,1,79,100,2,10,14,14⟩ 0x22d41ed07d1c141c507e1df41e507d606074e00160fceea0024ff43a20a14a6003401d6b64ee80024b941de0294f200b30314ac82e937d25640e523d4ff43a20a1258c21947d48541cf03228b40c932d83448d20015194430192301c2292fd5194061049499c16d4fd4f440041091acc18d15d8afc8660491c642e92fd608074b00160f91c9001608074b00127ac2592fd5a68ee407d4ddc1be02973b472a18183b821947e86e8a380010003a708814d983b90fd1d7c1f507de86c3491fd71fc0ab079301426519d21b41fd07d3fc84290fd4a6003401d4ddc1be02a8e984190fd8d8826650d74207c11fd6654ef60fd7c808113fd4ff43a20a14ddc1be02a49884790fd6eec4e48694ac82e937e255428507d4a3400005d21840d934e8d1c1fd07d481822e02945284291fe5018b8a19d2d2d1e60016b6c3d90fe45f84190fd494403e01de8e411d17e93408913fd4e181450417a283d91fee86c3491fd779884f04127342bd07d1c141c507d4ab409327d4a6003401d3dc421d07e270435937d3b21ad200145842cd13d213422507d3bec0c307d6c1ced9001e8e411d17e4b941de0296af4ed900142c83c90fe33f42892fd6af4ed90011acc18d15e74a43f90fd6c0ced90018afc2e92fe73142e93fd4a6003401d7a583e90fe270435937c 17 16 6
private def block10_106 := threePacket 7 ⟨23381,1,79,19,2,9,13,14⟩ 0x23304fa4f52de00005d35781da5f4e540d28fd48ec7b23f62a318b41d3c103ba3f9e7f21e87d4b140840f5da3c850064aa01f2e35e825be8014f2037c0a4ef410e8fde98037a1f4da80812d19b2c7b23f8c020ba8fd777c3a4635e73695092445c8723f473c0c69fd38901da5f93e71f48fd6c48634d7602f0de87e3d301861f5b4777c001323831a3f96e322ca7d79c81a83051831f48fd6e14eac005e6b0e287d4b140840f50531fc8fe505d022ff7bf205604133508d23f911b1f49fe6b182a35b4b7c1aa8fde9b06927f5d933a980940883ca7f5e5f8630fd2a904ea3f589c7818293aac7923f4ef04449fd363c7923f5c310e918d23703aa1f93061d10425dc06727fbcdb0ee87d0003e84de4ebf1ec8fe440c7923f5e300131914ae02db3fba6c1a49fd79b41d0396310174afd217044a3f4dec10cc7e4a7c7923f8ab80da87d81741401e4f0f21497e3e1020a5f536700005d79915a8069197174d7d6cd9ddc005b367770014b78000175f49450bfd1c1031a575f2c0de8fe371865a4b5ef11a83ed4a70cec648eab1e48fd21c03ba3f52471ec8fd21783ca1f53c80df0298d880ca2453360ef02a76850827f89dc124e5e4a7c8523f5d420610497a049437f86a60b293c 17 16 6
private def block10_107 := threePacket 7 ⟨23502,1,79,69,2,9,13,14⟩ 0x47d88723f93a41e48fd2fb89c41046d20c695d280837a3f53d920c8fe7ce868a1f9ff10de8fd7d1c11a1e5db922287d85d5e743f545d10cc7d7add0d83f514d21c9fe7d6065a1f651601e03d72285fa3f94891dc8fd4e28184124f421dca7e8d5cd523f5e7239380143849723f488c0fe87d3d048723f4eb606587d4cf48127f90741ac9fd5104188074c69408bfe853d122ff524f0f313d75883ba3f8d0809ab3d79a115c1053a81368fe33981e60f509a01603d3f884aa1f541c1d10a132003fd364003f1cbb1290046a3f48500fa87d4c103bc0a58693ae8017cfd022ff926d1e48fe96bc6b27f61a57790fd8f048323f4f500fe87d86a879a1fba3a1a49fd687047c0a51511dc8fe7604452bf5e600cc0314f448723f9ea820c8fd000241c6c488006cb4d21d83da1f4e8d1ec8fd21d83da1f648f1fc8fe4f448723f58693ae801e96023a5f4978072a3d5a387440a5def04f11d4b50744108b560c2c3d7971704004bd00ba8fe79717040049900f287d3f948723f52b701a01d3d2833e275e4a1d60c97961f6e0797fa9080057965704004f220f68fe47003ca1f5e527e30494c103bc0a9bdd1de87d4c100a40f50651dc8fe232041a1f538a06104922001b2d352ac00005c 17 16 6
private def block10_108 := threePacket 7 ⟨23620,1,77,17,2,10,14,14⟩ 0x63b428b2fd22a81ef07d75b042707d5554f27079440460b4be3b280ef17d3d380c507d25a025f07e48443cb0fd4b8000205d41a43fb0fe79043ff07d4cdc04809d434441b0fd1ec81f707d4ce01e00297a580340651e903bb0fe4ab446b1fd21c81df0fd23781d707e787444707d00034ff69133843cb4be41d47bb07d23781d707d2ae81b707e7f343bb0fd001d32d13979643bb0fe74f472901d6e08f2000964882710424f281c0029a0ec1ff029443050434a4da443b0fe4f983db0fd1ec81f707d7de450b0fd86608f40014c203a404126b00e723d4e2422b2fd3e101ff07d1f880fb38ee9b834b1fd504009003d6388f1f0064ce01e00294b1c04403d4f281c002a41443db27d495c31841d433445b0fee9b834b1fd7b006a6001228022707e4a9447b0fd2ad063f17186083bb0fe9cec40b1fd67a017a4996378f1b006631876600186208f40014a843cb0fe38e016f1fd90d800008d20b01d707e26b00e723d7ad87460296da81f70fe4ab437b4bd23781d707d448441b0fd36b81871bde9b834b1fd014f900881220823707e88147d33fd22a81ef07d34103cf07d4bd018801d4a7004d11d4b8000205d3c983cb0fe36443cb0fd24d016717d7dd83ff07d4bac03601d411442b0fd3d7108201946383db0fe79842070fd7ab4083108 17 16 6
private def block10_109 := threePacket 7 ⟨23740,1,79,1721,2,9,13,14⟩ 0x2ca4f4c4301a01d5bf029a6f584708511d20b0403a7977522287d1b1039012567727865d017831a5742dc11a87d61101a8304ca03e09fe830c7d27f4c99030849183041a1f989420687d329427a1049cd3dc87e18b8452bf488c11a87d32c48f23f4e3203203d22981861f482718d35d66f4912df8c120b6cfd30e0000174c900ef02a2e982930b584c58d00156fc5c8d792600d29fd37ac13c47783f0de87e15d04b2bf42b8dae0e929f48127f825a12e8fd64e01881e5d934509fd1730ec84e4b691e48fd61016600655d11dc9fe39347127f4a2601603d60d188a19849650a0fd28980580f5439100e9e7cfc16e0f54ff15735d02c038a1f8bf402591d614c04830432814e87ecf186927f52313b80010b004ba1f81a809ab3d48c4ee0004d651e48fe2e208723f54fe79600116f03da1f82f8086b7d71891f00c4c291ec8fd22f08f23f42f40e287d076846a1f48301dc8fe08e848a3f4e3203203d3a545d2bf88cd21c8fd4c0d2021241a809ab3f5cf44f0d74bf128c8fd22f08d23f589934c8fd307c0840f41da11a87e2d107723f9e1b1fc8fe32a0403a753a87938292cd4832af438e0de8fd29148323f4c4301a01d00084b2bf58315610a96c6d022ff41f811287c 17 16 6
private def block10_110 := threePacket 7 ⟨23860,1,83,24,2,9,13,14⟩ 0x522842b1f148a10ac7c522842b1f148a10ac7c522842b1f148a10ac7c522842b1f148a10ac7c522842b1f148a10ac7c522842b1f148a10ac7e359438812486b0ec8fd28bc2b297920a1e28fd46001344750b3112afe4444ce40253ca01e02d51b87ca3f9e2a1b28ae3e343b25f8ea61e28fe1f6c1eae3a03a0b88fd3b1453ce24edd07497e473c3427f52c001f03d3ef42325f9b2e0c08fe465884a7f8f3705f87d24543627f5ec71208fe789868a7f5efd58b0014c0473c1053ca01e02d437919aff541d00010957699f41f8e831e28fd000264e4e4f5d23a8fe3b2c1d25f54ea038048 17 16 3
private def block10_111 := threePacket 7 ⟨23916,16,123,4319,8,0,0,0⟩ 0x40181c800c041010100c14141c20040458b81820201701287c01bb50092700 17 16 2
private def block10_112 := threePacket 7 ⟨23919,11,557,4937,8,0,0,0⟩ 0x1604120b0b04105e6e0e063c16160218370b2521070f0c4c263e4610022c168f7954042800 17 16 3
private def block10_113 := threePacket 7 ⟨23925,17,1009,4889,7,0,0,0⟩ 0x7821414781029050304184880c9488120042ad0c45696468911a06840b358a020700 17 16 3
private def block10_114 := threePacket 7 ⟨23933,11,525,5083,7,0,0,0⟩ 0x8585884012703961684b762cb0620506070b5658a0218102022c4141614316340c7ae3e2c4b700 17 16 3
private def block10_115 := threePacket 7 ⟨23912,1,79,19,3,9,15,14⟩ 0x338032f4c0919c14247e9ea20452bf2e000f580133fe011287e143c0af43e4000916ac224e90259cf924680da9fcb4b002f42055c000001724a7011d85ae9b01a49fcbf4202e4484f800f3a0f522484091f9540806200d0e780634fe52bf08927f2a8e017e061437c1ec8fd129c0476165bea1ea80029f383e91fa6ba80e287caa1406401851f309d23f46cc01159f975b418d35ca70e08a57e924707b23f2fa5002418139b80aca4d1f2c0f647e530600680f254302198fa42100de87ca5d200d00e4704031a57439e018d3f9225021890c95180545e69e7f087a1f2f19819b08193041fc8fc8e9806f43e61ab014e1f30b507808d18fc43c10013ec61ed40e4944239424336483d91fa935c0d28fc8e780634fe5012036a7f46af83194f94ef00610489e960983c0926a03791a29e78040059386c1b4abd277a1181b665c900b00f246c045507a32f0128aee3d622004fe53cf00800b68c183b91f952d80308499f361f84fe5f1b164c002eb402895fa3b400f183ca79e010016d0cf08323f2f8302ec1e16d6c3dc8fd20cc11647e5a3002b5086f1583493f954c000f04ca4ee0c657ec85e03ca1f2fad81c50f94a7476b004925409343e5fe40064192f2984396fb253884c0a8a64e0ea4fe8c34020a5f2f890b1a0033ebc3e48fd48620f647e91160cec022f8705aa000 17 16 6
private def block10_116 := threePacket 7 ⟨24053,1,79,8,2,9,13,14⟩ 0x208c3da1f52da0bb82996f07923f93051ac9fd1c3c31a5754622148fe44c84331f594a3c8001483c8127fa61e1b4bfd4d0008c2747eb07cb8e3d888523f94ea1cc9fe2abc2fa7f558200f04d469c44a1f90cd1dc8fd814c2b508653a1a0d1e3b2439a3f501613c35d467c9323f93ee110edd7184f20004a3f0de8fe33a87932f543301c01d2b24452bfdf5f5040697a187f23fb75c144afd4ab407c0754e21cc9fe7788452bf4a3c3968016838572bf5f476141614e68613ef49250da9fd47488723f92110b297d506411c0f4e3d0da8fe788922601534102903d77b87925f9ef5114afd7d3c75832604a0ba8fe1acc4b2bf59453c48033b287b23f48397e606941687b29f888d0fa87d1c3c31a57510e1e48fe418c3aa7f400092920946587d23f86b312cafd50b4008424eca1ec8fe2abc2fa7f5e8004f11d69ec49a7f910a1ec8fd50cc07007519a2248fe27244ca1f531101a03d50b40084291152813493e1c33e27ca9f0b2b3d79603a4637a9508e97e90508123f52ad01f01d3b60634d792721ac9fd4ba400017531e2348fe7141eb800501905b83d4b0c2db3f90c21fc8fd78ec04c644b17072a3f7e003a46377ed0de87e4ee86f27f5dd673d90955fc860069da126c8fc 17 16 6
private def block10_117 := threePacket 7 ⟨24187,1,79,8,3,9,14,14⟩ 0x83cc17014179b08213fb7c8c0c209146384291fa44f83e91f955341620814b0c16d9fa96a00d30f94ba40000b937441ad1fafe5c23d0f97d8408f4f347388f90f97118f8400141a418d1fa71e82e9df950b4004211cb3424d0fa41384391f979042ae6b96654f8400272743270a96654f840017d384293fa22441e50f98dd867900337543b91f932f41fe9b1cb3424d0fb53e8074091815c2295fa4aa83c91f97e353500c184707d17fa53044303213a3c2560e17e24d0d0fb50b40042114484676012448467601124bc25d0fb267c2751f935946c2c11800c23d1fa3d884291f970e0f7c0017db87b503a44f83e91f97dd4a2624120ec3b507a4b584491f952fc15608144a83d91fa80d84691f900a7cf13911eb43b91fa91504091f9241420d0f92ad40ed2fa4e683793f97d481d23194b4004207b70dcf79001389836957a7c283d93fc4fb8221db950b400421153e80740924cc43593f9658879200166907d17fa3b241cd1f9560801e09c57e4f80101edf42550fa4c943593f91f3c3c91f966907d17fa75684e92f930942b26913b183d91fa2a7c16567924f41652f995880cb07a4de84093f996f84ce5797eb84191fa86181ad3f930942b26914d483593fa3e984191f90001252411281c2850fa41384391f9239c1d50f990f03d91f8 17 16 6
private def block10_118 := threePacket 7 ⟨24329,1,77,26,3,10,14,14⟩ 0x66302eb57cb8da7d1800dc6d3e8c0027e0844e0f99af87d33fd36580c387e7b570c741f2919823e2fb1bf418f15ca8801f587edfbf01483a26bc84368fa71a4fa0000a4f40f409e4a6f039c8f4a2808561f952b415804091fe0f783f1188102c7f47e581de2f93efd9b80d0925e12f83e8fc91f3c072a9504f46b979290931fd1de61e587e5570008013284487f61fa54641474fca84201d00e529b01000747cf88561f94af804403ca5c01ad8fe87bd0f2c3f32f58f247b94f341e707d41d612387e65af000023286983de4ba28bc1b71fd34781d384e909103143f2002bf48891211c13733da95e031824cf94106c3f2f6d04f46b984503cb0fd78c80838be40007ea8802a05817406a1f640fb38cbd680ce82051f8142c3fcf3534642194f1c168041a30622d87e54af018c12237e831e2ba94c840b1fca80e04801e5c043e4c00637e831e2bc27d05d500090fe0f383e9f9807dc3f2a0581740699df017f0fda83600308447bd077c1f4f4203ae1f94bfc03603ca7521ad8feba650d2c7f2fb6d7e01816db04079cd211606087e9fa44d3401494787563f9f634182058e57612783ea31a284cff2f1e8f4112148f03eb0fd15a84ae85054b10af824694a8cf0321401c0b903c96320c787e91cb156c3f2a7400ec09195400cd03da17a17f83e52ed039c8f47eb83de0f8 17 16 6
private def block10_119 := threePacket 7 ⟨24483,1,79,11,3,10,13,14⟩ 0x3a28b9c051415c7b24fa4b002da9f97fc51d81f979a50423fb850019015145b08d21fa2ebd1a27f9000268d2b154ec7123fa56588600514f5c0800595b1d0227fa40981461f9276cb7600333c86727f90023e846f179a50423fa3cbc52e29122383ca0f9405816e07a232829a57a4f884da1fa1d7838a0f950c00700397f72552173558802c2a122e81b269a24c849a0f952a42740b94c5c8b21fa30e020a2f998241d8051677c4d2dfa27881f271995b003027137390e423a495c8321f97fd0f20011799d0823fa3df838a1f93e803da1f950ac4525fa4b5c4328f977b954c091505c6f23fb52a42740b93c083de07a97c48321f950a800821185203da3fb7f651dc1f9328d0227fa26184e22597245f5a00148e036a0fb7fab328021577c4328fae9d06923f943f84040618b61292002461c8723f95068170069515cb921fa3b0c7b21f94b5c2ee0534aec4b25f966c8f56001e5681ca47a38784328f9526413c23b90a47f21f94f1018409191044c2eba57cc1221714f5c0800593edc8321fa3e1c8921f98f18d120047f4c29c12926704ea1fa3e8c8121fa470c8121fa627cd029f957cc1221717f68fc603b92f8f5a001a7844328fb7f6b30800124b04ba0fb4b980000bbe9d06923f992f8f5a0014d808521fa97c48321fa22383ca0f8 17 16 6
private def block10_120 := threePacket 7 ⟨24633,1,69,19,3,11,13,14⟩ 0x27a01e636d4ba241307e958e21d00a4ed1a18c1fba8c81b0040c89241307e940b21183f293212585793b881ee17d268e3630fe533602e00f28c7904c3fa28001de23cbf2e0000a854731f983f5b2a085c1f90003e98378a8a046307eba6c1a987f482190cc1fa2a682aa544c13003c03250eb21183f4a3f904c3f94f3c09402cfe7423317ed1a620d406294d88acdba3a587860fcd02c03e00e497c0af90f4abdb2f80f94ef0198048b984fd6000d422007042258c081c1fb57ac1360b8a8e43ac35c901604e81f29e78128059432c8c60fdc06e32f0044e1b1b98af67c0063c1f97d6c39e07d4bca0c101e680301e019248307dc0fa41dcf8607d270648307ea7e11b187f2ea52594041269851e07d1ffc3d307e50f610600c250510cc1fa4bac9e63fc8051f9413c5f7140d8ff5d360d4c3fa7e7c3fe0fd9ad41d20245afa1410d74568088c8fc7d6c39e07ca7ec18a018541311191f4fab934c1f955dc05004d9b281cb1465ffa6dd0382ac710e8052418087a3c512cc26703e9b6e20987f2ac801d80793f40fae01d3d9624707e5cbd7e480229f20c8c5fa225087610ca85004200e587354b00a6891b4ac05127484ee07dbeca0a808e50ff30992f485a02e41f9246837e1fcbcb64af03ed34110c04f24da088c8fa448c7061fcaaee028026644920983f47ab9f2c3f8 17 16 6
private def block10_121 := threePacket 7 ⟨24787,1,77,24,3,10,13,14⟩ 0x265a27144587d63fb1d1c37e0fb8ca88b61f954f42c8081822438e1fa954819a07a5624864052408500e03986504160b1420c4368fa9dcc7f61f95800140239408536c00250187961f952c00040b93f2c36e0fc44786f63fa48687961f97fbc1ac1817f90fc63fa45388d61f9263c4ee1f93a987961fa4acc2de9f94edc1880914acc2de9fa22b41b669c45f87761f97395fd0009391446e0fa3c288562f94f2808405973a5fce00a4a58446dba80a837e0fa97280a21794404ebe00142c87f61fb2c2cfdc371a0cc7b61fa8131c5a0013e5c38e1f94d988b61fae99c6963f955c804009943687b61fa4ef88f63fa56248640534c0406c07b3ae87b61f925e44e625b4a788f61f99a2400011973ac4565fa7e982fe1f94edc18809149987b61fa8408af61fa51488561fa4e28616f79565c3e80517a28a361fa392c1de2f9263c4ee1f925043de0fb003e7784a3e99c6963f9508c07403c7b941ac18144488761fa4c0c4ae0f9508c0740393a987961fa451441e0fc54693267f96b6c6e12e12b741ce47a9d906d63f9590404009b78588163f986d42dca193d5c1f20fa847f1e415953f43340612fe55c80f241887f61f949f03d027b44786f63f94f28084059268450e0fa8a3837e3f9731dfac0091a842ce27a3e588361fa77787962f8 17 16 6
private def block10_122 := threePacket 7 ⟨24945,1,79,1897,3,10,14,14⟩ 0x2f8005203c89bc0828be9e8310a43f2fd380ba09139a42696fd40064908fe8b2210a43f43c607536f96dc82000589ed41d10148c600fb447213201da2f9228822507d169c33b0f44cbc02e00d25f887b21fa2d503e90fc99020a28205b8e07141f469c86f23f92f7c04609d81840f683e4ef00078132c1688523fa2b843c90fc96200e78184e3810c00a666600082113a743f90fd00000e283e58d3099943216f037a1fa5f0440d07ca9c4800002480c08741f6778003c0993e188d90fd17e21ac8fe413403948f25b108f21fc29144291fd085007291e4c7901000b6e7203aa1f927d810e23185bc0ae92e40c207b41f27ed92a27fa47103d90fc976001a01e5c1908651f45f008ca1f9343c0be065b2529ea00261f806a01224908f720fa30c43591fd02b806c9a68c3108a4bf26e8816c0790d902cd07d9a1e0c801e7bb707941f62b542053810aa80e523d13c245487e4cb802380f2165038a0fa0c702350fc97be02304e61332044ff45d8006807957d87d700093682811a4c6520408b4657087921f92e2000005ca7ba0c287e98cd06f43f2c8d96b4019ca301cd07e1ae40de83e89d108651f26690070039069020d07d068013687e8ba913681765d800680795c2c8211fd33763e89fe4f20007c26203707921fa38e043002917e223487e8cf80e882889f006b23f8 17 16 6
private def block10_123 := threePacket 7 ⟨25101,1,79,1721,3,12,13,14⟩ 0x67d4b1207e580046a41c130b47b207e9c6a17485f935a011c01e40000b2827a267487207e42a00f680fb29f48120fe4ef70b6005102c038a03e84d807284790a4048a03e48ae072847a38e47b20fe4e10030809128e036a0fe8a891fc82f915e89c402044c2102827a5ed494a03e4f9200b00fd62947b20feda3404d03c168a46d20fea5bd0ca81f90a803da03e5d4d20c81facf186920fe4cc100000b92a0443223e8a5d1e481f95b8a03400444aa498043a017831a0af0a5d1e481f92a9821c1190d730598061741487207f831c0f280f938400c202444f60c4855a2de479207e4e10030809162d438a03eca501010061609487207ecbc00e78061338445217ecfd000f813171a85d217e874610c88f909f515001e4f8e1e481fa6a8444a0fe5a0c715800408301b21a64a4d20483fa28447f207e578d35d93a163ecf820fe97201c6827924483da07e4bf51108dba2da479207e4d730598063cf186920fe4d7c002021110002fa07e8bf633b032224e843223e81f811280f94f120240004e590b2867b4f0a024001070208105a135f48f207ecca509e80812d687f20be8e10218032109803da03e411e0ee80fa07901ca11e883807682fa32047520fe4d8201c003980ed1820fecfd000f81310e4036a0fe88d012681793e8003c0264bd118c85fa2a247f20be4c3800000b93a647920008c101008d38 17 16 6
private def block10_124 := threePacket 7 ⟨25263,7,237,2097,2,9,13,13⟩ 0x639800082814827e39aac01373ca000093925c528d6df332442f71971592b2092d561c9000 17 8 1
private def block10_125 := threePacket 7 ⟨25273,11,557,4937,7,0,0,0⟩ 0x422c4012e586130824b0a260c0960c405b2742c63caf08483422cf0b020448b1f9a08a00 17 16 3
private def block10_126 := threePacket 7 ⟨25277,41,1009,5217,8,0,0,0⟩ 0x3e5c4c1e2a065202024e4c58202c0606927e12364042297b00 17 16 2
private def block10_127 := threePacket 7 ⟨25283,11,525,5083,7,0,0,0⟩ 0x2c38334168610e1038b081c207130a1a9064c3909d16110871e2030418188061848713265818734102161008208c6b109e0cf01932c1880e3cc9e00 17 16 5
private def block10_128 := threePacket 7 ⟨25341,17,1009,4889,8,0,0,0⟩ 0x262e1622022c04120a022233110f0321370c0a0604020b11202a1ec82402110f022c0e0a281e021c200204264422162200 17 16 4
private def block10_129 := threePacket 7 ⟨25275,1,77,1723,3,9,14,14⟩ 0x2b3082c0613838063091318c40b1fa379c8937f940a4000119341c58b1fa76248937f994b016e051597035b3fa5eec43b1f96960c5a0133b6c3bb1fa1fa833b3fb02b81c70f97a0440b1fb113bd94001305c44b3fa30dc50b1f93e7802009933e80e34eacf1034b3f988cc06309146108db1fa7d0440b1f93598090079089027f27a308c44b1f9396819a063668c6cb1facf8811f2fa02901bf0f9356c18003149cc590e3a3838432321500103700908c045707a3abc2689313e400180f906d02271fa2fdc42b1f93d740a02397bd40d50fa3b9839b3f93ac80182a12a3c8ab1fa28b017f1f935e8006211241c41b1fa1a682ebaf93838063094289002e0794f3041b1fa307c3fb1f93f3802113127c81bf0fa309c21b8f93d0c09317123381c71fa0f380e74793c600020b95b1c85587a35ec22b5f9289002e07906d02271fa352c4bb3f9395015c8413b30432032c03c27a6b935e800621129dc41b1fa313848b1f9353804813111381871fa04701df0f93dec27a6b965cc40b3fa2ff06783d13128188039d0181c71fa23081cf0f935e8006211347c243e3a7fa43bb3f935e800621407781e70f93b30432032cf1034b3f9608c349061577c268a1a5f644a3bf937b01100e3000025b5f936f40c00c934b04cb1fb02b81c70f90bb02771f8 17 16 6
private def block10_130 := threePacket 7 ⟨25419,1,77,1721,3,10,13,14⟩ 0x72049561fa39504f70f96a2278412339f4616af93e480300fc63d80201e1808c7b61fa1614eca1a10e60f18173cf186963f942183140813a345773fa29f46f63f940ac00011934d01c24fa37a864827135f000c2133b388640313e80040099d4c03ee0fa30482de9f9062876e07c3a0417007935f48f61fb6a1a8740113574a761fa3020e365f907283be1f928a48361fb3e80040099581d3da87a2fe47961f93d7c1402390e101f671a32107565f92ebc630839025831e3fa30348f61f936fc32407925944f46ba7dcc8561f93bdc2dc05165649d61fa71a85d65f9289805c07b0fe845e0f969b90501530de05a649c2a9069e0f929404080610de05a649a34549563f93f400421312cc84368fa35b48f61f934a408405923d48161fa00002ce2796cec25c0f114001ce47b33d8ae809114901ce47a086080e0f9289805c079565c06815a32148361f93b4404009968248565fb3e800400992990a08692635484e0f92b7c14023971a85d65fa1c901fe85934581880937b143c6cb96b9c16e05138e47b63fb354030406127c818a1fa30482de9f907283be1fc360807403c38400c60912fd8cf03235bb208400133748f61fa3b347163f935cc16a06337a44368f96968f940d136947963fb63f815012333b47d61f904783be0f910002fe1f8 17 16 6
private def block10_131 := threePacket 7 ⟨25580,1,101,1713,3,10,13,14⟩ 0xcf386663f93948558061610434e0fa2a045268f928b802c07937c861827220847861f985b83a02795e346663fa6c8cff67f92c6808c0395fd46c63fa59a46c63f96b235740211b094b6eba7d844fe109371c2f407912b016665a6b1a89800940181e412163e49661fa28004068f93ea001009b24a046e0f951086b12e12d247865fa29303ee0fa05e83ae0facf386663f93f201540c167449a61fb5e0cff000132247867fa35c00f00793ea00100993e680000fa0bd84be1fc249044e0f9395430a08113084068fa5714d9ce3908501866995ce47663fa71c85a65f93a301c60817f4d0d63fa78ac7e61f92f8c3a0279237831213a31502e00391c281d85a10a5029e2fa637481e0f9347815809163248a61fa67b46663f9277010c59157d462e0fb3af00002a43f8801c18175d419e47a19e81ba07c07b019e47af451b6c03a12082ee1f907903be0f923f47e61fb379181c5430cd83ce0f907b019e4790fc856e0fb1c281d85a162b47863fa20347661f92ab81f046130682ae9fa38444068f93b6401009900006a73bb3e9812012327d01521f929603d80631d90abe0791b303640911da05b08b205e83ae0f96a2485612129b09d869211389061f93f201540c16a278aa22238707c61f92ab81f04617a2c9661fa8b841f61296a76412000 17 16 6
private def block10_132 := threePacket 7 ⟨25731,1,77,1887,3,9,13,14⟩ 0x5a7a0bc8e26f289e9aede3e377010b9ba7eb1fa35106484e2b8d4230024aea10dc7d04c02ebaf9694b5f4002b87929c3e8b1a0e883099840720917e551867f47e1886e3e400a0e387cb1e61771fa347c4371f279500844cde852058fe00c81f70f95af611000265f906c7ece3702712c90c411f2fa61cc8563f26e80600185bc4175afd149e42b3f905981b6d329c188ad7e8b5033c19094d805e0390fd031e3f600006fc3e4cd723d8fd3bee21b8f9335800c4225798d6cfe9ba2245b3c925c09e59310c81ce8f2b6b009860ccbf1e58fc84dc0ef2fb28389163f273a00082f0eb905011c873c0ff65a77752867f2d1276c08c4abf27da7d01c83b7079335800c42272f926e7e87720e78fc998c0ba0692d4c8563f666b001884531c3a1bfd3edc19f1f937403000c2312095c3ec0cc0f787d84ec1e70f93be80401379900d2cfe4efa01004e1d720a023b54882ee3f27070060a85e651e58fd935420406131c04f4d74b95aef6de8b5033c191140649b1fa68997e8074ff881348e4e0e00c150e67c11f2fa4c8c9963f27c28000464f741d2029120e3fb1f9034838e4f258c12395ec416250069849c1c70f931f05ccd727338c2ebe82d40e387cf37801c781ccf823e5f50cd13ac7e48c205c83c96d816f9f8 17 16 6
private def block10_133 := threePacket 7 ⟨25889,1,77,2017,3,10,13,14⟩ 0x2ba82de9f939d815012527d4406d3a37544565fa3308648272864c6364f937c80040b96054a362fa076050e0f937080dc07929d02ce67a5dc50063f93c0c000119349433a0835b121480011f3838e1fa29b47b61f907701ce4791bc47b61fb2520cf001382044263d9023844e1fbca786963f936a404009b32744368f92520cf00132520cf00113d60090131786c8161fa33b47761f90ac019665b3564170079325c1800c9716cfd61fb37c80040b924c4c1697a0c084368f933182200e12520cf001225f495697934840ec091841d1267fa5a4d0463f924a04080643ac804c183ca786963f939b414023b0b4845e0f903d029e57925c81721fa5fa44565f9368456b18118f047e37a52f07f63f93a600342b358ed0c63f9312c16a06160b49f61fa21b82fe1f94d2214002158e43be1fa6f445d6ef929e8e985f10c2021e6fa2b38cf032123f805c0792b448561fb09c0f1817125447b61fa68433c20093c0c0001192fa4a561fa2520cf001136d409c25b7abc1ba27927a80bc03c674b9e813120006d615a38244368fc34c42ce67937c80040b952246ee0fa2ac809a23a2b544b6cfa00003ce0fa330864827214504565f93a4809824103d029e57a05e09ae1f93c0c00011928f49f64fa3aa004213123f805c07931144368fa28883ce0f8 17 16 6
private def block10_134 := threePacket 7 ⟨26051,1,77,1721,3,9,13,14⟩ 0x36080740727cc21a884cf2410705885dc2771fa21a48565f2188069e664a351e58fd30b23db3f939582b9082e350bad7e8dea1921389d680182a139d40544f651300b81e4bc00e883111823bb1f939703340c87320648184bf633c19199ec5740913ba08640a440c8f6c7e56dc85f0009d723a3bbacf186967f31418ac1af0fda0130c194e83fb1f936080740726a0055e1e8bd926d8fc9d680182a43b7409c4b25fb19e0c8ca2601703cb06248b1fb644217206677410c8144d7c00310894e067801306d844e3f26f50c909c95b91ed9fd38d42eb5fa1a1049e1f278d00082e4ded25d8fd944c02e07929c0cf0024000059c9e8ee821902938d42eb5f93f4004226660c912cfe41a809bb3c996247b1fa3b388640627ed0098604a7d1bd9fd03b42370f90d681ce8f25fb19e0c8b3c61a59fc9fbc0340c95c644371f420211ac7e4e5c06300c9d9c4320333e781502461bd071c3e41e4073a3db0b23db3f93f0018418674c94acfe88051e58fd08f41df27a38408646445fc8f2c7e4a7033c00994fa37b3f9712c24c1f2ec9a28cfe8c120b7cfd180c4cb1fa2bc45d75f26be00188444fe0cf8fd302043b1f940ac00023229703741e8aed0f1e5cb6402ee1e128a48363f44e0116c7e499005c83cbd3c49b1f8 17 16 6
private def block10_135 := threePacket 7 ⟨26213,7,79,2109,3,9,12,14⟩ 0x68421f03441f42bd0ca3124fa4724d9600008b3564ee4725a960340493198c88908a458c18c9017079432ca726762f101a093432ca726762f129e00f802d4dd3593c9323018418473a1c51cb67f9d90685f7154309a23814099848d04008313a58e8808c07620d0c92d748a572ce7a1080f11940614728d054d91c92fe001078cd313893c935cc27882ccb4221d8934c00589c4b954891cb38f0300244b7d3b91ca3c610a4729a053e91cb2d608200855f14093ca2962830208c8c4302f22c74f64730d4a4300013958090544d81259ccb365800022d3908d91c931a84382c726011d2ca1708866324a6403400b7bf668e524cf217e03124353a4728d493197c938442788257893b91ca3198c88904bfe03800900007543281701c50ca33a49a772c99f3588092864fa472a2371bb0c933c85f80c4e963a20222c74f64724bfe0380095a848a5728bf18517c92b206180247462451ca6bbdf04f24d9600008c2e941000b0d960000890ea836c128e963a202162f8541f04b014191ca55e48a57289a54191ca2e651e4f25a0009a393c908d24f24b056f0121707d024729bf73f91c923308080c47717e13ca84dcc653241f61c50c9cd84934728c483a2d4130ec2f826c76e1ed1c8 17 16 6
private def block10_136 := threePacket 7 ⟨26377,1,79,2091,3,9,13,14⟩ 0x31f021c1c66fd8d57984da800005c98f032227235708600626f682788e4dab10cc7d178cbfa93a353c452bf664f018424552f2749fd0fc02250f92fd80e01226bb10c014989315cafc982003803907d051a3f66d400002e4a8433b1913b824291f92f783000c24e78f657e993038511c8f7c69c23323c8a04d227880078884e400d0b6d2dd64993f923888010c67cb04081446582d8391808c1e50f9bcd46018b241590e47ece7d13c35c9e041ded72038841a1f278800788842a00da87d1d503a2055388c13c4727cb040814ce4e060061b97a8517f92bb80680f245991647e86a71ec8fc9f2c102051331c7b27f44880fa47e448f39fe7098f03222723e582040a43878fa47e83840c4aac97ec070091198832a3f41c206255653b78740049f101de03207001ca8f2527073c185d3f06583d3d928c13f9388c13c47219309949e8ea81d1028ab5d0e700913c828b2f605505355edec94609fc98c48ae08356fc452bf26d400002ec0181da83c9cd80320cb0b1842a3f245a00b01e49731f48fd99ae0740933e582040a26d400002e47da144afd9bda09e239001838a4f45e78fa47e4f1000f11080001ed0fb36103e40a88c51be1ae5c6f144afd124e4891f933b812c9461c606747e4d0e66800197140e14e8 17 16 6
private def block10_137 := threePacket 7 ⟨26541,1,79,1723,3,9,13,14⟩ 0x2ac042a1f055808543e0ab010a87c15602150f82ac042a1f055808543e0ab010a87c15602150fa1aeca037f21d794dc8c4cc322c8fd053c1ed0f931780680f277310c0149cc710cc7c9f200160fb30402db3f28830408144a1a3ae8859ff81081212f3c632bf4dad87e5c6575b8838108688261c1a22fc7723f27678078264d4310cc7d1b7e4b91f985489cfba208407d43e8a622813489eba09e2395e0c6f32f457587872e506200610a1c1c0610913aac4201c470710c0c84e8913c35c94ee4191fa00004b2bf2a90a16802601d3e8bfd944802c079309c7b23f480c0e8814584f8810099d7e2295fa0bf850a1f46ad90e47e4f1800005c88a42b95fa44182040a2dedb5cc11183687f00082e01ed0fa697e0c23f26439bc054dd6b072a3c9a280c2091246843a1f4c5b0ba5be4eb200b150b1f27c13fa3b3086006276d81309663760aaa5d195412c08137e4274172cd991e47e831207697c9f200160f908281b2d3480c0e88144d7a0021089d98430032425c4331f27c982788e4c4c26c9fd32e67f5038 17 16 5
private def block10_138 := threePacket 7 ⟨26673,11,1151,5537,8,0,0,0⟩ 0xe7e24422c1616160b1316241610320ab57f1c101c3616641230b600 17 16 2
private def block10_139 := threePacket 7 ⟨26677,11,525,5083,8,0,0,0⟩ 0x40f031204600b9d765820164c0b212c1c0a1a0b1503140b0208169a32101c20062a521c0200 17 16 3
private def block10_140 := threePacket 7 ⟨26687,41,1009,5217,8,0,0,0⟩ 0x42a4104824050b18524c2ea03e0a5238401c060a52153d2618142200 17 16 2
private def block10_141 := threePacket 7 ⟨26711,11,557,4937,9,0,0,0⟩ 0x60b0405816050304820060d0302c06058140c100b010300802010240402038080606010501602008201a070100828160b02c04090582c2c020a02404090102c16031b01c340a4000c00 17 16 5
private def block10_142 := threePacket 7 ⟨26723,17,1009,4889,8,0,0,0⟩ 0x22222446180a1228351164101210881c06506e1a44b0222e16441600 17 16 2
private def block10_143 := threePacket 7 ⟨26764,11,337,6081,8,0,0,0⟩ 0x313120202072c0f122017195c2c02260816061b8b162816162c84169230362d070412040b00 17 16 3
private def block10_144 := threePacket 7 ⟨26652,2,79,1887,3,9,13,14⟩ 0x26f8a04d140d509743c4e0710806e19b803803158206f27e668c8d620c4232138929139296100a3dd074409653601700c7aba164bf912d64391f10bc0ad44f30598854fc898320c8f882202251f32d40cec632db8027852cc4328c8f8977403407138a08600547ba0e881256f357f0549ee83a204c0e6031a4e59900d24fc4eb904f118c0ac2740c28c543761e27ee00788654d488e80106b417d1f12de40840e399f0474bc8e282180149e922786b173f48123e673a00002c4e403e8bf99ce80000b10e581ca8e41fa04e6a44980016038b0db1513f2401da303e278d0060aa58e00ba8f9338a7d17f1352021c1b24c190647ca1714418329b6015a839213c8323e64c000b01c58bb174af93a5e23547131c04f0d662280d24fc4b5601f01985cc8aa1f161583100f308ba6b63c8e510b60249b6c19805939500485642cc1db0be4e0410706cb7882e95f2051849a1e20b30365a45a9310cc79310a8013f13ae413c466655038c7c4f3b02e84491701dd1f2240c7b29e24df1409a31214887878aace4395f30c2ca6e45243b08f43c8c532648f89ad40610895d6816e1e400006f43c40de0ea878adc68413f20d104ea1e25ce80d00c49e31fc979147840d0f138ac03c12399f0474bc90540ef014973a034030 17 16 6
private def block10_145 := threePacket 7 ⟨26809,1,79,2017,3,12,13,15⟩ 0x138a1e1197233a00c202444610fe40fd1c6b1308eb904cc1bd03f6d12550c078402e075407c8bc51f481fa36544e8023487244924f68ae08fa41fc8f1800c02b112d28a903f406d046a03e40bc07b407c89351e481fa2e267c107f23a600300ac4048079407d02d613a81f91d2404a04822b38cec0c886610c88138b6b52ab0cb901701e501f428149b20fe46d310c001885782bd02e3204800601722b58cec0f486d310c00188e6d04f023c167003400f216c843223e866292e40fc8df200000bb1b322290bf233a00c2024c6520e886b88e0c00c82b118960b300c63a6018003046d310c0019184d3fa803917dc0c201222de53221fe994f0d241fc8db502602590cfc21911f623f805801e5ff290240fd8da900f00994bf44d903f42ba82da27e4bb544c00048aea0b689fa1fa41de0062874c0600dc42d20da42bd8acc025823912983f903f4330864409c874324a804907960e281f905980e508f23f483bc00c8428028c0fc8f33028009c1cf001e0132778c67a02a861e92240fc8b1000000b913a01a10db428647b217e4954223a2f0b2bc08e82fa12d28a903f23e940ac0724610886447d8dd201202bb1f72c9515f238dc13c08ec4b4a2a40fd0da6218003200001e501f239607e00005180898475d008009a867917f42e40d72382443223ea085089407c8c400380091120241903f63aa003e04c443a90a40fd0d9911485f8 17 16 6
private def block10_146 := threePacket 7 ⟨26964,1,77,1815,2,9,13,14⟩ 0x3dc8042264aa72a5a7e322ca363f4e2d13d35d390c7b67f8e5b1d1ddd3e80214244e7f02712f36c80c6124a1233c00b32084c802648c2458fe3e005e4424b9e02001f2818a08d24f4201004d8ad87f63f8c5720d8fd29202208c659b04689e1a5022f3f4fcd00008d7cc81521f8cbc085bad3dc804226ca7f2158fd34381740d4bb40b7cfe0bf01ce8f83062158fe345c6b6df55738a900157104371f8a7f1dd8fd3c0414047ca1321d8fd300806c0f40000c795e7f1c7b63f4c0201b03d6bfc3f6e38b0b1e58fd3d8803456422012f87f34381740dd8532658fd2d883a20c4d8c19213a3d3c6d67f4f1f13d35d2cdc7b63f8b7b2858fd3dc8042264a8b42d8fe1ea826e5f451615a34942703c00684a00cfb7d36c80c61248720e38ff36c80c6124cb72258fe3ef07480a46422be171308c7567f94ab2ad9fd272005c0ff3681a59fd300806c0f5c0c175afe76f47f63f4ebc00105d1d1846e1f8edf141f9d3fa4498635fc13e9bfe32cc7763f8b9833c1933808130945e9906a87e21c02cecf41ba20387d2ed02df3f838c09bcfd375422e12c3320db9fd3af0004175ab71a59ff300806c0f58271fd97f555e2860049940628fe2f0c7f63f50070a98932818a08d258568a0004 17 16 6
private def block10_147 := threePacket 7 ⟨27113,2,77,2249,3,9,13,14⟩ 0x34900365524be8fec7c8108133878bd824221331b0844e3e266581702049e633c18d16623eb1f1313018c02260ca44dfc87501178f9140416f9f2c6d86967e26e700d03048ad2158f99c9807e13939903c1ad45ed0c909a412843304592741e70f16ac9ac6006fb8879c3c49b00e882c8ff22bbcf228082df3e26330600170d350498b583782371f1395c6b5062da0906c7c81f40779789cac2500d93a244371e442a1411a248a40e787881982370f23954a965e26d80068ab0db913f1388f5443578339bc560d6868d06000a4af60eba29023826f0f134280041624988f6d7c86ec11f87900444570722180cf001266681389449ee33c1e50e8024f0f10684a724563729f8cfc4bde08806ce3a811f2f200003ee3e270d8000444bd910dc7994500020b363d41521e450105be7cb1b61a59f886e81a886964c82ee3e66d803082e4854282345987207608b51246b67e20a008ad7c47020f78f913dc6783cc05c057e1e471d0018828742113878adad1600012858fa6fe66e000844acbdd25d8f895a02640092dd4ad67e66c58ac0c4da12101054b6140360711fe45779e477507800b03ae0ada489b6001a2a94f7465e1e669a824c5aca020b7cf8e87416205929c47567e662305720e47e20628f92e968dd870 17 16 6
private def block10_148 := threePacket 7 ⟨27287,1,77,1815,3,9,13,14⟩ 0x70305d6bf679b82808ecbb40b7cfc940c504691402c5f6ff661881204e4fa4449bfd02941376793f340002324d98fec7e903b10dc7c9b201100e172564921e4bed878e4646ea5ce0b890a04470fa58496830f261881204e46aa215a7d3acc0b90793d001502465da05be7e4f5c02612241168a20410e804ee3f86c60c909c9e0f073a3ca4060020b913d81de5f4ae5461c0240000c795cb2961973fb401801c42284e07800c909c0f001884841ef0f926684371f484e07800c4f8302f84a1f9a0001191e9c7963f4539880f4e591744f8019ce043203106f829eaf665b912c7e75f001a065852c1c70f9375422e122f1388ad7ebf0c0a5c2c96c41d106181308763f4e0ac20c7e8d0f23d8fd3a4c0b90793584180192e3ad67c64cf40054090c5220c907a3ef07480a2803003884f7f407fb2c986204813968152a6ff47de0e90144fa0085090917c11f2fa2ed02df3f27e6800046450e4bd8fd15c63db5f9272005c0f2029071c3e9dd1429bfc82341c727c36c02b01025240441188c8608bb8d38f44ab12a2848cf002281200808856ac2459fd02281ef0f939ec2b4122bbe928efed0240101109f783a40532f040880f715495075f0fbc1d202897b40020b9618c8d63f473810c80c5b8f21201c94962ebdf8 17 16 6
private def block10_149 := threePacket 7 ⟨27448,1,77,2245,3,10,13,14⟩ 0x84fc2721296ad825c081c76023e2fb515a35600b21a47d63fc1a38bde07928dc06c03934944368fa2c248961f932a00302a339400fc14100001b669b3e781f040132844240e148b482797a04201de2fd36b80982412da46b66fa50247363f902503de0fcd1d05606bc39d00901343cb2378214387c000119697e4461fb387c00011921447961fa5de48d61f939400fc141c76023e2fb36d01840c127c8cf03d220649363f95d3e34400185d46e20cc383874805233088640323b644b65fb27c0080039705c8161fa6f611a01a27f849f61fa03304e625937540be0910d201de2fb36500400992314406d3a22749361f91ae46dc13938387480522a948f61f936241402393bb83c003228182de9f9373804c1812160a086922f047d61f9206805c0793010864322304025e9d9db884d0a192534a161fa3bb83c00312f7c630839383874805339400fc1412160a086921e001ca27936d00342b35e7a338009371004213307b845e0f950c23300015ea48f61fb373804c181c76023e2fc735cfa67fa61a47961f939488b3b11c76023e2fa383874805139e83140815bc48b61fb0378d0847169785d65fa5bf44565f9387c000119c76023e2fa708d0a67f90484b7a0011aa81f20fa330886403137540be0917f849f61fa23e49361f9313c08c138 17 16 6
private def block10_150 := threePacket 7 ⟨27619,1,77,1987,3,10,13,14⟩ 0x6583de0fa759483a4f96d186151b164dc4b65fa2e8825c08227a822648a6f64d561f930301880933fc03c003104081b669b3518c94d21307c08405938ec1261732bc808003b20701021b93a501501243c8400011b07e81ce4793dd80901310b605ae0fa35ec5e6f3937440b808995ac16a19a384c4368f93d0000c211371086403274848361f90cd031e279654c7d61fb41181440f1365ca761fb36a80302a11bf83ee2fb3b4004c1816d805d65fa5f0c8361f9624238200965052ca87b0a9ca72231329483803305a836e3fb47a4fa67f9395414023b2c202de9f908281de2f92c581ce47c26a839e0fa40e00402213b5c0be093325c7d61f93d0000c2143c84000119316c7961fb2e1409013b32f489c6b92e1409013c391022008119a08561fc3fc03c00320d003ae0f955a237a001338064827237ccf869f928646b48393c407480533df0314081cb6823e2fa953c11e26938a80362b1227c7b64fa8da41d24b93ad80342b310681ce47937b41402395fb83a20ab3c8400011971ec4fe97a3c40748052cb6823e2fb38f04080e470edfa000972648161fa3b1804213108b90cc0910f381ce47a419c6763f911e83508743dd80901343a746308395f050267fa2ef93b69f935381dc05130b81fe65a3d7c4368f900003ee0f93418864320 17 16 6
private def block10_151 := threePacket 7 ⟨27799,1,77,1871,3,10,13,14⟩ 0x8ea94a67fa3afcfa67fa2738a08691391c09c25c391c09c259640c8b65fb87b45606bc3ae02200832738a086913e5400011b61cc4565f965023ce0093e1074805229bca964f90dc035e2fb61bc29e37912fd4da1477e0d1328792eb406c039cd3823e2fa3e107480543e1074805144d80943a135e88643233c90098241399004c2ba344c7969f944b04da0e339500dc07942e41a05e1cd3823e2fa3efc4b65f973da4e420138e08640323f783c0d712fe40901392c381c648a38e0864031439c00c1913d200680ca7b748561f9295953400338e08640312738a0869175391a01a22df02de9f93714470279cd3823e2faccc06963fc2da0cf03d10370874e0138e086403235ec8d61f938780302a18afc4368fa5f1c9363fa200018a0fb0550b385f12d8c7961fa12502be3f927d1524b7c65223b402341903c003133480e40932ae84368f93c201501233d644f46ba84f54863fc6d270aa87a000031e3f934a46b483b41fc4b65f9101031e1f9cd3823e2fb09b04565f9234817207a72050aa879715011c4e335fc7761f912601ba0793d0c65f5db73a8334064607a3a2009cd3823e2fa612d0760f93fb0040223cd611d04ea60ac8d61fa221030e1f9439c00c1916f505d65fc7394946bfa2b5c8561fd3a100040bc32001880912738a08690 17 16 6
private def block10_152 := threePacket 7 ⟨27987,7,79,2245,3,9,12,14⟩ 0x5c148a57217052295c85c148a5724798a7409128185b6728bd85693cc5c7e004f243462e343b2a644f414a02f9c13ca5afe045f24a2c00008b1a95f04f240ec10d6c928185b672c89a10e43100003659a8d754594c933781b01248054391cb26416403cccf12295c92ecc64012ca0616d9c9354c27882e3852df0da33090c000cf440a00c140e496572ca3703400b31e4bc7c3b1d811d2c8 17 16 2
private def block10_153 := threePacket 7 ⟨28053,11,557,4937,6,0,0,0⟩ 0x19659619058438440618a5825162861164840825941164824040841cb10904838834318428e4827cb0901021442c209e2962d71902140842840825a8602a0251609e116294084300 17 16 6
private def block10_154 := threePacket 7 ⟨29153,11,557,4937,6,0,0,0⟩ 0x921011425061820812c611261a40610620e30a5b4290180 17 16 2
private def block10_155 := threePacket 7 ⟨28055,11,337,6081,7,0,0,0⟩ 0x30b0a2890f0e6858d182848b0c1c20b02103820408804105902116291160458f0e2604104200a30458486030620b333a3c0962c0c9920414584241022b101cb0f061128308440c2684010e84b2600 17 16 6
private def block10_156 := threePacket 7 ⟨28059,7,557,6067,8,0,0,0⟩ 0x4620064601091c4615070e0e0e460e08b307de1707a40e233f15a80d00 17 16 2
private def block10_157 := threePacket 7 ⟨28063,17,1009,4889,8,0,0,0⟩ 0x1c22ad59127c44225a0c160c140244063e1a40330d0e12231051040656661a00 17 16 2
private def block10_158 := threePacket 7 ⟨28097,7,1151,5511,8,0,0,0⟩ 0xe2a380e2a0e2317600202182a0c12641c8c0e341e021a1a2ab82800 17 16 2
private def block10_159 := threePacket 7 ⟨28103,11,525,5083,8,0,0,0⟩ 0xc150b50080636484622220e08021616400e180628142c061008400d070824168a04020b140304161402320626240c0a1040222000 17 16 4
private def block10_160 := threePacket 7 ⟨28223,41,1009,5217,8,0,0,0⟩ 0x2c10164210fa2e7662520810401c361c30180a202e222a06143800 17 16 2
private def block10_161 := threePacket 7 ⟨28051,1,77,2091,3,9,13,14⟩ 0x373c497974b2f90acfe5c926ef80093fc0eb6da314c4371f211508ad7e4ea81d202901881d70f93c40040442c6188ad7e8ea81d20288e30240fb432e44d4632ee8902c7ea48704689d1d503a4052327886464211f94e48ccbd310dc7d154016f9fa33701ce8f26050018845c7276d8fd9cae27e279c9c823e5f46d400082e58fe905009b96240b1f92b180041727d58aae3ece6f02f848951404003a22d005c0f257700d81e577f2658fd15186783d139a004c308737817c244da800105d41c2bc9879388c14047213425c818a36d469bfc9de400e21112a04ae3f416903fd965b1a0a90b8923c20f2fa0ea0d763f275c80004643901af95d9dd205209b8c647367f2165039d1ef2541a59fc9cd00261837165426ff256880d80ece400d1b6c9d720001196be05d6bf4c1289084e44120d443895086783222a6c8f63f27270068ac4d762190291cb657b1f929e029e7f23fa099c5e8aa00b7cfca0e004813436a000417278ca54dfecd1207d840b5f02eb5fa59787d63f26b48170230ee902904c9aec43205227cc9f69f50e0886e3e9ae94c9bfc9a840182a1285022691454619e0f449fc25648891fc67801223c8a08d2c6bb10c814cf020191b99b6206407900003de1f645509dc7e4e2c0540929eb01223f0 17 16 6
private def block10_162 := threePacket 7 ⟨28220,1,77,1815,4,10,13,15⟩ 0x4eac1bf07c48030038421140c50434885da05bd3f4176816f4fc46041773c83176816f4fc422f12801a81eb804c120480f8d6e1f306f8972030402406fc1f3444a2b035d068f0018423172c04d11c460100d80f11d1443202885cc19e06451a4803a01c45031410d2210de43b0fd461881202714c2e0b50cc8029071c1f11b644321910153039c8f10a2cb3603085d3902c3f207cc0ff32c8769886d1f1178204403cc65f91ec7f11f9a00008ccbed886d1f533db2280020780828047114f01a344c87de0e900a11f9a00008ccd8aa14cff5186204809cc5da05bd3f21c9e4ab0fd127285cc5d317b400205c4f6a90ac3f3186204809c630726b917235e646b0fc4803003842138182eb2fcc7640c932c41ffc07e0a05240a34cff2115641b0fc4618812027314fe3bb0fc47808280471848c3eb37c81c604dd3f1035c0db34c40e205ed2321a0010b3ac45a988c00a31d144320290ec323403411e7a2b018d07e68000231184e41b0fcc68702e80d41e443f200044e3916c3f21b1621b47c4b59486c01118b021b47cc1ef039c8f4200c00e108ceea02e41f11f9a00008c48baae815732048020110478408acbf334408e500547de0e900a2033820f07c419806fc3f117f818f1fcc669851c101176816f4fc8491093c1f1072016733c416a039c8f2000018f15c45a52ba4013140c50434847f60018420 17 16 6
private def block10_163 := threePacket 7 ⟨28435,1,77,1917,4,9,13,14⟩ 0x37984201c43c68068191cc8023e5f309001ce8f138908640a23d587480a10bb4a7246122d049e1f8353086464332f8074073cc086967f435304b6bf15a0120c013082060e1f168ea4ac01126d47b63f200005d6bf532f8074074371c4f4d715c5c9477f22d382df3f12dfc06c07137a49563f22d382df3f142e400c3233084a363f13dc80806413d587480a3093034f3343d9c000231804421f1b2353086464235308646435a091fe0130d3041ac1109401de5f1cc8023e5f42ff44371f659d52cb0f140a85d0481649809a47234986484e13a08138b2182f43ce1f32f2c0902733e5c0a41310f5831e3f3061849e1f4223844e1f138542b41232dd4a163f13d9c0002317abc8563f33b700401332680a08d222d382df3f30d001de5f1344851e6f33c680681916f744e7232cc644fe2f109401de5f36a348d63f12e7006c0f47681b2414128645b6ff258dd0867f264614c20128481026ff63d587480a28e5c7178f2278041e1fb76402e42813ca46d67f4167029edf32dfc06c071353086464359864701232d548967f17662d40003552548e4b138304202e33d587480a52b1836e1f13d587480a238d5426ff22834407a77353086464135b48563f740240b03940a30456bf134986484e226b0cf002159f646c0140f5831e3f136943c7970 17 16 6
private def block10_164 := threePacket 7 ⟨28671,1,77,1897,3,11,13,14⟩ 0x75ac7f60fd15e23bb1ff56e848c8018d21ca0800915d029e2bd9a1e0c00324f6121d87f613203bc2f934e8648139f2e41521fd0b6f02200f24e019e00126b208160fc969804000ecb4129583f27c0082805135808641911c7043201445c207a80f61ef055c4ba38e086402900001c703e4d0f06001927b50e9005309501ce23e07747ee0dc4cc80ff81f65c400080b938e08640299ffc1210394c391859ef522688bc2793ed001c1099c704320144fd00240262461099c17a27048760fc95d85920484d1c1d21aecaaea91c25d3dec00008e18cc0c4025414811381f66ed89e86bf26d0a083489a1e0c003313c64895882cb34a284bb2c403a2032171000202e63c307489765a6010003b2700cf0009104291b03ecdac0cd00c2558059c2fa2d18cf01923cbab612de4f9a003042269d0c902725b0cfa63fc9e1404c09049c033c00250bfa64c7f93abc14011e07f031b13e49c033c00245be086c8f92e2000405e71cc1521fcc9c033c00228c000e82116ee85d62ff8f307880dcccf11f583f31479ee000327048760fc997007202465cb08582546d0a30c3fd31981880489c7043201489b42820d24774878ccbb3ed001c10a94ea8131fe897601700f2b57243800139b443647f1c704320154cd201d007aaeda8f497a3e944b62fd3d7217727eccbc05d00d2fb08aa4108 17 16 6
private def block10_165 := threePacket 7 ⟨28904,1,79,2109,3,9,15,14⟩ 0x27a42849fd1ac810c0148438023aeb27fc8004191359021802a321a0734fecfd800584624c402cd27caa6012687da24c00a8b0cd6408600a874b03a2051384404f11db10a10a57e419001da5f886e80000bc0c580c68fe1cb400c8324d6408600a67df001e22428f00e7831951c05b67e50c004f84f2547016d9fa34d41d0ddc9fa40138c90b0b008c2723d200ed2fb410c015180972c12315e83a001ca8f2cce929900135a412ce9db3384a6800400003aa1fc470050269482cc0e58ce974a0100165e8e04d3b744b083e91f939100ad1dd84200ba5be4b9204f0d72df480e547b88983e50061d8c0010845cf601ca8f40a901558790c580c68fccaba2c45ff1d740fac0c66d88300c59319819113b845a14dc8d1d74297a2487708151121aa6012687d95b800d01ecae508b23f20c800ed2ff6618946804832003b4be49f203aa3f46ca8269df975d09f20309d2c0e88148d6408600a838440c31f92e48061048b8c0233868cee00018426547016d9f9926817235c91d819d804cc6606444e25d68359dfa6d9c340cfc9c98007c4c4d6408600a6cbd92880015c7c4009fd06a803951e562212380166b204300510b180ea87ca00209657e873a038a3f271e00182b4022006cb4cd53009343e898e03ca572116853723323802813489c060b91ae54310852bf676b8050098 17 16 6
private def block10_166 := threePacket 7 ⟨29120,1,77,2579,4,12,13,14⟩ 0x32246381ae2385141034a070a2820691175649b13f224c621e07246600e900284bec10200e09a1e21b11f33a2009004c854a0440071085711800528aa844701f222e02de27e845c05bc4fc8a901920271956c063012322e02de27e4d18a94c3fd0d505f058f935148d0034226e96a03866c074b10000467e07d871995de07601246fec9ae02c854e8ac035c5d0558987f933ee9a512f131980340ac2668800008c85ae08f82fa3b5e31d0211275c28e020657e057042118d95bc85788424b9208811abc57633ec375083c07c984310388799b6206005130ac851e0de438514103490bd710d88f9f15805605217b7439a066661d828011c473745581f998cc01a056133007480144b0b932c0fc46dc15f078096ee19f0c7233007480142dd93970108c7c347d80fa19e0006042130217f00fc2c880bac2fc973f10d88f9518424f01f2330074801424eb851c0405e8940987f984342b40d212ad88640c8664000980c04a901920271117016f13f100001ce11e25c710c80288a901920270990002603031cfc91607e410105dc0fc889c33c0320a8f493200112e38864014426403bc17c470a2820690d18424f01f323a406c00e63851410349405729c823080ae53904626f78df80022630013012106cc017007a99803a400a36f73cd8004638b19e0008a8c212780f9322322303f136a80d806420c126f8031086b1ed81f999a20000230 17 16 6
private def block10_167 := threePacket 7 ⟨29341,2,77,2159,3,10,13,15⟩ 0x54cc24f0782a6612783c1533093c1e0a99849e0f435682eb2f9800011387d0ef3938415222b8a0868a1e3c32ed1d213906481cc88e0dc25b22e681ca1f3194c0c600a1d6e01b162470f8bed2ec8acc5d76f5073021b4798c3419209a84571410d1821987761f31c5605f0448e6c131bad0111032cca62aa806c0741f2c0080598d271dd87c461c04401b8000044e1f70e781ef0f90a4833c0f2828b080da6c59e529e0031e2c01e15a0e75000044c143039c8e22dec28e0797a0c1ff0f90cdf17597c456d01500e25a14f863f28b361f40248c5a0318224499912c3e40a882fac4103b01bf0f88a4033c0c7852e05bd3e461825144b213d82132e88eae007082452b896cbe401682167521a6443202509471dd87c8d5a0bacbe63be02420d91b1624b65b8aaa01b01c5533093c1e6386804212c1bd4020049867e0eb87c869910c80941f9c8761f0 17 16 4
private def block10_168 := threePacket 7 ⟨29500,11,525,5083,7,0,0,0⟩ 0x10a5a9f2e5131e2811320246878f8a0c91b0f1088b923cc202c2952219b81081c7dba8031c31e3430b0e540919c125869f1c3ce00 17 16 4
private def block10_169 := threePacket 7 ⟨29501,11,557,4937,6,0,0,0⟩ 0x8218c28619010209638608e0c548208e21020c71448440210b14230a0cd2882057cc09620c08c30c20c28608411d1ce0a12480c80c410408c10b0c20843820842c320a30a047100 17 16 6
private def block10_170 := threePacket 7 ⟨30323,11,557,4937,6,0,0,0⟩ 0x18848208828421618c5842881841044845a821071608a10210250238830440228a1a41ac1822064020890481083022490962c1281044384082383540 17 16 5
private def block10_171 := threePacket 7 ⟨29509,7,1151,5511,8,0,0,0⟩ 0x5b450646040a546a205e8cc0040a521c06380703040e2c1cb09a1c00 17 16 2
private def block10_172 := threePacket 7 ⟨29517,79,881,5283,7,0,0,0⟩ 0x62824e8f0c743d58c187973a1c5bb04108954a187929788ab56e5c253a818e8f311291100 17 16 3
private def block10_173 := threePacket 7 ⟨29519,11,337,6081,7,0,0,0⟩ 0x1106082120c643030418108062554a88583cc0b0a2c206100c08a1c403020c046a0142860a1120b1628283850411310fc5850152282081c20b020c085021495bc820a81042c1c584042c4a80e2cb00 17 16 6
private def block10_174 := threePacket 7 ⟨29533,7,557,6067,9,0,0,0⟩ 0x202824060a038201c060681c040501018161f04038020500818020f084503810c081802380e0380e27060506f1207c6c132481c0e00 17 16 3
private def block10_175 := threePacket 7 ⟨29561,41,1009,5217,8,0,0,0⟩ 0x122a28a43a1850023a520a0c042e5214262c4842620817114a4012525a12261200 17 16 3
private def block10_176 := threePacket 7 ⟨29685,101,1733,4783,8,0,0,0⟩ 0x16580ce20e20110f253160b01f030c1c204e402c52384000 17 16 2
private def block10_177 := threePacket 7 ⟨29503,1,79,2159,4,10,13,14⟩ 0x3990744052218e2292fcd0a600208424298ae59f342ac0000b894b816d4fd08ae2811a4656d01480f13990744051507a0e12151f060e293e27168c68d71399074405219d621947d179737487e9205179c2f3790131405099be4090fc8c5a2180c85ae904d53f333181dc0b095543a20409c2e467068a7e380103213ffcd02ff9529a27987c4b6c1721ae262d10c06432a3406803a1cc83a2028d96d4f7a5e20fd94dc461329c972c799fce049108586094412e47320e880a17889ae41e093cc24d9dc8aaa1d1020255500d00f329702da9fb3ea62154fcceae006084681884284722aa8744081118e4091fc4ada02901e64571408d2234c88600511d3e2592fc500000c0b627320e880a7f1b80442648f0821947dcaaa01a01f0d0b4be80033f3c4b25f8a3f80bd040caaa1d1020469910c00a22920cec3d09bbe09e11c48ae2811a5680b11b80412aa874408315543a20405a0e979008353309341f25a352a600a174e4390fd410a12e83e6aa52644ff1f0b4afc99998b44301909b35340a7e67e400b85f570cc4525fb1bd202e16c4a8200002e83370a88e2554bd0c23f995b204609d0a4601f00e256f94e47f234c886005114b816d4fc944e39b706200008943f32aa8744080b5343088d901d80de87e269910c00a46554496ee215543a2040c3ce0d321c2b9e9f44ff0 17 16 6
private def block10_178 := threePacket 7 ⟨29768,1,79,2211,4,10,13,14⟩ 0x33f886005088fc16c198ca761d102027e600605b56a005d25fa0f7813517d0e5322c93ec4ab8f64bf149281800938e7022507d5e6fbed00467c308651f13f7405430086181892ac8cfe218014843d1408d2126b44444fa3ccc956040cdab04f08ecc164a2097339e801821099fc4300290bf621ca3e668607c80a3617c4b2d3920664a15fcca5901a00e6e0d09c52313d6003c2261c4c162118487a2811a4c51405b53f226fce439fb1824c2e0d04b3f020016e6d915599726a005d25fc415e1254fcda3b995002667f10c00a133e901400193f68d13fc484c15e1e033a9822c89368e6652001812825d07c9cb14a89fe60001668be5029848a0fd11064b90fc507700002e66af89e61f2549c8124f93f127214fc4c3c43302465cc00e00743a283bcd710cd4b34091283116cc3e453b0e881025d4c7526fa14286761e8cbd505f03225df8b267f221e8a04690886811d17d0c6c0ad2106b6587141f137c115c15090f4502348d13c26715e251405b53f238c074405319fc4300288a280b6a7e411b09f41f2133c6324f89f260040c94c720cc0184ef6836c4f529d806807a1c2810809042a40aa92e443d1408d21301021c0e1b5002e92fc4e8a0180dc27178c8637229d8744084989211504865d3045912401e09f44f143000542c290f45023488a280b6a7e27fc0118260 17 16 6
private def block10_179 := threePacket 7 ⟨30051,2,77,2449,5,10,13,15⟩ 0x1c2c2e811c23ec46d63f086fe8e2d5e2078c2821a211b8e00c138a3c949f6bf10385086d1e2093a0b7a7c33a9e2ac054a25b49d67f4127083744c124c84aca5c111d01d102c28004226120c42496b05608aab97c83c230468533f822ce00c6088c51f0bed2e28b3803182230ca00ef1784a51049e0f0c5040990010999217597c20c0042b2782680a6bc00107c480081620d1713d1ac115e83a46b441ba47f61f044b000081608931145c2c2191a42b4b902498cf03c9000009cc4a0963c9ae80010f18504344600b01ce470c01e03bc5e096419ac0003005028707842ec49071f0c78501202520d8c007082113103a403c424e82de9f044ed18f0a508c102190122124c6781e4210a82085984322047c5e18d83029024500ac1ff078d24b83ae1f144dc01500e089881d201e31dc836a09c28004226120849d05bd3e08b1608803632f8221b4784a51049e0f086a10e900908a08132002313a226b6f823bb042804845e48b9ea21098801b01c115280ba031025695101d84610940d7e1162a9a48001330934c000208d833e5708126039c8e08da71581ac326f23cb2f8433d4af61f0859c10c863089b702404c1112a42b0f84262074807884c40e900f10c10219012116fc15c41c633c44fc270a260075c1e18dae0c501e41b1800e10422620748078c5ee00605308c01233b0431aa600008882e30324058c59c10c863109881d201e0 17 16 6
private def block10_180 := threePacket 7 ⟨30297,1,79,2291,4,10,13,14⟩ 0x84e4f5a1c9106c676008520c101038241b19d802420d8cec012013c27112d1a3017497fe81181a02d32f9c52a0f89a8c3f00010bb408703825c90e89ae220a8a0469250d2491dbd01c60be87e252a811827120a8a04691229e32733498e14089fe8ba786f41f232ccfa27f913964090fdcaf70a2820f14ea86c09228987440811b565691fd000012287ec4f788651f3325c03c099944c3a204098c1b3688b61a506990e720a8a0469318c64818fccb4801c00f018c0b8c8d153d923a8fbbd2d0c319043d027c97e464304c412d261839e060b6c69574bd05f62e281e44ec05b53f12b70184091f83c1e165c4eb21490a4859902e00d32f9c52a0fa16e63d90fd01e612c97e4d7b8805a733fd8070210915e8590fc8bd62180c8a6401f302a1694c38a4f91db62592fc89a002588e45142e9097427602da9f94a922f112489d80b6a7e44ec05b53f60a004328f89f5004609962c723385a52c1824c9912ed021c0e08a1cb9a0b89e6148d89e45a993e43f3325c03c09897bc11d3add95c9ba80226f00e880a303a851a0f9976c06b27c4c9700f02627698c24ff870cc1ca479425e2270545a699b9002307c89e0d732b70184090d3c424d07d09d80b6a7e85b99c85ff294152a27fa917c66c0a9ccae2180148813800017485a413e4f89b0004a12044260a69bec4ec05b53f0 17 16 6
private def block10_181 := threePacket 7 ⟨30613,2,79,1721,4,10,13,14⟩ 0x66cd3227f18d881c80444e102180c671418ab8d64677e7a80019dd04300254edd026094a77410c009267f49b21f0a6080a411c501a1d1012860905b53e348c007020894c8502345ce8105b01ce2160544f211048d0420894e067600490e67bc28c4ef2233833b37ec2740b3b49a9574b98c601d101e85321408d1749840000b1d81a0a32c05d309e200029668ae67e335b0170060d83824d07b8e102180c62840126813835a00e008cd83824d078a99707991c560e09341e230482da9f0892016f5704dcc1d135a416e08d41e231807440791a241f5378614841107626300e880f44230b1ce3117fc6761e44d73059816721ea28c14535a00e0088d83824d0788bfe33b0f2477410c009229c0cec0089c562681894a7033b00262091a084144a300642b8c5763192788cd41e96532fbbcf54173851e50605aa4c20000594bfe33b0f2960e09341e737b821c0d8a3322892f98eba0ee9cd03300534de9482003824a17f803e0184d212c0e7c814809741e271a85d25f13a06a113f8ceb400b0a625321408d14b07049a0f23bc88ce0cc8c5804993c460905b53e3482003824894c8502344c63e10283c65ff19d8791471c0542fcd83824d07899979d1000535210243e200002ca2721cea0281388da99088fcc5ff19d8792163041a0f118c03a203c4efa0120ac660905b53e0 17 16 6
private def block10_182 := threePacket 7 ⟨30935,3,79,1897,4,10,13,14⟩ 0x4334008180219a0040c010cd002060086680103004334008180219a0040c15657341b5a68fd00a856928c881a0e902601e507489b42811a054d18fa59d133300082039c704300214e38218010882a01a8301adb049a0eb9fac1880385bba17497a400007141d5629a7fc260969c6761e10f6a1d1010431419706c138e086004413806760004e3821801046b010c06242d38cec3c0a3001503f149b42811a065fa84f40e5236049a0ec4e8e06327489b42811a028d88000158433805c2e89c704300208a552a493a212a03948d338e08600411c704300208b4e33b0f053448be61d6659a5104ab56d824d075cd0f05f02e2ddd0ba4bd0 17 16 3
private def block10_183 := threePacket 7 ⟨31081,7,1151,5511,8,0,0,0⟩ 0x540d01100c563006080c08382a0e0618460c101c0c0626070d161c18040e0e0e34b03c240e92145e30320c08060602365408020a0e0e08220e100600 18 16 4
private def block10_184 := threePacket 7 ⟨31083,7,557,6067,8,0,0,0⟩ 0x400e5a030b52101c0a15270e0c1c0e6212341c0e1c5c832f0e541c0e040e02322a642e500e9c142402022a030b18051d1800 18 16 4
private def block10_185 := threePacket 7 ⟨31091,11,557,4937,6,0,0,0⟩ 0x28e20229613238839650239018658611280618698688408c10e1c110c09eb2c09409430221608c48c28c28c28c58e21628c39211210e20ef887ac18820640e702196b0409410e100 17 16 6
private def block10_186 := threePacket 7 ⟨32457,11,557,4937,6,0,0,0⟩ 0x7102842a609418218a0a71c820408430620810630438ef06184186980 18 16 3
private def block10_187 := threePacket 7 ⟨31093,211,1361,4381,8,0,0,0⟩ 0x42282a84080a08201242604e086a0a361c163418280a4c383254080e7c4c325404667400 18 16 3
private def block10_188 := threePacket 7 ⟨31097,41,1009,5217,9,0,0,0⟩ 0x1e0914804902f128104a1d07810301a07ab82020048341004080602a090107812020d03404321009400 18 16 3
private def block10_189 := threePacket 7 ⟨31099,101,1733,4783,8,0,0,0⟩ 0xbc0ea40214020e200e135d2c02480d470c040616022c202c440c2e04186010da5c17a13000 18 16 3
private def block10_190 := threePacket 7 ⟨31101,11,337,6081,8,0,0,0⟩ 0xe22c501c241404145e2a080c5a06240e042e0a621646120202080c020e06126634210b020c0a0c0616020e0602060806020e0204102c163a2c63373400 18 16 4
private def block10_191 := threePacket 7 ⟨31111,11,1151,5537,8,0,0,0⟩ 0x2c4c1416421c162c8e100c204d272a2e8a261a075512041442262c2e1a2c2a28481416be06100a00 18 16 3
private def block10_192 := threePacket 7 ⟨31125,320,444,4811,9,0,0,0⟩ 0x8850180e0384802011108044120c808340a0ea6c1e080100c2e01038a4300b118b4a80d0d8181a111504800 18 16 3
private def block10_193 := threePacket 7 ⟨31129,79,881,5283,7,0,0,0⟩ 0x5008d0a023480c18f160254b873654607380410f0c0de830c245953a2431210348010c2c4b204244891732e07093074d01921860644206061468a0e081860c3890d00 18 16 5
private def block10_194 := threePacket 7 ⟨31131,101,1151,5321,8,0,0,0⟩ 0xc081e18445010781c1e822a34126e0a0c3450102a3414145a1e0248140b247328125c0224414500 18 16 3
private def block10_195 := threePacket 7 ⟨31361,17,1009,4889,9,0,0,0⟩ 0x445f0441805070501c030e81418050888818490884440230386c22070886400 18 16 2
private def block10_196 := threePacket 7 ⟨31085,1,79,1721,5,11,14,15⟩ 0x1fb401203038d2206f8050480d0744028a33a43093de23bb62ecce7091e20118131560e049a07c414a815d0fe5251801905808d2206f8051077489425fce1b101c8024348e6073897124210c644fa9109065a07c28a0c2ae1ae1583812681f200b007140f8868b018404823924074024720341d100a40b0515244f8469414e00408482001c0941583812681f193240490ae0c8d08a025fda0e5856a0a07495a04b8af0a20a40840f209550054160234881be01421a440df00a207240a343388e3505d22fce75894130023374630394128ed10078099c691037c028250900a41a414252124997323ab09c41c846f7021c070a34881be01431c200308122960727ac878a44a13be000830e450907e5266802307009eb1258c879080d074402852d281c507e13c104ef801211c800d42905069c2c600868a0c2ae1ae1583812681f3926100000b84691037c02847da417527e404200848eb09a2e5018008cd6dab965bc49c940cb19231ebe04f04738d2206f8050960e049a07d837445990fe2412e02584730dcc0e88d708e6e843247c25d7890c000316461ac107288760a08b40c6e607446b8841842c91fe2583812681f30aed0784cb847dd0094120229c067600441e0a24c93f1939d05e03b8c710852a07ca35a007002470ee82ba80f91c6a0ba45f8cec727e80002b07024d03e4583812681f21d894fc8008c00002ca13ce0f4823518e12624021078403cc08d41f9c49d043247c834881be0140 17 16 6
private def block10_197 := threePacket 7 ⟨31455,1,79,1897,5,10,13,15⟩ 0x32cd28825c4b7c01de13907768b64ff48c5e02f91a11caa25967d0ab196227f987e20779ae10fc40ef35c743eceb21a8836b018801849430c32c811a95214a3e126e80a4348e74d119c1a0479700c81944a1013a018137742e92fc42518c9a2f880f009141f50c720df01501ed43a20282874c55c6ba071681304b0ab6c12683e451ea12518443da8744053063906f80a28cb8038024103601ed07ce47e80542c0509bc7b9c150ee504f08ec444a2fb08443da874405284f71444002917612b01411ed43a202983da8744050c2dc05b06620b8800002e406d410534ca36c47a3638870e0558166509708ea3e231267e11fc4adb049a0f84d00515c01580000e283e254d20bf214632f0170068463906f80a2218e1ec87e21a383a26b9839e523a8f947578278471a613208e5e506c4682109e30249031f9032509541f119db428e9e41d7a20169ce34f821c0e0c63906f80a2098d4689fe455d62050848a3e858617985f588384f11bba17497e11ed43a202880e683aa0f846b8a444ff18d60030824937742e92fd0adb049a0fb87a887859708beb10709e156d824d07d090ad4d611915b609341fb0a414a89fe2336a5890fc63b9413c238c6848b0dc028eaf04f08e81e540240c0e157051a379051e87859760f6a1d101411b6009625026ee85d25f8868e0e89ae103b607291e408500e523c60b98ad428108fd00a8580ab6c12683e0 17 16 6
private def block10_198 := threePacket 7 ⟨31923,2,83,1723,5,11,13,15⟩ 0x67c41190bc2203039e0122203039e012852a25dd9fca1e7627d3cc11d8e2af45e946d99bd000e127021523ca1a401ba01225cce1cb1a822fb249d2fc20a501590fc20a440e111c214dc672002614dc6720024203039e0122472251d6fc90ce00ef01c967c41190bca5a3249d2fc525500260ae117f86720f271c8e0700221203039e012838d02e517c2b28e1b903c50b041a221a817c66c305e114dc672002602700f51c4214dc6720024140e2b533c428de3b537cc1b9439e35a214dc67200252866044040714dc672002214dc672002323c004204a314dc67200281b9439e35a2154420903cb12e437e762324b4000082638d02e517c720b407804e738d02e517c1245c0340825583424903d620e41da35a60fb43b50fc838d02e517c2289e6d527c524e61ea1a81086c21107ca07f81790fc41a401ba01211f9c01b04a9203039e01230cda62601280c8023103c1445437b03031fc00260be325c827301e545d868a0a2167c41190bc4529e05705c242120cb02c90cc230105a11dee4fd2fc2a6c011127c4583424903c2360e1dd32c656562e83b881e4205e01c207fc17907cc17f86720f221b9439e35a10fb82520361295625d3ac21aa61dd32c50ae42ae1a21000025517c21c2e4050fc50c9017c226b1ab653507cc085c1091bc21b4684d1fc6129034903c81c621110229880402c0dac089c18107c538d02e517c71d1083401e301481b903c207dc26907c0 17 16 6
private def block10_199 := threePacket 7 ⟨32411,1,83,1721,5,11,13,15⟩ 0x1de47ce0a41a7001791be24bc64654be20db81b11be62aa45d10be5273a1740ee138d42e517e416142510de217fc6720f46583824903ec36121dd32e61c2005d02411ad006c024358724fe944d1da201a02701bdc10a03811e6a2fc316618d252d12e11e9c34c1ae546d631533e206080e111e2583824903e2560627543e528680bc0245583824903e223d740703ec1a441ba01464a8690d1fee14e067200411d40536024120025c515e414e0672004620e81da35c8203439e01421a441ba014810603b507e2508036068c817fc6720f4417a231517e414e0672004618c003001e31ba88aa0203342d28412e2203439e014814e0672004e0444175246817fc6720f4667c81190be414e06720044203439e01440fca3651fe414e0672004701601c103e75a420d71c281a441ba014822e23350fe1209400008431b525ed24ea583824903e4446a1e5276423a0c43074207082e903e1000016109ed203439e01421f3c0a2048c583824903e217a231517e217fc6720f4217fc6720f461bea65f1ca91f800140ac73f921e127e238d42e517e61ad008a01e1092016b2ba13f8698d1fe61a441ba01411a441ba014914e067200440ddc1bd146616bc1c103e6178c1b115e625002aa1ae115d8a9400050e3c3d517ee14e067200420f8417907ee484685d27e50ca43fd04a9336698d1fe64a8616d0ba617fc6720f421e222ed3ce10b081a221c117fc6720f4419c222517e0 18 16 6
private def block10_200 := threePacket 7 ⟨32899,32,668,3507,4,0,4,14⟩ 0x22a52200 18 2 1
private def block10_201 := threePacket 7 ⟨32917,101,1151,5321,8,0,0,0⟩ 0x3e04124414243c781034200ad448620c4474263c3c28620c1e0c1e143270140c12585e2a0a3836286c1a1e00 18 16 3
private def block10_202 := threePacket 7 ⟨32919,11,557,4937,6,0,0,0⟩ 0xe852c65a65a458838810251208441619411238848410a20e20a10c48a208388406e88b0e084090082c0a58209018210a11210250280a1ac30410288468620e588388488102406400 18 16 6
private def block10_203 := threePacket 7 ⟨34211,11,557,4937,9,0,0,0⟩ 0x5104042030580c20230481816050182008020382c02010582c16020585812020900400 18 16 2
private def block10_204 := threePacket 7 ⟨32923,7,1151,5511,8,0,0,0⟩ 0xd25c14167678964e2c0e6c9e0a080a74182a1c34de02380600 18 16 2
private def block10_205 := threePacket 7 ⟨32939,3,1733,4393,10,0,0,0⟩ 0x741721b8341f830058060700c060040304e0180e0780a018400181001802018100482486000 18 16 2
private def block10_206 := threePacket 7 ⟨32945,101,1733,4783,9,0,0,0⟩ 0x4a07348205026090043208088f0b04a070207428018ad50221f0c44c131402800 18 16 2
private def block10_207 := threePacket 7 ⟨32949,41,1009,5217,8,0,0,0⟩ 0x2e12123e10180c08581226102a0414621c0e2456b04034241a2c0c1ab85040380c182a04320c7a8a02143c4c06123a0600 18 16 4
private def block10_208 := threePacket 7 ⟨32953,211,1361,4381,8,0,0,0⟩ 0x2012181a0654103628381404424e3f01824c4a0828348c0c1c421a44300a380a3030025c0e1208102208122a0ec82a3032084400 18 16 4
private def block10_209 := threePacket 7 ⟨32969,79,881,5283,8,0,0,0⟩ 0x222200e02041006083a080a06040c0a020a021c1410022e0a22021c0f0506060638040a080e023e081c020a1808140c18182e0a0c08020e06300a020f8146140a36101e32380610020a021009091a3e061c12280a0e020a5a34040610020c00 18 16 6
private def block10_210 := threePacket 7 ⟨34835,79,881,5283,6,0,0,0⟩ 0x30c298284688102186b8a12019038c480 18 16 2
private def block10_211 := threePacket 7 ⟨32975,11,337,6081,6,0,0,0⟩ 0x7860844823041900a628c50811630210488613230209408430451078c09038e502196277a116c20923cd39610c29210c822112c0e20e20e18211008439210820e58a3361a2c34400 18 16 6
private def block10_212 := threePacket 7 ⟨34383,11,337,6081,6,0,0,0⟩ 0x8630418423090638409220428e18648241608810208c38630218438410e59418449408441a1a420e08c30630240e28610c094288708300 18 16 5
private def block10_213 := threePacket 7 ⟨32993,17,1009,4889,9,0,0,0⟩ 0x444404010ccd8080184422071b894060e0f8501c030700c1c0d0a8300a0c0407c5c2a0581812491ca8c1a271001400 18 16 3
private def block10_214 := threePacket 7 ⟨33023,7,557,6067,9,0,0,0⟩ 0xf040619001834182c05010244e0f0d0480e15018021b071b82c020e07838402a0101006172283822230601884610483c00 18 16 3
private def block10_215 := threePacket 7 ⟨33027,320,444,4811,9,0,0,0⟩ 0x8208110289616281fc2446118591e0e12028160d09914a8041180c16240301000 18 16 2
private def block10_216 := threePacket 7 ⟨32912,2,79,1871,5,12,13,14⟩ 0x3f783bc35a33f180f804edae1849a03c434d874435a82da0cec0f24ae1849a03c40a4853a03c22e7c90247ca408c43223d439488600126472c00002c1a0fcb540ac3663d7ca2bc2ae1849a03d4cd3823a0bc22da0cec0f2a39488600123901a94603e7323037c01217f79516000d839c49232c46f505d217c2331ca7207c83948860012d2a3473420cb3c9009408ee39488600124197022a27c23948860012a0e1020a1a4260350020fc2459c9f22fc3398413c08c5394886001283948860012c775c1ca11c234d874435a53f380180821cd3823a0bc20f585da03c278f4a022fcc3f783bc35a25558658592811a81ca11c42da0cec0f246f505d217cc0b0866a03c13d2006403073f2c8b213c6ae1849a03c353c444e3923a00150e25c22da0cec0f2637181880042394886001229d7960524c136cc0e802218754bc23fc29b4d4f227c42dc064839e4394886001243f7c51247c2ac94c422fc28e1d83613080a183ca03c41d3079207c837181880046ae1849a03c273949422fc6323037c01223e1074401308bac6de03013b505c8046739140b402014310c7005a7373881227c2323037c012829bc93207c6333cab207c17c9aa5c00053a4c8f20fd0ae1849a03c23e10744013043a8a022fca000031a0fc77c52a4600070bb85da03c113b834c21a392b42e20b823948860012413b834c21a60fb146a048139803e40125ae1849a03c24ba8a022fc17dc2a3c0000 18 16 6
private def block10_217 := threePacket 7 ⟨33448,1,89,1815,6,10,13,15⟩ 0x18ce2df57c85078a6f4fc448220f908c21bf615b33ce1f783980282577c24307d4577c24307c61f7839802901f783980285000018315c5577c24307ce202c1d46b851bd82b803184ac986b1d951adc3986b8438182df2fca16c64df0fc814fe2cf3fc2670c11317c6236e3c7b1cd1ee401509891d5e8df0fc61f78398029423a85af0e86089c34307ce07e424333d01d1442602811e48d370043174066c1e820e3c18903ca66d033f1fca577c24307c425701053f821b1620f47c21d144260290238ee1fd3ce1adc3986b8105d025760c5237e4975fce079844307c8208200013d624e65ed4584174066c1e8b989a5b1001d076420130461f78398029043ba9b71fc61f7839802924d6204111c41f7839802821d1442602861cac15b13d6577c24307cb540eab00067482a0dd25c41ec400e1592249802016021d14426028149a796b0d05577c24307c8577c24307c8577c24307c81adc3986b8a38182df2fca174066c1e96174066c1e901adc3986b983e0759a0041267e16e1dd3394a7b77fc64906aad43c607f83134eca1dc650f33de2126c914bc1174066c1e931c161d765c407903a4298c1b1620f47c416cc69e0b8108781830fc114e61f769c41caec0d5bcb1a2864828ab1f7839802821bfe4af63ce1b64057048521de2d5918325902a60412577c24307d438182df2fc8670c11317c603041db07c407dc23771c612d424307c41d14426028b1b640570480 18 16 6
private def block10_218 := threePacket 7 ⟨34417,2,154,2733,6,10,13,14⟩ 0x7a86842b000f50d0856001ea1a10ac003d4342158007a86842b000f50d0856001ea1a10ac003d4342158227606aed68440518ac7908c261ab812513b03576b4c946cb181c1c4ec0d5dad1afd217f0fc35fe00d21784076011c691440518ac792aff00690bcc000009a238427606aed6a57e90bf87e0a3341b123ce123c1aa379f8b8e1f2000341408081e32fd217f0fc519001936b469c940e842161db02885e249d81abb5ac04941ba078a1f9c336271883ab2f0dc1282810103c5505020207908df41f8281066c802c3828a1c00b022319001936b4627606aed68cc3b0a78be49a7904d11c15fe00d21786b7cc0d02b10cf8220c3312e9530d0bcc37fa31e6782a0a04040f1c76e9478de099f04418668101462b1e4ca0a04040f292b88280c852ff00690bc446d0e184b8830986ae049487895a3ac7080a3158f215050202078c30986ae049057a0f94094080a3158f211dba5ac45503005aa4af046130d5c093280c5a433c50ee24ae27840a604dcd91c6130d5c090a31b00008cb44395a20d8613b036cd304cf8220c332880a3158f2519001936b4263a41780719006afa03c24b300e082b399001936b40 18 16 5
private def block10_219 := threePacket 7 ⟨35183,211,1361,4381,8,0,0,0⟩ 0x7c2a42061220424c0834441e3408162022085e060e24421602181e6c0c6c10321818300aa88004120618122a4a60640e16183822022458840888200412181a10b6180600 18 16 5
private def block10_220 := threePacket 7 ⟨35191,11,337,6081,7,0,0,0⟩ 0x303030418082022008c040c78d0a1848d1218281100418b021858d1618189063c2020e3c08e04041830a103260808082060c08302102060a042020c0c4030e0c20e0a1030b02209040408683082018d120818300 18 16 6
private def block10_221 := threePacket 7 ⟨36319,11,337,6081,7,0,0,0⟩ 0x429c300c48514187032410a853208a8a04a82021418283081810d120850806281090e1840308081860c185050214183020c183041030604041850e0c30212180860c20082081818802083010404486042418300 18 16 6
private def block10_222 := threePacket 7 ⟨37537,11,337,6081,7,0,0,0⟩ 0x3212668a81121830b020c3032e1c3061610884400460606303021234109020c30200 18 16 3
private def block10_223 := threePacket 7 ⟨35193,79,881,5283,8,0,0,0⟩ 0xc1a04061e18080a262e06060626123486180a06080a0630142412120c060402100e0414061c300206420a242a10022a121c220610020612040812120e023c0804022a14061c0a060614040c0c18120c08300a04100a080c1e2e0e1e040e0800 18 16 6
private def block10_224 := threePacket 7 ⟨37013,79,881,5283,8,0,0,0⟩ 0x5ca61e122a0c120e10080c04080a0606060204023408100c2c040e0642180a06180602161e144e0c06040c381024261e3600 18 16 4
private def block10_225 := threePacket 7 ⟨35195,11,557,4937,8,0,0,0⟩ 0x9a2c162c341a4c6e162a02163c442a1c2c162c1006c0063c062c42841eb4162a183e304c4a94103e240216022a4816261606263a08181614160a22161602080c0a0c200c162c0e082c02081a00 18 16 5
private def block10_226 := threePacket 7 ⟨35209,17,1009,4889,8,0,0,0⟩ 0x240c06100218222c0a0204062a02180c04120c3822120614060616083c06120c1602160c140c181606061a1e0c3c24100c0618062004021c2624040c383c2a284a7c506622300822441e100e081e10021012422ae81a22060222081206242200 18 16 6
private def block10_227 := threePacket 7 ⟨37801,17,1009,4889,7,0,0,0⟩ 0x458d0c184823830706060d20c181c88300 18 16 2
private def block10_228 := threePacket 7 ⟨35227,41,1009,5217,8,0,0,0⟩ 0x1808220e524802421228181e2418060c20180634081c020a241e1a16181a6c2a040c140408122e02040c121e021056043810060c720204140c041e120216060c200a060a2e0c24223c022e080a182e0230121208049e063418060e14022a4200 18 16 6
private def block10_229 := threePacket 7 ⟨37697,41,1009,5217,7,0,0,0⟩ 0x2128488240a1ce841629c0100 18 8 2
private def block10_230 := threePacket 7 ⟨35233,101,1151,5321,10,0,0,0⟩ 0x5424c040140d806058120f02a1b84c0e028140701287e2e83002814079500d07e060ea09000 18 16 2
private def block10_231 := threePacket 7 ⟨35253,3,1733,4393,10,0,0,0⟩ 0x150300181204830030181500a060420190e018020280c0081c0485a0981c038900600604866d08ba079d62e800 18 16 3
private def block10_232 := threePacket 7 ⟨35299,101,1733,4783,9,0,0,0⟩ 0xd5802e0183c5ef1498d45c0b1400c181d1f8405e180e0c04203140f400 18 16 2
private def block10_233 := threePacket 7 ⟨35179,1,191,2249,7,10,13,15⟩ 0x19b03c0028f0cd81e0014105de0cc9ae0c3ba82dc03201c14332028244ed0768fe207050cc80a242ef0664d71863a80ad17ce0e0a199015084f718187a0c3ba82dc031419b03c00289029e4200fe41696823ce13032f878003021dd416e01940e640b735c1a70139304830c6d85b23f9014040fd4fc80ac9194cce114d4803cb70433359c6428463a80ad17c106e206e8de5873205b9ae0c3d443725f8e19b03c00282479d03c9b62050103f53f4428081fa9fb8b576000048331d40568be6150607741f2c4644a239f881c143320282306e26b89e085de0cc9ae203ba82dc031219b03c0028420b423ccfe618db0b647f1838286640504197c3c001830cbe1e000c780000264eb243360780050c1cc816e6b920bbc19935c3118415948f183dd8c1a2fa01dd416e018321590f4b4e298db0b647f0c38286640506081c0ad17c60cbe1e000c306f000206e103ba82dc030205cc2d91fc21ef9b240424050103f53f043ba82dc030214040fd4fc90eea0b700c587050cc80a1427b8c0c3d241dd416e01810de14b4a7e607050cc80a483ba82dc03181c14332028b0e0a1990143027d03b55f103ba82dc030e17141e507c80cbe1e000c987050cc80a0c94a401e56901e0063d17c31a5a13c97e107050cc80a11502d31c000a238a5f197c2093a0ba83e2866c0f000a3094cc7c3a78613dc6061e8309ee3030f4218ea02b45f0470b08231f86030c1e92fc10a0207ea7ed07050cc80a0c88a44821280 18 16 6
private def block10_234 := threePacket 7 ⟨36595,7,125,2145,7,11,12,15⟩ 0x4d668c6da4026b34636d201359a31b69009acd18db4804d668c6da4026b34636d201359a31b69009acd18db4804d668c6da4111295c9220d069320100018c878c6c3c9864781de16460a566480e878d6115d8b9543b306c0d42c643c6361e480d26402000512a562d8b908c878c6c3c8614acc901d130a6a13f272103091858f91035010080206643c6361e450e723740083991e07785914419e40ce58818486e86a150a6a13f272606932010000c37dc0002a9e64781de16420caa1b735ad990f18d8793439c8dd0020464781de164c0c24374350087660d81a83c923d5f460aa14acc901d020d26402000187391ba004643499008000c3ed48361e580d26402000607391ba0043c3090dd0d40414d427e4e4106940bf0b21190f18d8791c3d486c0001614acc901d1e27a902d052907391ba00418c878c6c3c9814acc901d100e72374008407660d81a830a9d087c0c8c097c23e5a4a007411f1521053509f9391839c8dd0021e54e843e064a0ebd2f32621990f18d8791429a84fc9c9464781de164c2a7421f032286121ba1a8184c74cac6c8814d427e4e4e020d582a32307391ba00404c8f03bc2c9018486e86a100f521b0000486a02010040836e4eadb0881ea436000030e72374008600000838c908350100802021ea436000020d264020011053509f9394829a84fc9c861a8080401025ab921f0328191e0778592c3501008020625bf8d29a430ecc1b0350307a90d80002439c8dd00200 18 16 6
private def block10_235 := threePacket 7 ⟨38237,101,1151,5321,10,0,0,0⟩ 0x5a7e2e8523821a278842e9ae0d8a8039a8039201981e5a0060607813044040ae258420380c19870288021e11a0e8c614000 18 16 3
private def block10_236 := threePacket 7 ⟨38239,11,337,6081,9,0,0,0⟩ 0x66033a8c6630980c94181109c1c040890c3a1e0600c02061202c7ea6058b4562017074502a028040c3f0100c3c01018cc2e010900806341600c0220050a42a04030147804138381807178a82c02068d4a402110443601088403c0b04860181200830a61c060200e060700c00 18 16 6
private def block10_237 := threePacket 7 ⟨43813,11,337,6081,9,0,0,0⟩ 0x3e000 18 2 1
private def block10_238 := threePacket 7 ⟨38243,79,881,5283,9,0,0,0⟩ 0x502a40181e11e0903094420514098621d150ac0a213c0044625019803a33110a8361109034600e0190c2402350240c090880c0c071206c0618088240c030a8b8822b150bc260c0483012180880c980b1a06048020603c4e3f08078361b0300818211b81800 18 16 6
private def block10_239 := threePacket 7 ⟨38269,101,1733,4783,11,0,0,0⟩ 0x196018170b106600c3d02507c0040a8574de084120390781fc400400a815c738030d64980306c000 18 16 2
private def block10_240 := threePacket 7 ⟨38297,17,1009,4889,9,0,0,0⟩ 0x60085c32210300832380c0c036060c040162807844320f040704019150d87805018303e080f80c7203120181615068d8242107878283625b70240e1b060440f010882e0f1286c0612108242806050c80806030242821020600603060840c30018385012178242c030186c00 18 16 6
private def block10_241 := threePacket 7 ⟨42949,17,1009,4889,7,0,0,0⟩ 0xd0644094384468916a010302146031228583180cf1f2804d8634a831c22110920a3050202541890a2830b0c0c508142551100 18 16 4
private def block10_242 := threePacket 7 ⟨38335,41,1009,5217,9,0,0,0⟩ 0x390c89c24540fc2cbc3b314904b0c8f01c4e0480c080c0a0cca22a048ac0c600a87408181b020501b148dc0401040041c0f1b8200838320444839049182201148286002020201405020200e1b070e81c0d0283c2a100604816030081400 18 16 6
private def block10_243 := threePacket 7 ⟨38437,211,1361,4381,9,0,0,0⟩ 0x501858223a04a904e150096414441883808300609c1025048b4582d1801c181119830020f1901c0413090502a18048304e09008300c4a0c0342801010547a0e108042a14030401e1a1880c0612010541a02150580c150d07c4c04030b032230086c160c0981818150481400 18 16 6
private def block10_244 := threePacket 7 ⟨42995,211,1361,4381,8,0,0,0⟩ 0x5e6ecc663c4e223e048424d27a6a3c0e00 18 16 2
private def block10_245 := threePacket 7 ⟨38461,11,557,4937,10,0,0,0⟩ 0x100804006008360101e030020180c0181002016090060380c0d806040200481606816048020280e0581e0300e01816038180283201008058240200a008040482a0080a0980609016020100a81e0502e0b00c06046048180b016008240782807832078161083e1609e05890f815612010258b63008a05800 18 16 6
private def block10_246 := threePacket 7 ⟨42773,11,557,4937,6,0,0,0⟩ 0x11e08c582198886482486a14a0608438499848460210e11418c184306506a0231c31e08450cc2850a32030618418841af0a92058668659a310c982ac186406512190084488406380 18 16 6
private def block10_247 := threePacket 7 ⟨44299,11,557,4937,5,0,0,0⟩ 0x608825328696200 18 8 2
private def block10_248 := threePacket 7 ⟨38645,3,1733,4393,10,0,0,0⟩ 0x560d8280304448066018cc0a974061200700c0201605018018180100c0682a0f006078f60b9200a8240c84e1681c0b02a04008060060108c0189409018510309903c0a8060480e0281a0400c04808078064081c008160080c018180f018058542284e0b018018120480601800 18 16 6
private def block10_249 := threePacket 7 ⟨38249,3,101,3079,8,10,14,14⟩ 0x2eb01c80104a6ce08dc1d082e60f625141887e0e31ac522c981c86b12087e0e31ac301ac06601e2006b019807842260041a010b8bac0720040e1b101574f530bac0720043c2eb01c8012706b019807860ba581071744899a106808509b382370747ae96041c5d882b3038c020b0acc0e3008061b101574f42b02c19fc5d1e2c981c86b0f06c4055d3d2c53212722542971c0b4cbd0c1b101574f418b260721ac14260041a0108a24c19fc5d065c702d32f4b098010680442260041a0116a6ce08dc1d042c981c86b0209801068040a40ac6158ac68acc0e3008109b382370740899a106808162b3038c02048bac0720040213a82970b44ae780ccc7d042c981c86b0506c4055d3d061b101574f460bac072004541ac06601e01087e0e31ac082c981c86b088acc0e30083e260041a01048bac072004121ac06601e010bac072004245c702d32f452e780ccc7d1e260041a010709801068041425980001496171c0b4cbd7a97cea3e0001087e0e31ac14b9e03331f458000080d1d022b3038c020d171c0b4cbd422b3038c020da6ce08dc1d14ba58107175486b01980784e2b3038c02018980106804242eb01c80102171c0b4cbd642b3038c0200a985184c3d12959076f1750087e0e31ac38266841a02090acc0e3008069b382370748ae3d2f2d7d061b101574f660980106804182eb01c8010b8acc0e30082a1b101574f498b260721ac0c266841a020189801068041e393c21f07428acc0e300832344c2732f552e780ccc7d00 18 16 6
private def block10_250 := threePacket 7 ⟨41939,7,444,4811,9,10,13,14⟩ 0xb58586020002d6161808000b58586022d04e803880012102046a020684e80388006013a00e2000104e80388016e3812236488380000002721200000009c81840811a8085406e846ad40c02bc1618008a0af0586000aa00a0700328813a00e200081c711726925800000009c9e84e80388002a13a00e2000404e80388005c13a00e2004c200a0700327e13a00e2001c8c9137a0f29013a00e2001290580be1721680281c00c87b3503240b2249ed03b83c8382bc16180000 18 16 2
private def block10_251 := threePacket 7 ⟨44431,79,881,5283,10,0,0,0⟩ 0x2ac540d6108a2d6818061340b9262eaba09178230ba199901514c138043c8462002254008088022e87831806138040683618018048c64089c1d800 18 16 3
private def block10_252 := threePacket 7 ⟨44435,11,557,4937,7,0,0,0⟩ 0x4a850e24586022440a060c281160c3830c202060a3500104240880604185061c10a1c0488d06184820824103083c40a0404112083c58306245031290308020808312181850c0c08f0c084930a48089044028700 18 16 6
private def block10_253 := threePacket 7 ⟨45791,11,557,4937,6,0,0,0⟩ 0x28c50648448870c38c2b008c31829808421c18c38619019448420642061c9a250c10210e30a19e30230a08a08618a60249608450c31009211238468478210e28228888c09810c080 18 16 6
private def block10_254 := threePacket 7 ⟨47011,11,557,4937,6,0,0,0⟩ 0x30e784c0230a816a8248a30649e0840864084188187084141a292060ab0a51608c48c40c31a2860b018479831e79848c20630a31218849008c186604386616216396204c0e306700 18 16 6
private def block10_255 := threePacket 7 ⟨48619,11,557,4937,6,0,0,0⟩ 0x90c08409c31e1a40861181b038460618229a30618418690660230450430c4a618a312386606108102406e0618408a182108106c0810c312c9810c608588402282582d9031459a580 18 16 6
private def block10_256 := threePacket 7 ⟨49939,11,557,4937,7,0,0,0⟩ 0x2c202123c60c02201832a049020684f21144419304103080c1c1851e0c0820c306032a048810c90404161030b06284850844304041c40306548030c18101242440918180820814086069c7822a183030e1810c00 18 16 6
private def block10_257 := threePacket 7 ⟨51637,11,557,4937,7,0,0,0⟩ 0x84892021448f0c0cc0930182361e5c6821e2448f085158b1e6459e5c185890cccb0c109078110184a12a40618161060c3a041150e8c30f1e4809d0814790106411c04181830c3c9822624314240c60a345438200 18 16 6
private def block10_258 := threePacket 7 ⟨54395,11,557,4937,6,0,0,0⟩ 0x1e800 18 2 2
private def block10_259 := threePacket 7 ⟨44443,17,1009,4889,8,0,0,0⟩ 0xbc42100c484a3a381c784a0420425826042030305a18163e16062c5a0a1a222024402028081222323604261e604c081222081c6c6e1002466e422224242066101a540c22200c1810561078141c1e3c0630360e161e7e0c205e242c0a02120a00 18 16 6
private def block10_260 := threePacket 7 ⟨48679,17,1009,4889,9,0,0,0⟩ 0x100600c034e0c01803078541204011143009110145c0b018104c0a01150261e2b04c1c4817054163f018105e401b038360a1c2640e02008cc0a09019082608168600c331995d401102044aa020483c12040c00c2a031803ca0091808424061982834130914424620500800 18 16 6
private def block10_261 := threePacket 7 ⟨44503,211,1361,4381,10,0,0,0⟩ 0xb970298304398c152643918056088200048898c7a00a0188a0c822300aa0102a14070030380f0481013e1f8381801c068480581a100ec0b87e4a0060709804804108020484e0181019848429a8020c604000 18 16 5
private def block10_262 := threePacket 7 ⟨44593,41,1009,5217,12,0,0,0⟩ 0x44410e82e1441982b811023801a02405802a03e0d21500480c601601e19223a03210801801800a000 18 16 2
private def block10_263 := threePacket 7 ⟨44669,3,1733,4393,10,0,0,0⟩ 0x601e998e81d0a6181200c0c60682a7f834198aa43014182c46e8c6079641e0420888a0c8d62301c0983607ac806128048e83f87816030098d0090240c82e248040607e0a806050040d80c0301a13800 18 16 4
private def block10_264 := threePacket 7 ⟨44543,7,70,4783,11,9,13,14⟩ 0xd00800e1d001a01001c3a0034020038740068040070e800d00800e1d001a01001c3a0034020038740068040070e800d00800e1d001a01001c3a0034020038740068040070e800d00800e1d001a01001c3a0034020038740168d000016016d18c00e1d005a300000580133f80038740168bc00016006d0f80002c650289042c08c302d821c801150a2410b026c614103ce001d410d10e4bc9c01d61d5ea0a2000067f2f26414103ce0008483a0bc9721b000033f97811000067f2f2a60b60872000400eb0eaf502e821a21c9783f04344392f0641090756040e410d10e4bc49821a21c97842000067f2f14a08688725e0c410d10e4bc03021a21c978414fdc1262c90e0020cfe7406410d10e4bc3105120858104804344392f01e08688725e12400019fcbc220e20948a441f03ac3abd401e08688725e07400019fcbc36a7d01a91e403404c2560c84238825229110800419fce807000033f97804000067f2f0b208688725e02810d10e4bc0b85040f38000d001067f3a000 18 16 4
private def block10_265 := threePacket 7 ⟨54571,36,70,18119,6,5,3,9⟩ 0xb37005cc0f42da1e46983c6d207a59e0fc31c1f14eb8069c701d9a0f8a6a1e349b814b407891ee06a8f22245380689701d740f32772265b03c6a6078d680f2a161e45883cca007895fe00a7c1e83c38029c07a5320f4a581e552781a9007a51a0f4199c074b83c497f01d280f1a4c1e34183d280078d1c0f7a241e52a380687f004ee0f121bc064278064f701ce20f31801e33703d04d878cf5e06109c0a3183ca3d7004ab9110f1c0d3583cc5a0798b00f28fa1ea2983d250078856e018c21e32ef8024d078850e039281e32c03ca57f004ac0f7079c042083d24d07889be008f41e82578083907b06a0f18d01e91883c40c700c7fe060efc011583d004700c06e01809c0303c3c225078800e068801e50343c0 18 16 6
private def block10_266 := threePacket 7 ⟨55709,36,70,18513,7,5,3,10⟩ 0xd603fc6241e93060f19810796acb803561c0b2d391454b7038b303c35d01e42e5e01161078cb703c95701f1ac1e01d4e07c08fb8104f81e5a2ce0053a07a288380150c1e5a250fc52007bc85645b4341eda080f0913f00689780a4381e61f60f38d2703664b8073ac1e5986e01ce5078a5fb81c3681ed9a20f6cc807906af8073481e797c0f5cc6f00662f8012d41e1120e034bf07a842b81b1f1c069380f14aaf0183938012581f09160f489407924103c62001e30fc0f2c8af0062ab8012201e1111e00478078429b8071d41e10a0e0406f07a225c3c11a41e48ea0f3c6107982e83c20e1c0d85ee01c6007862f83d4095c0388e0f8c17700e1c83c8049c050840f0c32078c1264430bc1e287be00c0870061df8040a81e18520f3800701a1783cb0b3c038340f240bc880 18 16 6
private def block10_267 := threePacket 7 ⟨58051,36,70,19329,11,5,3,12⟩ 0xe140f06dc401e0db7c03c17700f0062dc00f075ac9c00b36783c3c6ca07836d640f06daa41e3db4003c3c66c07836cc60f2599001e392ffe44145e070134bc00f0216a9c007ad2b80035b08795cad4e00956081e46297b802752270276972e02c52121e21a4603c6e4437029a7a8e08f4c55c03c176b80812c27006e591912849e9c00215603c0827670144480e0258839c00611f780a32070786a384e00486f1c0170e883c171a5700f62f8e009c5bdc0008c983c1b18a078303040f1ec5a01e018ac03c35122700562700f03c4cc1e0a0843803711a0782a2260f0184441e0c08c03c181010785a1e40f2403081e0a85d83c1b0b20780411ae00042c41e05844b80100a80781e1640f0081f9c02604c03c2c08af002c0e60f014135c00803d83c0306b078280e9e001c1881e0d82c83c0f054078780800f0480e81e0b8073800f009700080580f02c011c0060003800d02f078120580f00c0701e0600664405026f000202c0f0240881e0d80503c0e015f0000 19 16 6
private def block10_268 := threePacket 7 ⟨68929,36,70,22893,10,4,3,13⟩ 0xa547050290c3c8ea07703ca8483cdc9ba70b325d83c649327073a395c1ce8987057a2443d4a84b0f222041c1ce7c370051fcc3dba77670081e903da474f0f0d9d183c1e7410f6f1bdc3c706c070019afdc12668e700f1a11c03067c706b19643c1c63070361831c09e6160f1998143db4598700997143d745780f3915483cf65290f15146c3d864da0f7692683c7e4760f2990d9c0a443f0f0d90d83c4242b0f0b8ffdc0183fb703090383c6c3ed0f198fac3d2c3aa0fa20cf83c0a31870488c303c762d4700e0bbc3c722dc0f2e0a65c0022cc0f2b8a803c2a2990f14899dc03025f702009f43c902560f0789803c3a223700d8869c0bc21f0f0488703c362130f0a07a1c1341d90f0b86b5c0a2192700506cc3cac172700e06703c481810f160539c0561640f298491c03e13e0f3d84903c100ee70420309c0540b4700f02a9c0320d50f0b8269c0b60a00f1181da3cf0048701b81683c360600f0e815fc0bc0280f058001c000 19 16 6
private def block10_269 := threePacket 7 ⟨85313,36,70,28427,11,4,3,13⟩ 0xe6570001ccae0003995c000732b8000e6570001ccae0003995c000732b8000e6570001ccae0003995c000732b8000e6570001ccae0003995c000732b80e4e3f7000dc7ce0393861c03171607882df2701d5b96e01bb7743c3b6d2b8006da4702bdb1c1e1c355dc072698b80ead0a701c99c8e03ab2f5c07264bb81aac5070049894e001b125c072611b8078c0f70091806e043af59c03c5e138156b89700f16eae04fad01c00c5b878078b287000d64ee04e2bcdc04b56d381c8a8e7000d51ae0202a703c26535b80fca41700cd4c9e05a27d1c03350bf81029b8701913941e41a5adc16348c87a268997055d0961f519da83c153b187d8e6760f3b4c4e1e7697603d8e297b809853a0f26c9c4e0739255c00324a3828444d0f5ac7a81e9a0d25c0041b607bf42d3f08643d8e00c88203c980d8b80621c50f2d82c8e00986083c2d0b9878e21297011826c1e178409c07206e380bc0f00f10414ee0090285c09a0508787605a7023809e1e2c8035c09400007800 19 16 6
private def folios10_0 : Packet 10 := book [block10_0,block10_1,block10_2,block10_3,block10_4,block10_5,block10_6,block10_7,block10_8,block10_9,block10_10,block10_11,block10_12,block10_13,block10_14,block10_15,block10_16,block10_17,block10_18,block10_19,block10_20,block10_21,block10_22,block10_23]
private def folios10_1 : Packet 10 := book [block10_24,block10_25,block10_26,block10_27,block10_28,block10_29,block10_30,block10_31,block10_32,block10_33,block10_34,block10_35,block10_36,block10_37,block10_38,block10_39,block10_40,block10_41,block10_42,block10_43,block10_44,block10_45,block10_46,block10_47]
private def folios10_2 : Packet 10 := book [block10_48,block10_49,block10_50,block10_51,block10_52,block10_53,block10_54,block10_55,block10_56,block10_57,block10_58,block10_59,block10_60,block10_61,block10_62,block10_63,block10_64,block10_65,block10_66,block10_67,block10_68,block10_69,block10_70,block10_71]
private def folios10_3 : Packet 10 := book [block10_72,block10_73,block10_74,block10_75,block10_76,block10_77,block10_78,block10_79,block10_80,block10_81,block10_82,block10_83,block10_84,block10_85,block10_86,block10_87,block10_88,block10_89,block10_90,block10_91,block10_92,block10_93,block10_94,block10_95]
private def folios10_4 : Packet 10 := book [block10_96,block10_97,block10_98,block10_99,block10_100,block10_101,block10_102,block10_103,block10_104,block10_105,block10_106,block10_107,block10_108,block10_109,block10_110,block10_111,block10_112,block10_113,block10_114,block10_115,block10_116,block10_117,block10_118,block10_119]
private def folios10_5 : Packet 10 := book [block10_120,block10_121,block10_122,block10_123,block10_124,block10_125,block10_126,block10_127,block10_128,block10_129,block10_130,block10_131,block10_132,block10_133,block10_134,block10_135,block10_136,block10_137,block10_138,block10_139,block10_140,block10_141,block10_142,block10_143]
private def folios10_6 : Packet 10 := book [block10_144,block10_145,block10_146,block10_147,block10_148,block10_149,block10_150,block10_151,block10_152,block10_153,block10_154,block10_155,block10_156,block10_157,block10_158,block10_159,block10_160,block10_161,block10_162,block10_163,block10_164,block10_165,block10_166,block10_167]
private def folios10_7 : Packet 10 := book [block10_168,block10_169,block10_170,block10_171,block10_172,block10_173,block10_174,block10_175,block10_176,block10_177,block10_178,block10_179,block10_180,block10_181,block10_182,block10_183,block10_184,block10_185,block10_186,block10_187,block10_188,block10_189,block10_190,block10_191]
private def folios10_8 : Packet 10 := book [block10_192,block10_193,block10_194,block10_195,block10_196,block10_197,block10_198,block10_199,block10_200,block10_201,block10_202,block10_203,block10_204,block10_205,block10_206,block10_207,block10_208,block10_209,block10_210,block10_211,block10_212,block10_213,block10_214,block10_215]
private def folios10_9 : Packet 10 := book [block10_216,block10_217,block10_218,block10_219,block10_220,block10_221,block10_222,block10_223,block10_224,block10_225,block10_226,block10_227,block10_228,block10_229,block10_230,block10_231,block10_232,block10_233,block10_234,block10_235,block10_236,block10_237,block10_238,block10_239]
private def folios10_10 : Packet 10 := book [block10_240,block10_241,block10_242,block10_243,block10_244,block10_245,block10_246,block10_247,block10_248,block10_249,block10_250,block10_251,block10_252,block10_253,block10_254,block10_255,block10_256,block10_257,block10_258,block10_259,block10_260,block10_261,block10_262,block10_263]
private def folios10_11 : Packet 10 := book [block10_264,block10_265,block10_266,block10_267,block10_268,block10_269]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem actual10 : Covers 10 m10 := trim (book [folios10_0,folios10_1,folios10_2,folios10_3,folios10_4,folios10_5,folios10_6,folios10_7,folios10_8,folios10_9,folios10_10,folios10_11]).correct (by decide +kernel)
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open PouringTails.Packed PouringTails.Words PouringTails.Three
private def block9_0 := threePacket 6 ⟨4227,1,106,865,8,7,11,11⟩ 0x209f812765743c1a300e23e04cb9d48f04665338a8131c0187c11680a25e04ca82c0f084b0000f812d42005c08f82650208ca8440f02628288f811e22581c08f42d90004c48551f0468c268f812ca0a83c11620a25e04c7930ab06598288f8331a4943c122109a3e04819bd80026d254d3812fc0187c098309a3e08be8440f02608288f853161347c098aa700004c29190f02628288f833520d4fc19b1a590208d852c8102864268f823125e80c099609a3e04668e7800233ec1c0823141f47c11b40aa3e0d0284d1f045f48c87843024643c08f90ac260cbe9190f0269e94c08133e0107c09640582e088a0260f0240c268f883361003c196a0a23e046694d0f045643c8f812ec4543c097b22a1e04b50791f025f42c8f8229e1553c21cb17a3e04ce52281045a8268f862e05543c094ba4600045b92f81025dc020f822e21e47c096e2dc060cb797403045bc88879828e0107c31650627e08ac96a030a5e02a8f8328e0107c615b2c80608ae9090f14564b1018b000104fc39690003e08a99640306448189f8c3101957c09530a23e309f8711f144ecad01852741347c19432ac06609c8f90f104a4000fc024785201a10f280061c8107a0700 15 16 6
private def block9_1 := threePacket 6 ⟨5065,4,106,913,4,7,11,11⟩ 0x690000e133836c809d315a384220551c25b46b9e1384144710001ae784d497d0c2518b886136e344508fc11a389180511c267c070e136c546a09c906a784d705d1c260c6e8613504d43093d138184c582e0c269c2e9623424c4309560a298c358453c2680010e2318144b119e334004c184d1c26806886133a74a30a280a2384d099a0025d8010e13420d4f0916008384cd8cd0c27001c9e133a4d4309962db306ce93a871678cd0011fa6f848a380ea384e18611c25b4170612fa020709980a2388b60a52c26842c8e23ff14e809982a35040f8353c24a8190613be1447082609a384fc8353c23c05002130c0b0309982dc408b50591c46509686232ca07819950ba584cd04d1c65a42a8e2346184709902721888a0001c255c5e8e131e1762915609a384bb02c0c24280f06133651aa095c338005168691c6890288e13261847118d08a78cc949aa42624eb46430a76a309ca062784c39350c23f24fbe12920d4f09862d21847089e04a5c41506130248430a1c0a2384e58611c4584430a12d4144711a4092784c09550c0 15 16 6
private def block9_2 := threePacket 6 ⟨5323,1,102,773,3,8,10,11⟩ 0x258670fa2a0471fa8506f1faaac4f0fa8305b0fa8143b1fa1fc5b0fa288570fa7a93fb3a280471fa5a1f2952174e11fa868020fa6393d95a7c0531fa97e6f93a234531fa7baa93fa7d08f0fa234530fa9785327a84c3c0fa1fc5b0fa084d91fa1775395a81de887ab08530fa8c44f1fa8184207a82c6b2fa7c0000fa224630fa9284b1fa71c4f0fa670a407a825913d996cdd8017f0040fa1005b0fa50aa13fa814df07a0d83b1fa200471fa1dc4f1fa4c3f980aa905b0fa92c6b0fa7c127aba6143b1fa8e8ab0fa805f909a8505f0fa8644f0fa000bf0fa4f4931fa820830fa1cc5f0faa30571fa73d06aba1dc4f0fa8044f1fa0d45f1fab02431fa781311fa5d5b40fa548020fa7fcef25a8105f0fc9615395a1e4530fa510970fa0b85b1fa4a7f78027e59689a8f0431fa904630fa7d85007a7ec3345a7d8040fa7ffed95a551f5a1a794020fa89b4b80a8644f1fa2f03f1fa78d7707a6e0bb15aa3c4f0fa9c05b0fa7dc6b1fa7773295c758331fa86c0a0fa7843007a0b8431fa928b70f8 15 16 6
private def block9_3 := threePacket 6 ⟨5517,1,106,773,2,8,11,11⟩ 0x8280117e2d82a87e72a5f9fea5427b0e524e061eada268fe8282893e88c728ae1dc268fe6c4af9fe9183c87e3442a87e8c02e8fe4fd150d2ad6f947e6d24b9fe3803687e41c2e87e8b86b8fe1002c8fea883a87e7e45f9feb721c8fe1602687e778289be2b8ae8be5d4fc44a77c7492eb62228fe348268fe7e022a3e65c5c8ae2cc2c87e3381e8fe244678fe3242a87e8a0808fe2482a87ebf21c8fe2406b8fe32c2c87e88aa8d5e1e86b8fe8ac2c87e7da6b8fe248268fe8680007e360228fe70a678fe8648687e0005e87e7cc3497e6b2e54ae1c82a87e8882893e7aaf9e1e0d81c8fe63c2893e8582b03e2c02887e7da6b8fe208468fe879a081e87c2a8fe2cc2c87e4d6c5cfe8401e8fe85cd444eaaa1a8fe8b42e8fe0d0248fe1a02687e8af0250ea04268fe2f42a87e86c16a3e8403087e7024b9fe8003a97e0d0248feafa61cde8641a8fe8384a87e2002c8fe8606ba7e786f5cae2942887e5db1a52d6d8cbc018f02e87d0e82887d98c2687e0d42e8fe80c2505eb62228fe80c1e8fc 15 16 6
private def block9_4 := threePacket 6 ⟨5705,1,53,953,2,8,11,11⟩ 0xb522bcfe77864d8e1370323e36c78cfe50858dfeaba74cfd484978417cc83c7e1882dcfe4f4e2ede0c455cfe9528ccfe7d03531e0fc67cfe9b82fcfe7cc2fe3e9ca78cfe0943dcfe6c85cdfe2b71313e02c5cdfe6c460dfe0d42dcfe5a274cfe6fae79e54dae5c01a622fcfe706fea1e6d58e9ce0f839d9d71a2dc2122c25cfe6b874dfe40c8acae750ab15e7b4cbe1e0d447cfe730c8cfe6303fd7e77469cae1943dcfd63c1401d66c8ce7e16c74cfead23fc7e7a871cbe4bb1810e6a280cfd6d6310318ea7ccfe6f84147e6fa74cfe86278d7e1682dcfe14431cfda3e0003d9b425cfe770d747e10837cfe79841d3ea343bc7e59f1687e68ebf9ae75078cfe58274cfe8cb0fa1e21831cfe1343dcfe1bc8cdfe14c39cfe784c695e68035e1eb522bcfe85079c7e5ba68dfe0643bc7e0643bc7e22c39cfe3ad230d20c455cfe77e6ea3e6e0b615e0d870dfe65823e3e7cc3bc7e1a833c7e36474cfe1a455cfe76433c7e8d83fcfe7353f8ae04833c7e0007ccfe82079c7d494e080112439c7c 15 16 6
private def block9_5 := threePacket 6 ⟨5883,1,101,641,2,8,11,11⟩ 0x44c35cfe95a68dfe37c4dcfd84ce30014f6d596eab8b2e5e3c45fcfe7d6e1a1ebd417e3e31025cfec946ccfeab065d7245c29cfe9deff38d70cdf8319cc29dbdac0a30798aaf2cfe976c020eb781be7e43423cfe00060dfe900285ee45429cfe9fc33cfeb8893dcd3442fc7da26e1a1e42827cfe86c4cdfe648d34c63c827cfe9d83fd7d7a07c87134074cfed1a25cfe7f43afce34c35cfdb4c0001dd6227cfea903bd7ebe44bc7ec2a6ccfea8c7cdfe23c6ccfdb262e13dcb268cfe91b14a1edc21dcfe24c60dfe6b891d7e7cb0b99d32031c7d51025cfea80bee5da78d58294ec33cfeb8a54dfea7c1be7edda27cfe1e878cfdd08048298484cdfd8689901943829e1da74a50091a855c7e72450dfeb9b0fa5e7732e10ea70bce5ea44ba95e3f81fcfea6c70e7e8e270cfe3982bcfebb84edeec4478cfe85270dfe9a43bd7ea38b9c7e4a01fcfe80817e3e3781bcfe3e42dcfe75437cfe8a8fb21eb1278cfecc82dd9e2d068cfe2b423cfe5bc69cfe30c25cfd316dc01d3de6c8fea8a5cdfc 15 16 6
private def block9_6 := threePacket 6 ⟨6049,1,67,833,2,10,11,11⟩ 0x554e543f5ab1c2001ca27543f884385ebd99e8f80167ca050fecaa7143f4860d907d8cc7445f8f73cd0fd99a000075891c622a9987249b5dd3c300185e9e83f8d72250fea5c2c48fa7daa219e3003643fe6680001d6fc9943f6624840211b4e641fa631654fdb048980046f1551fea5c7943f9dc0c937e0007943f5ca48c00186a7143f65c8d80359847650b8751751fd9820080f5ea9d51fd972c7c0a5e01d51fe9162f04f999ba312a854434bb86b25d10d7ec6f400641c0e21d8906f00165e13943e3207545f9971d50fd974d480065d2ed25e65a5547f9f30bc13d96d1680665c11921e21c7d43f8d10c10fe96c98a95b068b90fe1c86d47f95da732f25a040c85ab00c913e1def43df9e39242955e2818474a60e10fe61f078e34590c107d4487143f9b91751fe82c9b49786e0f90fe05c3843fa562252fe6727143f8bfb6420eb943c48f71302a01d9284841f8a80e90fe7b1ab0f998f1e50fe5847d43f9cbc7421e16c4e43f8f0cc211e8c88d43f9c52450fe30c6547f651e1f0018047549f9651f50fd474eb80041f0a10fe810cf4979321c50fc 15 16 6
private def block9_7 := threePacket 6 ⟨6201,1,67,641,2,10,11,11⟩ 0xce27947f7b682601dae86518ca3ea5433e95a6d47fade2ce60e4a07545f8790a127e4587147fa5138d1fdb182d00645c2251fdcd48d4004be0b133ed5232487aa41711bd4da7fc064931713cfb6a0100f571c7a13eb69818cf6761820110006947fad808123d5faf7c186d934928e7d53e44f6d8b330294603444fa5610137d4008c84261fc1e25ee6a6947fa6713137e75c9943f64aa8411d1f85d47fad65ba32db620e0077589d50fdb546cc025f2ca419d928f48007250b127d9c07200050e04310dad22f04f6429f50feb507554b6d23fc0298fa73058aa211119e96cf647794b0c913d3443841f5341010fec38374a392442d0fdb459500065b44425d9b8130076d109127ec6a5547f4c80e907dd72324879240c927e4786147fa21bec21e83cd84bf6cd30d02991c5547f6c680001d9fa8943fa640b123d83e718005182410fd8b07100455b3cd0feb34944bf91c0c90fdb310cc024f4172299b299800c6cc2b52feb128143f6b62da0a96a25e4eea450dd42db40b581e4cf1551fd790f202050e04310ecf26547fa4547421e33c3643fac91fd844 15 16 6
private def block9_8 := threePacket 6 ⟨6337,1,59,935,2,10,11,11⟩ 0xa1e5747f65e8e213d27c4944b65e9c500197cab5236540a40319d245d246560620417d93008774880003f36c09c475ed3f60017646148597344174d7d47780045317d1fea168f43f60c93209d2f43449f65a2e40292406747f473bb021d511328a4a5b381299166fb80f48116d1fd96ab041e4a211121d91e0300f65a14d47d5f93200056395d1fd570fc8106212222be964a41bd5cb3f10028e0fb80854a1d10fd0843641f4eeb95b499549b0106c9c0025d90eaf05759b18d1fd8d61200d5ff0b12bd954d280a42915d1feb3c8f43faf610927d830768006109f62be7b46b47fa3b0e927d1783a41f62996d1fd8d6b700256395d1fd156f880f6ae1652ce2110543f5653ec0317ee5b47fa670d73050f43441f4872f121dad09080055c1f41fd710fb0005e40bd36d92efec124f64150fd534f00085354be4bd941240065f123d2fe1b83444f6051480f157f2a067aa20f528d5c0e183a48a1511fe5be5747fa4f5e632d8863104f44115d1fe9727d8af4000d907d9388353f8ae19d1fd9361f807552ce221d84c3600c5fd1ed27d14ef400f6659ad1fc 15 16 6
private def block9_9 := threePacket 6 ⟨6453,1,65,977,2,10,11,11⟩ 0x74c89c7f63f92c09d7ca61c7f9fa0ab31d56eff01b6f70db36d8f8bb40262e04f1d5cd60cc0c65d3273ee504f3c3f69080001d7330e0679720b736d984b281e663b4712162d010004210a327d9a211c1c4433ef75d964d640a6529d71fd14438c1f72d0b42cd952150105fa0cb2fe5a25849c991abe26e67475c9f8a518358d00032c1f5e29971fe960f5d8367b80209d20832c87a3538710d9532080f6571e74ee5fac38c564406003d26853c996550da0192d8fc9007243fe0027b0778004430d135512438c1f69d08323f9500100745f0cb1bd9199381062822f85d9c40100f4a234f1fd3c11b81649544f0fd7781101671ca482be7b837ca3582a6211d9c271c7f6523860019489ad7d686050049ad232c8789f1571fd9c40100f64309b2fe88858c8764f3d802192261c7fa500f33fd13af880f58716b1df9320200fdceb6f1fd04430c3f6330cb1be93891dc36058be13dd0269c7f64e1c500932cf3c3f4030930fd04ae78c16568ad01124513c3f64c80803d26059c7f99fa274398a614807720a1c2bd9290b80854d4fb13d91ec9c0a62512b47c 15 16 6
private def block9_10 := threePacket 6 ⟨6573,1,51,929,2,9,11,11⟩ 0xa38160390a85321f5e32359fd9adc128d621080189841929fa0e0a149a2707887d6f09d4febdc83c0063c05942a1786c87da05897071fb85d2f76800607b0887e9ed9c42340cd00cc58b67a85203b03122a7d6b507800d4f328b267dada2baf95afc636ec9bc4ad8132a7faf022cbd33ecec8029f4bd800c866fa7f672d640faf5986c8d79d080209301b2876a1a2835a28122a7d9570a860dd1204f74490f10fb1f8ce94e62289cc0d106680a67b21dc33411660a93e44a50e8aa1d21f67a4c64bb3ca65019b028563ecfb6a40a622a8257d50ce274da9605816cf23178573004803a3d11aa4daa80001e8004ea7fe6283803b0659417550f05424d0d40a7f6a581605a3a0c24e0 15 16 4
private def block9_11 := threePacket 6 ⟨6649,1,55,973,2,10,11,11⟩ 0x9e2048295bc1b521d1e07f00a4ec09d27d1bc4341f67f2f948d9f27a00d702a511fd1582d43fa7b4380499f8e197668551c0a96b15689767ac56021336cb8bb66d8dd03187fe55b567978c0592c4804cf568c2405e8e43cc0867c5c293d94ab88675861611feb626847f64b8d213dae4504fb6ff0d20057383e48b67a8621a17cc21c9d4cfb1e0016d055d8b6a580003d9b6898afa440d521d2543941f67921153d9d819810638c3c48185d0a04f4601911fe8a9db9b35d2b7a049c603f122e9ba500410f05451f8840d521d0003743f44b0bd23d9d67740063eb3b982c44494879edac826d3c0fd0484771294ee31d074974430d50bd05cab4d367219c0319d1a991b6471cc0416c8e2fba5ca415019186e689b4570f507fb623749f672b3e0a9314354af6541b01196e8594b766406f03d2507c47f67044c0215a0ae0b264280e01d9c481e395971f2001910274935e4a9415d9d53f97366cc560296206654363e80c08586e6312369ca6a07177a46cec45710d07d9bc3c4d3a25aec2bd67f060115ec9e11fd9b8e380059a17149da8a9883754a41d12c 15 16 6
private def block9_12 := threePacket 6 ⟨6759,1,87,999,2,10,11,11⟩ 0x8e4a813c6489e10597c4af943682440029757c9d6856da8211d1bedc09a5a31e200165eb9d6643d0dd07dda68c8af682ca200240f1d01f5b43e866da4c0ac0a4ab0f527d91a1c8234542fd4bda0a6b40068121588d21c3741f48c0e74859c4b381e4c410521d1a70480f6801e556d83c6f00c5185002f975b318a95af4e61fe6f4f758353a2540429f5010085a3a3023d0b82343f4483bb8d59ca13410640b5c2d10e82d42f5beb402590f8d70285d30fd4dd6c8980209a441a001787244904490950fd9f08160b63cd0904129d0009c57fc0e0ed95c818af625c260a928c6b52366fa7b0412f036c914562720912a0d647f6a98470599e8ba57796cb9226da7e7b81c6961a525d9e6ca0005b36daccd0002f41f6b29fd23185c310024f53ca25d0fc3141fa763440296acfc0b44360b50bd2cef2ec86690460424970f81f43f37788966ca283a44c3391fd15cefc126762e7476592b511b6572750f18f65c47f6725060499d4a46236468c613d2282bc8d66e1800327e0f001657e6417ad9ac0d01c6590352159b20b4247398f521da70000076df10335c 15 16 6
private def block9_13 := threePacket 6 ⟨6864,1,57,852,2,10,11,11⟩ 0xdac36c9f6ddcdc009a622149b5edd3e091b7653d1f648c3e0c1d644a4e44d99bf1fd29e4f1506b0f460d1b729f559441a3f0fde612a0937a88e3029b048fd5f6f5a120c1aa7d79d76d8b98041b7214c854438bb0fdaa72b4af622c44059000aaed0698a0a0491fafbbde6d59d60698bef25686cf58407db66f8dd77a2c4e029a4e57d81463a1b19daa0ab0cf621a0a011b62b2ee45efa700a1bcc818fd6d56a404537ee2c976f801f089b5e8ee6f6dbbc0061d90db90f55fcb21d1738700f74ecc1a211a3c8fdcc49391307da4c890af6d6443069a0a1cc956439c009d8c693d477cc00003d1f49a58e5c2a87195d368f9656d28b00318f7c16ec62d32a43d5f8798e74f7395041a8a36c9f6d801002d0ca90a72645c5c11988e77cc34dbc44139b137ac876d0f1a031b4a7de176a80d013d582d5c7f6db87c041322308f24618cb0fd4be825a16d6af00793fa30c9748a8f20a14829011b8a6a8c639b3b3f40a6df8eb23d95f1040055d1e53d128e34c1f6a399f5fdb14c701e5fb95f1fdbcc26480a35441001adb6c18368ba4a1b140277d0f6cbd12038 15 16 6
private def block9_14 := threePacket 6 ⟨6962,1,73,959,1,11,11,11⟩ 0xd04960c36bb284025389440ec4530fb03fae09dcbbc7f270009990a0857e788d419983d06097eb0030025addb80c9c8f0b307f9a2d088ddd9c4d05587433444c790ba04d1648712a6b3522021c2c36c5fe9ba6c1434190a84bd6f43a0697edb51bfc7a11303fcfa7f50e68729c02da5c1ec41df40de09f456bd0bbca24460196a6768ae40021f07f36033c5dead2a201954c9dcd9ea4d1f055230450a76c233003dbbe6309ac700e303f6f068c9ddc626e0412bef349967580001fd4626c4feab87d021ac56a54ac849d403f9666bc97e690460e5b76748c5e52414097879db945e1ba6105518b09073e8da120d720c97c67e5b4540557c9bb1b0c9f0d307fdae87c3fcff31605169073c4fd9cc3e027ab88ed37e9b436055700528766ad9492653882ac47ea0d62025ab4a850d6d303a0256796d6ba5cec4400129439c51c630d307f77055cbdea9362021984e7111eda05605fce636c7fe9d057021aacb6586c8b0f303f24834c5fd764410318c430447e728c009f6d8a7cf3ea80c401528ad5051de1a6c08f7e74a18e6d580f025aa50ea24eb9280048 15 16 6
private def block9_15 := threePacket 6 ⟨7058,7,67,675,1,10,12,12⟩ 0x2e44b64c2cde0960b5d00a30dabb38f71536ac56dd1acec00612564c7f0d8a5629388364c0a9306db0846025aa89457b91023283f5bf20f2ead1a9f8af5e4c4751d8c10648737392f787ad490440252d554165b021530911be3f7fd2d58328055a9895579b008b30937840b92d6ed840410636c2e4918e308087343826c996c10520174870655518001028f3332529296ea40a8055a899ce67b1280004357b1273aaa2841c19d77c4694794205c8736a05a2c5ead84f80c63ec42529a1695d0cb2780a1276d30af4065a789b5a989207817545d200612d206a8034cb834499aed88b86d69c6f862adb024010d4b08f14aad08e804776518638a5a87642f5985bd9fdb590258335b480e476d326323a4fd1134b995d217079698219886c148680f4df11116eae922d04971c210532cf4dd0055a587554d9100508734240f94a6d2a538025f0c38489b8081004369438d7d6d48710154e295129a91c11a8736982408b63925121c48c8871faa721404012a20cc402844975234948a6cdcad8082081690462b92d1676e005844eb95cac68f715373b14d276d0c0e8035a386953990407c832 15 16 6
private def block9_16 := threePacket 6 ⟨7154,7,70,949,1,11,12,11⟩ 0xf1a2344f78411fc105878e8106b4a44507983ccd3157618c3c0c79c8870d9d2a29538965aa2c89b6ac1bc084201b1ab5bea4c328503c33238b1e49e40c5dc9288c98e610607322c8e5267700cec0c6160a9135db70f5093a1675e4876881bc086d0aa2985dc230604947eabe75e4589dc086d227796d934126033b6497a70ef3cef0b16829f789f8fe3fd18da1a7825f76d8df00567f2b7c5b9c00ff07179c18c2a769903c0a63486a0f48e43cd0b1b5c5ac7d74c11741274c100118dad0530c58fc3aa617644e10115f60e91b9ce92b91933ec96640f5c812c194da0560a396822c07bb546e885f69065c0546915fa72e0b38d0a393a4e853a5991940245d1b5270dc70e109399883a52b4003ac026368b79988fa0ae0735acc536d751d1b0007329239efd5d2eb3f5a6a2a648faf03fc10ed22a6b0e99e0fe033d2c1ec2c721042c92664c03925d7d1f10638e64c854b5f83ac1245d05c0d7da127415500022c457669b44066d033997de6100004976aaa66264fc80c20fa59e89bd8fe11603329c90b20766151c055ba8de0ec89c0ee03345c2002be570a040868e35dac98ea0de032 15 16 6
private def block9_17 := threePacket 6 ⟨7250,11,63,785,1,11,11,12⟩ 0x524752b57224235125ed1bf8c63d106b67e53a5b6ee84180edc90728d58d83460b973a3b8582bc910010510b415b0a4335616d5e217a2c668b078105850e5128b2580d06120e52a6365991781848b8d11c8a5e0e21cd2a8422776dc0038195a412b1acb110f404154554856eb484b0935028b518289823906b4366ca8d70c2430035665721978d144902b51f7084c6cd609008d9d166a7bb1229c3816d0b842c6bfc9986049b08e91d9110e506b552d52ec2bc11d0105a08f31238d837a515437809022cb00b00f505249a51a625100c13292924565355600f5436ba11ec501ca07966ec62ad6cc21d4065a9aa8932ae1c8011b5764322eae727200059b11c975aa12080753b0c7369aa8f2052a528e070c99f4a4a14b6785d4af6391140244729148859f22300f158f3ac796bfa3ec014ee1adaa58dd3a403d24f5245d6e607680f5a852b105b558c008b3daa5aa06be80001245c05e895b3f0ec069414bab68a97d21c0357ff373228de10502b55a1d2426418f703755a9e7281929c4e07127675ae967df24c0d5469fa0b1b65a5818b1201ca2d6cb4d180445714f21c8de35610c 15 16 6
private def block9_18 := threePacket 6 ⟨7346,16,53,866,1,11,11,12⟩ 0x5be7e4522b0226024d9c0b698d89f8e7021326c8d92ebd6798add556cd2988bac231d964b3b24caaff2d816d74b02bdcabf11a0a96d7590776c712bc05c3b1f8411906121073481c9cc62bfc20003ca0a29149aadca02b38953882cabc644020591f1e2c38cc8cf0616d23e434afba8e01c5502cb2c49a0d7a2832467fd04f098000005310e8957a4fb9424123fab437ecba87064d26d833279318af06140d1e4376000b6811d486b52918e2947061419bf2d96c58eb407c525f63bbabb49c1057bd2763927ff24806d8fef9b63b4701c0494bc4686f2b6a15030d319ca204ab517e08163debc5d2b1890c07d9e4b4179b972880b5263af2af262a0e81cd8ee502a083aaf30612ee89aa3e49642431d149810a89abbe83ff45d5d4732c86cb007d7ed1ea19a0849809d5d22d84329632200fcfd6f7da7ab514c0a9671352596cca2e83fd0dd5494b8fc95b069324b18c3eb9ab1006ce94cb939b212a40714c0948402c5703804d8ce6bc388788df0612b39e902ec26e2807cf6306daf9d3cf20e72375f8c429ecb1c07d399950f6a6bc940e14e068c456bdc1f400d56b2eaef8be8df060 15 16 6
private def block9_19 := threePacket 6 ⟨7442,17,61,776,1,11,11,12⟩ 0x6923b44aec0cf28284ebb1cdd2a663781252dfa010b29e32700d5534c41aab601052215245486be787300194aa65accaa983c408b319b492e2826de5314af46d0fcc442740d31e094d2d659b0c81353f48f91fb274a80e160d24a4eaaf72f0164bf2de5ceae627417f58a4dc766db25b82a47c65d420af211c0a73126fce731561f80c5448e5937af29642c52d5b129fa8d72501256ea9ed3db9f28e13f517aa28c2c2f3400d54fcac9248ac8df05f392962cc2e9ee40124b4e36c53a3fca435335d3a83db1920000e5ae69e407af618007f6224783dacae2282849c91d8e7b7ec561693a96ecbd6dd27d42147ae3641c8cb99b0df7e61be3be683788554892634a995688f05f2db2264aed42ef86947ea594b3b071ed1395d1ee0b7ed3cd540755ccc30f9bb82660ff18b7dce3e3d6d2458d81363b51874a3e0314c4b3059edf23e85f59d14f1baa38a4b05f6af50a896ec2ab40d552502919b1823613f15f1822b6393068065ab64025794c89f05f396b6a3c2ac28c01bc6c4898e3b1795807f60eaf921ad4ab3800554971a94aed49c287000578ae2a7caec0751ad81b2aa6faeb02a 15 16 6
private def block9_20 := threePacket 6 ⟨7538,29,67,1024,1,11,11,11⟩ 0xcaea60d76c88220293aadb1276f3b48409bdf30e62697cd101d554b1d5d42baf9087aec9010adbcdac0018a31c6124628b904775c7607ef3d90c06740d66947cf956c21123f24657eeb36400552f6c2cbf1699c315c69428a9eb521a127a83ad1bed88cbc5b9b4a8b8b3d50bc12410e25b0b8624cc202fbcf369c4fe79801296846b8a9c63bd60a15992f14b4d3a4205922b33a59c6092505bdf6628c46c4a5616d44f6e6e9453a15047d1c87cccf1680002d77077100ec0ab61c1c2458cc14f1d220313f935e554cb2440817b96a9d6f128ec01db5478d006239a41852ad3ea42ed010c0676229b90deb7ad60a5c6e7ccaa562cc204d6818170ae6797c03db0691527621a462f9b04920c7d05d8e5b15af27573dc8cbc0319d2fd933f0081c01b45569ac1de7d7e0296939fac5ea041e22784c6189b6ed0bc06798a700a94a2a9204d8d1f1990649cb60195c9852e5631a3e065a130720d6bf277095baae0197ea493f221bf4780c4d79a5e4b18ba6fcd0dd12721278af9b241ee4aec001f44bb8f25f5ca60cd000cb8aac8ec2206510308a0c49eaa4064 15 16 6
private def block9_21 := threePacket 6 ⟨7634,38,109,883,1,11,11,12⟩ 0x59c3d48aecf2030004a56cb52bb204ae0b34cb472496810870f7cec1011e382634e5b74a5ceb39a60800811cf24f1102c910e01cf28eaf6afaa44864d2cc7ea4349ab8c5710349bbdc2a200072074c88a33c23b33b0e06542098d29ac109400acb56c91fa94ad6c16957f3c087e4792a00eda29c239e905a482035ec1dc4b692084895cac126261a342020731a39252feab03a00dd1a0b49438c64903bb3f043e96ac68448abd3dbb239290b0a50e9357abc89ec8400004d3b7285d5aee05c05f68458ea36d8845811c6ae29c1fae4a1934b3e243457e96cb7802c82277c54a7a04e03b286aa503e20cb681bd9a8e71faad524213751fe46e7adc6298155408cd99ea5f48c23b0e57cd0769311f004d6db5e36abb7a740bc 15 16 4
private def block9_22 := threePacket 6 ⟨7698,43,131,701,1,11,11,12⟩ 0x5742a05b30e29a8364abe54ccec99b3349149e22c55e3d0b412f5bc14f22cb3a112211358ab8ff2e92df4005adc8d920ad04a09cd57e85861a6467c02add92274a4b013da0bb4df8490b2cccd508744ad442ddb46a2e14b56fdcd1faa512b01a4aa1c016e9ca3de1b15d233c7cacd52700349a6444ccc2a9da10b8e33366aa4328f8165f34d39fe8000b90a367ca0353aba49680e593d57962a7948a1f95eb2a461b1ac0000d4cf24bcd4ba7c9b0d94807d2446fe11008c5b048392895c4340e146a854b16a0492052d82cf9105b7f48807553fe4578acb8430204d3dc33bbb5e39b21d59129e5ca8d1018255be48594eb9817a2417567b8a16e72e940051be1da289263c56eb40165ea52cfe4dc145d52474479560fa0f157d2ca556d108983058bcfb15399d08f12f57591b3526044203b61a15d154b0b2a61893739b3092aac9084b492e4142db180c017166566c476cd81d05c4d295cae9a4ba9b3f92ea7c2f42d403a0875dd94518dafba0a223357a1889a65d040085d32423ff8af08115b58eb04792e977840557f123199c1a0de05574aa80ce6e15c60745108e41fe91026d0a2 15 16 6
private def block9_23 := threePacket 6 ⟨7794,53,71,753,1,11,12,12⟩ 0x68242041127a2c00212d84f19b133241007156e5e27717536070e55f41742e968a12826544068fc9524c38003d5df3982272302033734f71b22277cd21f0fd6246a18a166c15027d64e1382816d20620916862b63714942cc19d48f71aad12462721896dc13723b6455ec27755a647be162e14a20949e62fc8149625603d44a41c2e13da3124b54b122a3b35cc25805940669bcd16900000050e833342b73c2723f95f523931564883c0c54ab63ac4181e0ea1592384772755d83dc2254615148595cd1c306d3ce53990572437805955872e52922a3fa54d65c25f2bf5162a00197442794d325e0ec0f16df2fa4e76447de4b13e35d83a75ee0560c14fc5668554a94e400174547c2c76eb1df1a156c1c02510001de0cd7405328ef5372b81373335d6b6373e17014157e10a22d4ea3020bd489708ac166a5be2a54735258515aa22519169c27c3535e61b61d941361bbcd1182f10974755ae44980c1721e95df2f02bf81f2c6167530663aad5822760596952912173585829c16fb4142ef62805c0c528f4da8e93293aa0477eb2502c97ca27603548127e51742863f04f73656a79322c49f01f5e02692416fe1721e8 15 16 6
private def block9_24 := threePacket 6 ⟨7890,43,161,694,1,11,11,12⟩ 0x38bb394d6cae97839591ee9d2eb40c702115a67d659aa86d394a49213e2c6b5a87b1052f592f236f21760005e3e10b1e9d1d10a0d34e8e7122d827483c50c258ce4bd9a805e55258c88eb1522507fd35495154a18ae441d4b3c0f83b20e210785b11aaa9495148e1f753869ccb23c6ad84e4cee7fc92a16c5205d32f59290a97b0405955decb2aea80d3a08d4fdbe5916dea1e8354f04fa1b4a7648c2cb486390826ab6ef824511b1f6ac947ca10db654bab82ac1e2803c5446a7238bb1a6a4912a38bb23e567310b15b9d1d228a62cf331d4ec4207726963687e49f640cdf9308510ff7ea36c6563d6ed93546c160aa6be0c6120d2da98f302b0f290145ff8a619b953a4f0d35d3d6181aab6a58375a8e98d4ca64bea17d49928c5cae3e3208040290d24d9a780c0f1569db136edf22703c4de687a659bed6e9f900041a9ca43e3c0aa4aca2242dbdb9941e166db50a92b3e849345ebc921688f18830fb549cb780aa7a8b8454e0a43c3e9c9c8410159f2505f2f4ac08054c2a524d9bfca6c10b16e20c5e2d122a07d523ed0600b3380005128e9272decd2c1030482173a98b0d2b034e 15 16 6
private def block9_25 := threePacket 6 ⟨7986,47,77,695,1,11,11,12⟩ 0x3863f0786eb82f045559332e0ea982a042531a5e87c256c3c82b575f015f1b829ce2bb725b33456b9b410004a9659452b46cf44632d95f4856ef14601f4afe8dcea9350bf0b3527e5387a698e409a5549f5aae9883a80657c89f530adecc205e5e28e4104a556d8a2163e864bf30d09083451ab69e8aae95d905b4e464093f08cf708d59a4c319c8ef43b5ed2e9a8d4571de410905c0a29a3c82d2843215cff6786ace07181e51a3566aba8c25b023441be2ab210caa0a35a3d772eb8c725d19f47dd7da0317c8282f41e96aac79424c33d30b3602b8b06c080064b3a82cf4b724361456b6aad1331c83787c58c50e237ba91d008530aaa920ead554825d27d171a6b6d34a41d679b928ead78510adccba63c5db3c3da1496384807a20008d09957ab45c4ab2bb980e92f8a0d3b6f543b803627cda1569404e12e30f765aba2a514000a5a3efed1bb304b2049563be8946bec93821de9d00a1bbe1e660a160ddc12db45c2c8404795be1e5afd4e82753c9b56aa254c0540cd2637ce0eb489dc0bb5584e08f2d8a4f88f53ae66a22beb2d24d1743d56eb7038000055ca6143918e41c1156 15 16 6
private def block9_26 := threePacket 6 ⟨8082,57,88,649,1,11,12,12⟩ 0x6525f747964622d0697d752a9d53e20d90dd5332313fb6392af4e16082cb33f46e3715f155e6618ad37e1ea0515b324c2f54405a1a315be7c5c5128448f0c950f6f0c5396612727579f19030560a56f0e36f42e04117ee28b09955068ec8d57428b0413db6079f956828b4e95461b13213e41630418144ba8c31f33b75ed57d1d035d6122984dd8a91d138775e13b26d5eb605bbf3720550d57e22a54792c44e33813f056b8a56a01772dd5d2699b5b6bc4bb2018731f03d16ac24323540b631c4587605d0b95f88277eb6d93aa2610002183bf7932e35e931035b5cb6e52350b351e682ce184222e32560966ac4122f2504d97e626c4b36f211409b4ff688d0b6ae1811357453b34c570617f3158501cc2fd7900000013ce51e9777fc2e31a55bf7d089d8dc1271d934a1c831f4426035e567b6be99741228908559a4225512be2ae4db5c87e0c397fe1ed1d15bc669bb75651742ad6092835276d33fb0af25344589968b30c1915d6625c0389e51307159061ec353064ed9f93411ab2d964c4e01d14cc6b0cf91162d13b16e525e31d95a24a2855e31ea41155525a1fd5c47c9c316944b91058202af39d5264eb45a 15 16 6
private def block9_27 := threePacket 6 ⟨8178,61,173,966,1,11,11,12⟩ 0x52b52cae6346340334e8f49ea4babbf65fd0db7e0f4adcac613a579b68c60a6e8d22352bab916271622d00a5e30a496e92a569a49563dccaca593698754edf49e88b36cd60b590d400992b928c4545b1ee33f48992571c5379cf9b663ca200545a29d12bc9a9cb23211b9906b8e43a8806850775bdf6a5e7d34212abb2d69a38c80933ca8d059b3aea72b201454ddb616b722f03e4dfece45cb3a9081955434e473aa3a89037516fa4e328d98b021900053a97a38b0a08d57d0c619598fc905f53cdd3595e6b21e86c5739da2f48efae83194cafad8c2f4e29880465e55cfb92392b0bb5b229e682933d6d385689c89869ebc2441d3fdd3d86e346bc06552bbd262e984d64a397893e05bab7625849cea261505c02a883a948c29068adc23187e59fd6824fa46d122714b2f638b27babf106c6123ca3a934caa3615144a890eb06438b055dab7dc5ba6a250cd353afd15a966831374acedd562ac621d36138fcf1a7edf3e6400450e1da3b8d2ca88cd77e4bc8daad28d02350ef545bfac78000d5367b70e6ece38d81a53ba15c548fcc5608d449e5f49aba24b0ae43c1651dd8c69e3456 16 16 6
private def block9_28 := threePacket 6 ⟨8274,101,173,641,1,11,11,12⟩ 0x6813e275300851875591ef9dfdbbe1c724d686ed189320c764b34805ea3d2ba60ba19961cca77131707b878631b3821eb20b5c3e14c7576a2abac5c0a453bf5f682bf712c0c17f5480826ea02f05b585602c449153a75bd4e2d15afec088d01f5f76051ff9f35b8a1553dd13882fc0598695f5290533a1e1f01375ba8e4a4f17a828c4d77d4f28badeb6b22d50ed8d93f22c4708356af5161ea9043c2d5693f2a872dfcb380f533349ec0a6a2ea5b931b78684a496d3928de875fa90a6720e2115aec2f95b47a17837c9c214440b6650a3d13788ecb6b24c2c05b61529744d9b29e524100039a816e968712858031a61a8b72be2594f8ceda96fac4c86c4bf5f31bbd152af5b56887ed04269c2d04c5bfe5e503bc620c085490ba142a8102887159a176ab295b45c3d92fc9533b6bb2f349d5a420825fa924ba9e772353a9aa8042284c5036e75f7aea5662296442aa61a770818645c9599ac6b25a90137657bcd71b3686c8925696712e09bc4b89c1526c2b8527080001f5cb302cce8e40270773879ad0eb0103087f4c92253a8af3a30111816a851ce8ec6b800586fece1297138876c 16 16 6
private def block9_29 := threePacket 6 ⟨8370,121,229,746,2,11,12,12⟩ 0x3a5566a14af73d5e244a8c8c8442c70bd36852b41c22529a28ec1c963f4390972c5efb0a213a10be0d8acbaf8e3665087a05aab32e9788a0001fc45e9a88888ed56857831cac764d08312ae43387cb0886212e622877d222f762545b96596aac40c1780004645089ad59254a934ac958d3544a08418bf060525d9b357ab424f427162a31857ea48a6aa4657bdedb0f319a13c3894c5684cca93f80901c43d49895c289eb00b496ed1d142ab0983309651792d273b21829842147b5b0af29b489710a4edc714f6aa985603f55004a49eabeeb3292c6198604d928d892cdb573e486466aba8ea0004f1d6baeba85e4da78164327959c870124a4458dda4907256e3d02394b64989fab4c83b01a5bc1cea1c2ce454656956e739c30b8989b0f2553d7d32bab9255c1093434535d68f396315446b494d4aabde44c7e949d69bcbcb758290785631cef0b2cb6924a5165584286c9a50c787053a1baf462a787eab395902bb588c0f8ef24244609b5342afaec47792f94b29b6c4b8780b65f8c6b0a8ad269210f16c527d594948a0012a57796f2f82e342f47815dc1fb44cad5a090e44ff96fb092e223804614ff6e8b3ec438b40b24af92a67227be91cc60 16 16 6
private def block9_30 := threePacket 6 ⟨8467,183,302,815,2,11,11,12⟩ 0x4094de9bd36ca1d3713e7b5904170c7d207d581b4b8414a49fa3393698932815c03aa84956dc137e12027a22a9490d1d85175024e1912a994880958f60a7b13b34569458de00a1e958ab3382d8ca3a61d1621d877d96000762b163648aa4d3b404624170aa114615bb36a6ad56143c8c93888c32615ba522a4d6aa0ae299467ca99ad9fe3384d961be11031770424841512474a7125881ea796378ed30142e3fa06978f450a497e38bebb5561eab7c92222d423d5a6b2f78576c09e0712107ed1118643303e93007570292662fa2a9467c5ba196c610e0013ceb537c125c3327d90002986dd6e3ada1e547ac3f9f545244a7091f7688ad93aeb4e8394f730264d53b3a617d6a0a4354572e21a201434ad69393b2a673495803467a95993c05616aba574e16578206a118f32e80d7031604793deb477b172618a2c9678aa55017c121632d44e97b0192f48b32c17dd4287d96141b2191497cb185d7012dc23160bd277a94cf3608312ac4448827d792525126c00004d6e34667fd6154b448171079d0116490761b9544dfd7a166d4ea95159b54e97d4129222a91c3772e5d2226de69926f8ab2c96262960395a55049b8 16 16 6
private def block9_31 := threePacket 6 ⟨8564,163,271,998,1,11,12,12⟩ 0x48763d8654d91ca45900025350d59d0941755a66c8c417ee1c01970062825135133f445d34214836351f35e57d44c632ce14cd07e0794be3846211bb2c74233005b2be326d0760295c75ffa494a91d83d95451cf42772b09c1b90062545435bf3c383d41d69ec5771502e12132d5f5c3959c49036778d25f56d3210a81957344a49cf4bf2de5796602734d52853064595c021342f5b12223ed674525a8b1e502e00114a2645734f646548142c1903f34f24e02193b3674d676fb01f0f54c273d8599fd07e18d4e873ec3156308c07944b6c7b892af0c802549a2824833cc63e57513916d32b22c0451291d546b93351910e1895c4659c2d1b43b94f55b181c8555bc3584a96b94d5a815791d42fd39a26b55978f48a5955ae32244758428e1213d1677d056a525c0f145c48a45988f0000d13d35e84d51e924c42951d5b8be38091c32bd4bf3084cf1bf48899f376613c256b905a13d6674c696b7cf16c38549e1cc43b4f52c224547b2f54dd68f0d61653d566dcf96ad0e420d61d5bfbdb1af3526c559344a79b5171140b12844929cb3195ec56d59d79e4d185517725139c5383e166d0b61b93425e3c1d6c5013074 16 16 6
private def block9_32 := threePacket 6 ⟨8660,277,359,925,2,11,11,12⟩ 0x3df92070915c67ad9d75eb9e56943fc9784d50529616940530869522388d1c56283768196f616c3e55a9e636e93520680d138a4029317167b47050493e490170c4cc949432cc38097510301515b340291945e889059566d216e15221a80b1536e6f41d1bc2a22d5358954f1959633c3b16314209415fe0e00012258a721112a26c0614f5ce36d94aaaac7d94d640689983004c149496bc384a8005dc6dd6b22c412924985d03d4d409020146ebeb8895a629433100042a8dd2a68811c951368a7718b9198275508c4555d6c314235114e63c6c55a6ad46f9528c8b6c96b70000c558bc8b9813041502c12645c2c7143f87c9ed72d4aa9117e61c0209592c4b309639648559520e1b6c121b68c6f552f40e9316f81e4181410c399256ec8a8270 16 16 4
private def block9_33 := threePacket 6 ⟨8725,191,302,954,1,11,12,12⟩ 0x44025455912735d5d56420000ad45f696db5a2f09d13d3dc61ec4933f5679fd61c8108f335b0390013ff68ad853ce4145651653d65b32e72fd1bd0002304e138550436d40968ad697fc05415923e1b643d6716c79f98683a84af6980ed19b4266adce16e207e15566a3cb6152894a09f7592779c416e30d41454326bcca35cf20919d41e25a4ed5eb48b7d122b4285715e304f09d436657d5d13d09c1873234999415cf0b91c954e2cd4e74f324355d41c665d6d7134ab1f164625a4e52b94897817cc2cd53f8400390dd53378cdd164424818d22c2574ef3b953f43957a7a684d36b5e155d3ee675d9973906f15552f7a24bd35348796d47c660c353b314434d51d61cbe58a70811912432cf53b49d1ff39146d4b15656d11bb1114a571eac96f512f1dd4ac702c313434859cd4cb1ed4b515908d13d41b663d4b33542f55920228551b8733e14352212735611d71bc27b5096c1c2d65c04315d43259f84530154b9e553f70be3954779b1ed403669d5f1f42041a12c62e561953d1cb4493205a5b2351b4c519d424695cbd4ab23f16144e1aa4313e35e59e113a3b18137b119531541e689cd95ea0f11ff5e4660c24 16 16 6
private def block9_34 := threePacket 6 ⟨8821,241,337,739,1,11,12,12⟩ 0x4e64b63ed69a73ec0d3382f416956065fca576426204d5715538117a83ae5152e545a8572c403c0bd61b783e0d2be41511f4a15ccc099f819e3d92d239741185201c0a56705babbf71448a19968d5654714105229b58be4ee80d84c0960d95b663fc218960c91351ce2204ad54660a69167224448f8a56ae5114eb677d3fa260ca0f55e72c74ed3fe5849b163a7b3c0174a0630e955a637cd99eb1de30f1fc36d4574ca1961e940b2414953fc02b0eb50e669d0576e11e0fd49b59ea8f2ef4767c129e29e4cd7be00000177f4809974bd63b50d60575780561678d3e52e93737519a612218f601783e0d4a02b60011f625e40344a4ca9a93c52bf4e979b225359575656c4584e01d09d8fd24650315f1cd26d66d5fcbf56b43101d5533637cff28c0361095892e85bb43a54a9a587935e70b8a60460f15966c7b117fe05e091634628bf15e04473e137724d4458243790e555464fc7d8bc2701931da34f5892de2144a56dc2a55233c205209d5d3703bed2203ad7fb0df22d50500018c38d2502815314cc27c5054e1663d2b3b802c05d70282f7f93684e099d531675be91960660f54f5650d2164411416b0d3249488 16 16 6
private def block9_35 := threePacket 6 ⟨8917,295,379,877,2,11,12,12⟩ 0x3ce0de1c0828917a585f89278e428145129413c62e04bcab2aef62449b824c49ac56c26ca938857896cacf3abde249305b06d2994ca99154dc5712b88fd9e53d04904825212db04028195295c50e4a3832ee926350408432bbef5978130c460930c131202405a1062800294acf38f560a23c4b8b6c1e0a8455b8660ed2e5914282966c158120a3db256924b082d835262e41c87d42251696494f232bf551a562c4d29ecd9764a6ba26f45cb0b0c31c856f9be6ee2e1e7c0f6d6465a2aceb9d84603955d4acd0825388b8f497b92324aab550a900a52d5a4b0225640a00e95f76c9bb4ab4a319c4452cbd52830fc19418d49a644cd2b2400003250518111e2a889392b93aa2443eabb105004e52b998f192ae824832168385b81cbce9561c35d2c84ce9290669096149e634cdab4b0b80ee47e4eedee4b20eb575962212a0b0a8ab0062640001b436ac3e43e8592854573e8932222c2e58b41c00b2bace7f87d6fa01e08caeb3e15d454ed15a36a356640c7d6c30960eaa3eb216745b314012b298440894555a3a6388b2519733a548052c492baee9374957c09a050af0906a58570515249acf04148711b7201064a4233ae324d48560ab24a885312c 16 16 6
private def block9_36 := threePacket 6 ⟨9015,323,326,975,2,11,12,12⟩ 0x1fa3da65e9590768bc51b1aaf25a854d3693116930f56cb2f3d99b45929b25e9488cd8d949738215384bf59442305c0d5f66e2b3ce8a89d34c16328ea16b4ce94587c4e42224d29bb2f13ac3173d4adebe25d859303ec592936d5f83173203506cb2329227255954592520ca5768f56440bd0aca9f3d967296aa05aeb2c56df06c918820a3cad0f8c60be51c9b6b012dc41001f16458b4808957251c8648a52963c253e2900014616dec17488157a1b5a1065c9d230e5168e547a53c490a5bb2ce365a0c00000242c9251093ec4a1888aa8b8c5d24b8c6802c2b1abdf7192c805309cc4314826c59a23acd82c8a4ce90d6c18f0288a10b50e7c4668490222b56fe574139e4cb944865173a814898c541c28b8ce59b175280c48c93a9332425370a5c3121e866aa8165718614ca403396445c64d50d12c8e828b8932c54d9409421eb30563c82bc192a0ccf76c5284111074ab5bec3c847507dcd72a10eb57312de0ef0c8a3fb585ff597037c27298a4e08c152249b80e80012c23a59388c42828b4d2d8e941817d14ca67b3d5ca52b87f49523c08930c92621ce046a7833fdb75cea0844025e0a9339933e59193894f921a3b4c506ac36287ed6d9bc 16 16 6
private def block9_37 := threePacket 6 ⟨9114,317,369,819,2,11,12,12⟩ 0x2241952aab2921626d503965a61215248c93d532180154a7834ee8c61f80e0322d7ced57d182a836384d5d12224f590c778ada9c8d25a7d9fe05e0e892d1e3bf8898cfb1862e7e3644d954766dcbb182a574d04b2518176adfcbc4f9176c62c4b4abfb2ae3960d8178432e7b00314969d76097cadfbbcdf05fd06e05729fad1f9f530509807eb6f97f27056588952323dc74ed8da1306b118a81350e626884048212a3ad137b93e2580978a3b94027157209c8242b24d1978d36a4f44b08d299c368636062cbea3466a0bfd00017e080a6fb4be874f34544002eb8cd14512c444352688212da454608a494d29ccd21a0d97d1e63049a39942fb6218cb8df2c62fb17a93f115c166a7834fe664b085781f2636650d5938648493cbc63c9bde62b0248432afce6550664c7bbbd0bdc28f258615cea56cad48fe05414d0683d34b3816e2555b549f944a8bcad32d93173653c8c81000006542d9c33733543300f986b26249ab3cc139bc4ae0d1190a84ab169514e4686cf6b4a0a194f483cd6da12b4e9011dd6347f3bc8ae70f10fc56e183f0d265c2f41816d98537b4aa70f70da43c89a536a6141042515cc7169f6cca0850be5505b7af131368fd27c 16 16 6
private def block9_38 := threePacket 6 ⟨9213,347,361,1054,2,11,12,12⟩ 0x261488ba586a0be483d2ae41a726c1892143f6adce0b0d97e80b431cd9d31a5aea4d0d151c7babd4b058c505651f5a4f24215241623596933a594a659da1ac4df139156283a7cc1e149267ac90b3783d0365629ffaf444ac9f8f8175d060000a0734d69f5b3da31232946d66f511171cc2f8914a50c9d5e246c839294cc9f95d71f2e30d09f2a4d34d4f9d76a5825e85609ed5cd0c0130a1e349e794ec832828a1a65b2b916d852e354acec0e5e448fc108192824d47a3d61f01002c908a3f22e4c8169ec92df08248f55cd0880fdad23bade2526d1f0fe278888f1359061e13b8a24b3f6754b508d4492aaa9788460b836151cb5995b03250bda333ea218770ed91de456702b09a509a847451de05aca4cbc9094096a2d1287786c0e4585a101e74b68ee9779379000004a21347e5f58cc3085726aea394391b734e31c9a7afdbda57b476885297cd1d78151928608caa93e25dc50b1716542c3d11ef315e60bc0b4a15368e2d5b4e3512023e653a8d159b54434c9561762bd5f7924c9c2812d539c99131620ac9afa0925450cd2621325329912257b02312149f7350692515c5a84b22244628f95252be2c4ae6bc35d85c7876084a842d059e4 16 16 6
private def block9_39 := threePacket 6 ⟨9314,333,393,981,2,11,12,12⟩ 0x1903021e8a3d357eae53916c13025ea4e8aad33257645cbfc98629064345a0442946d7f9c514020e3ac922235c554dc96ca692d6b194fc92b20940a0a3a34eebe464c4f0a4216a4c4a7162c2da384b223cd60a5cea048a92900d27ae1625000074aed93a23b57c1ec2682816a111c163406e124ab03866dd978e0a30428a0a4733d15f39a76ab9d035074522daef3eaf4017e3c901d2384a70b91cf39458281a83628fad1facd6641d61f4b51c4dbee6055244e822466909dd3b65864b8a3cb45eb764182d05f315c98cf85370588998ae03d460458d02e8622912d39a498cc15415e8c41e5bd755b06c0ee2c710b538171c1b61d8a7b323e7646188c1192bd301b8094c16af994833940a8048c42b04f28e6d27aa57603464b4a2e9d9aa656c9b693e24005cec7d29e0a40d4acf3eeed95da82d82c258a9173013ae554990acf3b1dd55198bfd2ca8b0d37ad26fb8e15f0a9caad1bd57a5faaff2ec41b8209554653bf8caf05b05a52b17e9f42cec9152095552594cc8b01c614652959ff4da7c40b81f15c37abbf893422f46a4370b0d462db20ac1c955166cbbc9c92e22575c048c926acc8b733115067367cccb80a00005175a7f4da000304670 16 16 6
private def block9_40 := threePacket 6 ⟨9413,305,311,860,2,11,12,12⟩ 0x4f06fec7c96b8c31505445c5f6d263a3d85d92fa4f79d4a06af95005cecb456ab1e2000001518737d5ea2eac417658fe1571e32183e87515ae391574abd8680cc5531cff37b0aa60876969073ad25176a79cdc6408600ba2ca8cbd91195418e17f314a7bae7539ccc15c2e3a944a114fb701dec89d84f0a04bd93923eabf4e773f16b9827c709858830c054e5c6b4dab2646c6294705ec7fc9198f59e54d553ae5b2516915065523701d8c92285e05a5a9609b1b44fa83b0690cb2be4cca7fb85edc5c4dd814122fe688b9d2ce35345c96e25840595bdb534fb22e54a3914f22bb4ccaa6296cf852ed759b7200043c8615096fadb6aea8a60b05ce64da0b249686a78d634828c64ae992a0d853f1c1f6ba1aa5404b12734888d8b11398cf6456cd9d9bb55e2640b15cc7b2e892ff3cce3050296fa7aa7c69d131d9411321f0a82b916ab596d0806c485abd53d191a43f85897d94d1525461b8f69cd56f78df581c4103c2970a74cd854619853f2a0ee03b093171160e89b8a12bce5351a4e792d90f9b8b12b60c0184a8a373ecb495d06e08a42678ae8d4e24eb5bc91822543e5e8c6544cab74ddd869aa71100ccb4043de2a50d58ba78259a903170 16 16 6
private def block9_41 := threePacket 6 ⟨9516,443,467,959,2,11,12,12⟩ 0x32330855cba03b71665a86179d12f6d07481963868dd30b080d004a4bcd1ee442f36aed2996417dfc28a8f8a60f3534d9a73cc4f68991697ca20415c94ba414375358570052970d099d582e014048af23dfedc86dcdd1bdaefe25e0794a668acfab65b3820450551962c2fca8d678136d4538c89c80000145831dc352acf008003969285091ca4c3394824a8920a43a3166e880d5fe7ccd2acea00a0114c00e657023b06d858d5e4791b8098890211c53299cf3220003cc3e92a546e8f4a4ab384805ad2235ce2cd81e40014af68dcc295b10c8575909fa2df26f69a91fd50a52b788c302d30f05271a0f3d24b675080525c35c4aaa59ac9c7e415c8f119a5f40f010958a5fdc1ccb111d1424bc50a1cda9885ac5855f33ae41a9d61aa2005289a1b34b1e81ae3b931049479e9e92a647c5765c1edd293c36c5c150a63fc8896083285e4ad51da4227de8c6a99a9d21a3d2949a311c352eda9b14341c0b80a96467eeb709d72b747a4864ce9a829742481a14d565acac9fdacfa184989065f9a7508d91b971786272cc1606603454c5966fbabb40fc2110aa25647aa8f36c4784ff16ead9303c1540615d779bdaa9860a30ce5a8c7c8fba4f68bf148 16 16 6
private def block9_42 := threePacket 6 ⟨9615,379,491,889,2,11,12,12⟩ 0x6b780fc3cc371330fa54d19b369c5947e2bf59b014035c94c1b3b97511c5f4472d32de9d3900015c378b4ebd06b4a4c078d2525900001a9523686db93a6c4fc32523949e6ba56867ee4656f687dded180bc1b64c391da61d4c64b091d1f033049eaceb937798b0d11a4b23686007396bb798c308e406e0b4544da4b5d35383402416b7512acf17022f4ad48781d01b2a9cda3b1181a0c6230b4e3dbe164ed141a18282e9b9339804060190a8534b6b740906803c23ea6eee316aa7179a4d4797b3125188048332ca8eb5bae18327e5d4d0a230ae3599dfaf484a0ed0bb0d7b40ec000b53c12bea5cc9d2e682d14fe3849b1e0000aca83b406c49b30ed6092e54e1105d77e8d66ce9741e40b0553994354aa900e81696a57f0c20a9c2634ce57191261e298e1bc13951f67ed4cbdf49524a509d3ba2e2aa44649d92b83814e8aa330513653e99ef6520c83806f152a45a97a9f32864cc5d9896162a2d42346195326a2ccf1381babd652a122e65accefe7832525687d168630fa14e4bb91c667c5d88bd0f9756050100a88b3eea59c6dbe705272495d0091e734f680ced8cd0fa55d1a9f61aa0267491d4423a77ab07c91924f4ae85e87b2a3ecbdab8 16 16 6
private def block9_43 := threePacket 6 ⟨9727,421,508,1259,2,11,12,12⟩ 0x5827e9978a873e0d7649101843c27bacd7aba4ff7be7a48d922cc7e4de4c9598c9f0f3bbc90001362e284315b2a195160a700322458e2f93b5685d690bca31c6845ccc1d7ea754b1b4696930bf21c9e1b3deac5db84bc102a40ff77fa5e787a700b2527611552c9a9b61c2b276ec5d3ee46196c9199d1bc453449488d2868d99ab973c00900086c1a5ae65651f2e5b21f66e6ad52b50fd1dc9d83416ac5d18b7492a2d68a52611d445e7bea9ec0fdfa59180001d2954f2fb015fe0390d4a893ec6755861cee5a22f089b1157a00df110a873afee55e785e8d52982f117e106e30a30f36904188a4f11a7339290c8a48a56925e37352e54183ca5060164412b18da1a8913414216eaa298ab444aad5a658a8cab5b08d3ac59e4f29e9b4766958183cc12230a8bb25c 16 16 4
private def block9_44 := threePacket 6 ⟨9799,451,499,1073,2,11,12,12⟩ 0x2f81a430899824a4b398ae06afd24240280d954a6aed8ab598b48c448b8fe5d1a718b70d918c147990c8830f921a5381ac76725f41f83e15eb7c2bf112c23742f493048c17ab34e3dc2d5e87f1434ad536e6e040f0670da23967c6dfe4856bdd88c6306305e532dc0b77c7f2b291f179310c0f2af235eec240b0838e1282cc9999533a47b87caeab87df49715f0f67aee00bc0015ad3c07750d99bfabc68d00d0122924d33a8263c7c3be4931a3cc7a4690f21ec48ecd4bab14cd40042ebbfb114bb54cdabaf22c1e88ad5d65a19e2eca3bb55ea193911d64c269cb0329d6c08bf6789fbafea1652c99f348aa3c0000a95055219033054015ee47803b88a2980d5d9357a62e0290b5c9be36b48dcd71be24c69292615b51a6272a53b40e8f5510300682abae69bde25a45a6a082b07d0fa53999ef2928d2c428511e63e58229cc2b9ca3496d0695bc8e8d23aa915813f2d6a50249c925c2d562a52d2cd57711916511426a3834a6a753b0580c123747d0fb93bc33c630b0a414de860d21487d2952ce1a390801482d092ba364759b22189fc31c80b40a95a77dde1730340b5e65c0d1bd62228e6c8d518ed513638a3d340ea440004c088256a8d11cc 16 16 6
private def block9_45 := threePacket 6 ⟨9909,500,571,781,2,11,12,12⟩ 0x441492924c5623b4984d8011c272baccdba5d140202396bb440bddf9728f89fda4a038424d7207d4d79381ae23384e811a238a7b0880eb5c340520a2b5938e7094b28638b0b03b0c70697de78391ebad3d44bb5fe1208002e88cf7ada3c046090aafe25c41d5d4dff2eda3e84606ed5fc651cfa9e200001d65c53626facb0dd77693de47e91eb610950c156c19cf51ced100f7655ba27248aa5eab544f67c47f8c6ab6ecf3a495f448464eb7833fd388e75129d4b3e60641bd5de688cb131ca7b3b94de510dc3a5e26688a26ef79ce329d11640dd60920720bce8efe7755600070166ad3b3a69b8ce4f79e0b3189011252502f561a9c509190a56a99ef46b1c836832d75a7fdba71c5a2238d5be00a82fae1ed67b9a2261bf3e29c821f4635f91bb6da247816c1656c16d2e14ccb08485e58f4e59dead5cecb215389453912b511449ee5b55e839db6561b801d9fe41483abd1959a0d5b9dec2e7a00015037d5a7670d16d450480075b59e5f8cc5905ba8650e21262cbba8bfddcd56ad0ee35a7c08610be5b066dcfab9a018075602a1fdcac6f88530758ad0df016bae330ea663c83d059ad8275efcd6301702cabfb3214e16195658f5ab46cb1a5c 16 16 6
private def block9_46 := threePacket 6 ⟨10021,467,515,973,2,11,12,12⟩ 0x8280e6202b543c0706977dd8bb72f442a02295146dada320ba64c3250615620128d8bb728a5186d2da29490a516a505d58a88458890726d7621702fcb3f410ef96260588aa26328ed17d2c93cf34cb1eb8d7344ec86607c2a22dabb3586c0a8064982a47cac9ff5fedfdaa8ab903fd5206dbd6933b4096124b1cf49cc309891d2b50e41382b0a84364eda4ad89ad0fa6308ed1064114989828ef15420a5485ac36b457e8f325976786897e99f25b4885e3db1307ab78e93aa92e51922f09baa93d1895959d32ca9c01bc3f166e6ced9b1fb24d4bf54199c96c25ba91126d94c12512ca8c356ed66250000102d58e37b098295969789622454735a50540b229fad85b616217dec169c6aaa55b5c81c865dacff04991a5076c4d90bcb0a31744c3ce55ab4deb10b5992ed284436af6b66ede8ded4fa28257e6e4d596bc831c109629ac38659a606b73a0003806195083436993a9bd0ca061644bc002a40d67ad2657806c0caf138a58f56d54826bcbaae65bb50a0212432b6dc4852c926cd199f32183506016647a7e634c820bbed56f8600c32c6efd3d49589637430b253f46c864b40f81c2d18fb39526bb832c0495c15b1805aa1c8b6e47389132d0 16 16 6
private def block9_47 := threePacket 6 ⟨10137,519,613,901,2,11,12,12⟩ 0x390444878c52a1dc525d103c8a72e30d5bb1d06013321aa8120fbce987dc6f1a320c336319575690d68bee0e91785b19dfb442ed706928d703806bf0b871ddbaf55ed9c365352c1b42d96106d4e251aea263d44c7871c30ab08ce1af6736814bec9c4221c9c4dc912246a7ba2a03dd6e87bcdbaa869d61f759c90de292cced83281362468952b7880a05c5b35e1b6b24143c634167576dd58a21a6c49f49f0e6dbecce6f1bc796e40e21f49aea26ca09c15f96f9275e25455156767ad8125c2063c55278b798f2d68f87be2673770e708060891505b2df7af8494e98b2597721e0278b4bbac701a6493c9fc2b54a88e5165a6d6b7935f3df7054f605808227629893ad5b06549349a5a1247c5a59464f9aaf8ceda7d7b2300580a3b1ce36764e9a45622e4f01b7b1915009000b563dff2269b05002e2f490f514974e864930b82a16c3e4000448a82ac4cf3b1e6a5731e6ca9825cc974e550a6144ae6cb9ad97244b63e2984a1042c9b25f4729257c0ba11d5c1667cb31849de4136549edca3b058f3905d37a4473e0ab73346a7484801c02a8ae9e548e6c6766e42cb900005055a9a2343c67c87f265392435824b41bcff1e4b983606baaa6cddad0 16 16 6
private def block9_48 := threePacket 6 ⟨10249,517,614,997,2,11,12,12⟩ 0x7156fbdacb813dbcba580143e35a3b82b66d96867a5f0117922aca35bfa10e5cad40faf969a0e139200b83b596ea43a094d0b23dc664e3a5c544a8bcb3400f87954e5a277024ea742f056d884dc20a412c8b7c4c051aa3b2a403fa4d955f679d8ca449daa055b11c8f51d2669533d52f20ff208b3f3d6f4f8be11324b2dacff52d535244b8eec87bc2a045941cef9620001c23016d7837c5abfaa9fd605b42117062698572631542680da1216aa45184e61035f72ce4fbdca16961df3f8aa4b3f6c756604d46f2db906f82a2f445c90ab990cd96e5afdf1b574e7cfc733999f4508b49b6a404d66af0d2d842a5ecffb618800130bc962a16c7e9258f39ff287a7ba805523685db517c22a4a8548913912adbf03b81a60d78bdd8b5006886259e9faf78ad64fc12b95845138b4b9516a80059bdc6b76cd5b05381147256695ab11373de5956d9cb54a48051697932748d97333dbf4f0d67e91c52465868230c96e62f168495e218471997deff9e33288e24695e359ba69365c1ee0061a0000152c78ef7cdd227354630b6e3f8e2454a132254a6da911349abb201354b1b3c9ed661507b5142be4e0f8ce6697ddd429761d8890593deff7cc7a88df228 16 16 6
private def block9_49 := threePacket 6 ⟨10364,523,609,933,2,11,12,12⟩ 0x6f9758e553533b17265f4a22264ee4eea3cd11ec0fe228d27a15c4492396daee285c7f5079703768f0d21f25c4bc5e7a33a63ad02e738a25916cfdaac192b88e15719c12e1c90cb296d56e60e012cb843b77749be9fe37a28fcb31315830692c1531839776e699988905aadebd58d174687c9889cca4fcb29addfafe34f1ce55b353a0496934999234c97965dabf6fa0902ac5992913ba7b934339b6364908dfc6faaeed6dbd2706814dca9f32524025cf9fd2f14daafd5dd159417e06cb99c3761c9e6a21a98283e0000015866abdd11c02114205b71f1a5faadeb41249a96178354b3ebbf78c4000508aa299ab3766638a3d87e8b4ea9e20755ddabb764f1aa955119055329b0b5b3c6f785ba8778362e24f1dc55a0904a05897c20ec5f8d9922a60a2e4550a215816bfde534bbbb763543964e5dac2ecbd81271b7b7dd8de308c90860d9a1a7345da81f0e97f80ce2119a7246bd5551123a47280c8c8fd26fb7bbe48ad6a060db5b11a62fd4c6aebbd5d069044007b62bf5f5951a922e5bacca8cb2c66c8805e4c81f0b318c5c7e1730bcdfaf6db112900360a8ac2b4a6d85f81d490129548a516524928937cbf6c2bc4c9a09ed78aaf34140020 16 16 6
private def block9_50 := threePacket 6 ⟨10492,635,769,976,2,11,12,12⟩ 0x7626e1d3b31f35972564541984e691aa1554932d3d28909a01f9c389b55dc755af1e16203961851f98f372bb05595f645d0d02c6adabc923424008bca94af8c6b5cfdfdae62e2e4724c569470ee12b768490186009cbe08472682305d5710761f0aba3196a09cd1e1f232a448591a53a443b8e1338b75700595d1f4d3a7207df1aa72d774c54b8e861102599dbdb8446767cf1817177ba8cea58abd507968d86b3eaeaa0e43d93343dd8893a73c95c64504728882d5eed7cf2724715d50a529efc005b95cfa3f4dd2d81c955d51f932ab5e3a47288d2d00a252e060d81c16dd780dbca65aaadc35dd99e31aaedaf1918d3a546488336ab9a67846dc9089326547ad0de3153c885acd7a121a3a5c0460b7271487f1d162542682cb913e7dc06d08d80df2d56ed3cc974104a000a6e28b5948db4f5e24b0761282d176c633d413acb5865f5eb60fe2fad88f07bb90000ca10ab563b072c4fdcd44d0af3ecdb2aa3a34598ce9640cb8b0805c2a87b294c97549d4632ec6e09a91e7c269bb1c9b782fea0000c17517e0ad73933f15ba5c241d8792c9ac67a3632f3ee8c2a8229b45b5a29a4373cad6c459f52312d81c8b94be5db89df193ae3ac264ac458 16 16 6
private def block9_51 := threePacket 6 ⟨10616,653,863,879,2,11,11,12⟩ 0x3680102d17f2c53ab273ce91d7968f8751c541e75b1d2796cc1bf598a0d03f172ae65d16629b399851182246a96d7db1d5252c9975c943a6ccf0976cec5b2a734db3b49a58284679557a3f1c63b976718513813c201740e97c928879f147184092f1b5730d61d22743e53d5d0c81605516b2ce1cd240378d2390000002c16fbcc7caf3f6670ff97eacbb8ee5e7be5aa94f843c6b13b974114a6e68bd2d903b0942c9723e21c227b0d3fb5186c7591a597f72d18e69dd1bb0962f0ac3d9799f2b872756e21b5dbd805c3c1732e63ce27d5f895898b7df119d3bf729186763df5bad9a12062d34e58bf2e93fe1ac6697d5c83aba713cb594d5449851953d275d0152183c89d16b6d6dc9515c2406518779172be4847cf1c139c72d03576cdadbee6f9de1c5930a4e896163ec95b06729d51b019e80c439142886f2565288f94d1aca1d8489719dabc3a570aa38499aca1f18574bea7b7e5e4bcba4937864e66d737e81c3a4cd8eb3897ca0841db727dbdc4d49071b13da038631aa6acc51bbd6f43880013d66f30d673be6dbe16c526c5a9770c9dbd6787f138297a6f2917572ddbdd115861b03f97d4ca7a7955f1643f8 16 16 6
private def block9_52 := threePacket 6 ⟨10745,727,759,785,2,11,12,12⟩ 0x9020b4170c003ccef195fd49e93287c86d09366d684cfcd8e17b9b75eadeafacd0bd02d69913a142284b60341e9797dd632162d649370ed7e876fe4738737467145284f8872f3edebb4e7f17cac9890a0ec15e5f35f83765186a57381570587873bfebc3ec35be80a80030d2d2ba427de788d5096616dab85c71cbb624ec6de5ae95e349086ec3cb656a59d81cf77434204783e947541886535fb0460f45d8558ae2fc6e9fbda84082db3cc5eae74c65dcd872d64cbece99f187126f344c64363dd79dc93c23c25283442117b67c0e0b3752bbcd760c9f2219a8f28c917267a659ce89ec03f0405f05f0f54d0010296690da09c079ae72cb58e5149199eb2cc6c936ba7be78acc492f0b10b85f55fab42cac8a7d4e1000000000be1bce6879f39c476c2ea0da545d8c35d6b194053aa6856c9846860283a82909e5de5ea9569a797815f5e5dc53934f08f1378d49f4b685ac0b35c6b19f39e5b5ea3682983895824dd955417368eba4f683383d3114cd9a027e276adaeb0aa9f42b506d0420c28b82c65657bb7c1db8ba1a2c15d6125db2b8cb8c7eb0411761860c1a0fa19c3054a905a0e2c569692be71b70adf2c8704d0aa5de5c8787cff4d29ac4 16 16 6
private def block9_53 := threePacket 6 ⟨10877,817,843,943,2,11,12,12⟩ 0x6b76cfb12b6eaa89745cc5e43714d9ac5b399406454710bfcb9b5f0d8e83886f2f36f675a677178fd4c8000270485aa1c076ace30e238898847cf7f2b03b2ee049d35d1b8229d2530a31776770d4d3713905c243a8498892e38e4db267897b1c50c113bfbf75ee9feea0e36c2084416a164cb9d3d5b7062d5bc8110222e2cdcbab3529549a28b8d3b16ce9d4dea35aa3f82bc43b7f3841964ba302002e5d75e7754511eabf3dd8a878f7e6b35a804c99bd9d5357a5c026c18d42b3f27e928f26246e43b05289f2f36dd3ade781772c70c443e63f1daedbc328aa982b84917895009fdbf40a30f6dd71ee32aa9a47acfb978a729d4b3a93a8ec166ad9788aee7cf1faf90580b2158b9fb45e729ccdc173baf96f1cfb769d635c8aa5d000000691d075e84df8de9a6d216114210bbaba9e939d41ddf5ab500872e0f73d79ad5c89f05802a5dddf22f4ce88eafb9108a03407cb7238767f9d51e8324a7f07e0fd177a70ecc3397bb96b25f002ec36a8ee850fd74de539a0cbba36aec2a019d3dfeae40ed8f9d744758d4735c38069771c0538af67ee8a9036732724d2b356370e7d51e1305f2a94ea012d27886fbd28d0615729a600df2e5a4e66e91b08 16 16 6
private def block9_54 := threePacket 6 ⟨11023,821,909,1113,3,11,11,12⟩ 0x616d9bbd9ae15e5c6c5d6b32632606835c91b65bdcb9e899f208130d9578c721294aeda0396afe97bb1377788cee4000650542c91bcb8526e8f19a3080f8bb2191e63e5c052dcdbb34da6ecdedc40b210080645bab9bec248db46a9f91022302c0b6570ed2ecf09da3fa2d4138684b6f6000000b3166cd749b6bb86a722787b89635738b7258a5cd068025b1fc5eb14cb9c5b89111011c169b83788aa04d58880fe6dbbdef1314749aeffcb486e0dcc98e37bebe32435088e975cfd72b9371fa3c6a9abfaf6f84c99ab36226e8db3bf1353712cfc48c85f0dc2d11c9364a6d1e83b248f81161f05c934beb7461cebe019530788f68b826adca0c0982a0982d3bc4b9026a2ebbc08dc31c43605b3fc8e634d41c52e9175dffcfe4b8b7ba9b6c980e50a829093e6350 16 16 4
private def block9_55 := threePacket 6 ⟨11128,679,967,1131,3,11,11,12⟩ 0x6f7edfcc8a925af966db3fa3f9d2ab0358f33754d93d64a6f214300d9cf3ef53266cefa58c08a068001a67d20bd24be87819e6d89c23b21773edd2bcacadf7d889b23b4fb72bc41909f165fc3fadd35df58f9c657b0c1bf8f43f82569693c79b85352e97f0640e85116c2cdd91b8d33041b4690b6d73ce88d63e344ab2d73d37f132445b4759bc071ec806a8c1d10e2c69adbd4330b7492a4b83780c8cce30f22246e01c6bba91d60783e0b276b1f2ae15b0fca72d07a63a8a5dfc65c84b3e1fa2485bbf55f9b78a0270dd16dfe87df536b708f765d4bc24a56ccf9efb9105c11c468b70ee6d8e9e7b39ebe384c520b744c0a1728db1a6c7e9840000011a2ecfa4f35a6a8d75d088440d82451441dbca12de3b7ba726accb9da8ac55cac2a5b4756f974aaf3328b15bb1386d8b8b6bceeed5eafbece262ce3e55a642dbde24a2795a3405acba5f9b4dc1d07a39322710948b55ee1f1c99966d5f327651424eb5d8c99c9ca771b43a059a782f584ccfc17e0124e0be54cb68f3ae9a9c83906c330afa9a4d9628c8384d35dec1e325fc85f1506dedad7b2152ca0e6cdb5e756e5e4c31bc4726cf38db9d1ade1403c4a84579954991f34e3826e0070810 16 16 6
private def block9_56 := threePacket 6 ⟨11296,872,925,976,3,11,12,12⟩ 0x7bc7cfdc258d4f9203b74476beb443cc4484cb7a27a9d6843843a87fb62b5b299e69cd1f20a1745729e0a9e01b277b92c72a427723e4b1d75c3d33a879a5bf19370ab67710c13ede31e3fa995b94ba9aed65d632c098377b58145ce1dab963bbf0800bedeadf2f6411c10820be5e05e3378a79079ad5450e5029e897bc7b0d74d16cf31ed951f532a029e2dcef6c13253526c25d0dd6bafa77f789e9e9d11cf38fb3970ea223068438835c65063aca25fa605af0a7b4741d7052290d97a3825753c6c56344f0abb7aa793dbe4fe507a0498358439fec9246d05597bd7dea789a05702e4925b1922d65e5dda764b5944228005b4dbc367278979ce185e607e0e9978d792d8ec64447874976575cdfe9df5c8ae918558577fc60a1c2e5534cb37c7165f71bbb68a774731e2e6e944503796ff730e1ee2c6145fe17e97a7c609e91cf369910912c1f6de3daf35012d50d60cade19df37f183e82a7f4dd7dd23a41000000000dd35ac36192f11621eade85d932293b93dc7be5fee002ceb6f32d23ba5b81b1b43ba574172085f69b3b6bb65960cc7c600606ab7a6ec6d6e0657ec4607dc1790cc186ddb5d238814544687e85c85b6364a74e751e0a54e14de73977e71ace2c61c6d8828 16 16 6
private def block9_57 := threePacket 6 ⟨11476,1039,1145,1227,3,11,12,12⟩ 0x695684c5ac8e03f05d354e4589225f55ed9c5967e68cd2c99b99d34c905a092080dd35b96e226e872bcecdf7a075c496065549d4ddf9bfe86c0ea12e001da11a132391b01ac0b85b4dbdf41310609e0845b25c3b5c356e59e70b016824050400001a06c5b11b9b54b5ae5aeb325971a7b69266e67ad4e48b09a8593739657ce062d97f19447be7ef703db858cb1f99740140f058919a33cb7a97d06fed9699d35c97740160e459918e32db1340110e72269825beb694686c5d42903000516c76b4cb69aa1b533c972c77d6f65a89b8731b0fe01c0d90590090363711747ac05f99dd9bc959a59dad91ab9b5f42266465fb8243003b081479f7d26ee5a4594f2db15e1192785aedaab22309c00406858899534236a75486ea5ad9adb5d3a3a48b3ced9a18d6e511401521645b7596efe26ea72eb9658718ba3596b9705cac9ae1aeb5812080520a4da15ac74690400120c5156965ede164f638b3ad1ac2181d16d05dcc4499d18f30815940060dc594989343b62a5ac99e55d15d695b01a00c0c0dbd5b0b0b12bc2a8462d99dab33495485436dadb7d95b0e91741281885b8d8d32126bf5c6b7a42900000347be7d36d65a398db19a67c685c364ab89e0d436d9720b8442380982a0 16 16 6
private def block9_58 := threePacket 6 ⟨11684,979,1077,1217,4,11,12,12⟩ 0x5390dc1586e56eb7c0c58145b05e416f03b0d61748743e5e66286dcd28dbe9c27970b1d25ebf13720775e7826906c4ed11bd94210b1b893c16fe55dc14c178ee18f21cd4573d82b2f228828bc024c700761a48c50cb96ad5cc5c7f43433a361eca39bc0aa1946e60f13b904200128420b7e3a371a26b0694c7c2db6b456890fa02905c1ba2b60f1813e435660c8ea0de2f950bacd09ad205408f10e36cf6ebe3e2f62f10f8c57098532f1bb32db17843483a64388fd8f2740128681e865210912205e36fe75bd8630ceea0f7cdc49e4f6e08be06c0c4368e6fadb621d42b44710fd9161fd0b2b3586a534d000009c2d72e73bacc9f0be19424034363db1724773d5e62802886351a510008c1b9034069f17ca4fd7b22ddaee7c64d300d618a0b82b91e8a33a8074180ae98d85c1cc000228530b453556d83a0d03e0da6dc8b557d85971b1a5aa048027076419605e09c2df2e59bf09ce9c036e0babad04d840600dc1102dfeea3aa1d8e12dde8a21f9592b91705787d4e62c4270498dbb5d73858b9334540f169d726dfa4d8ce2dbcc54d0aa926209405c0a446e85baa9c2e10e6bae0c0902500020e38a092c163a6aedd46bd4cab5c0dc8dba77908080440ac421e22a5046e32f219285e91d49e4a0810620e60 16 16 6
private def block9_59 := threePacket 6 ⟨11952,1067,1201,1207,4,11,12,12⟩ 0x1161161c987a84f47890c307187923ee3de4fc483e2c758285cc534c4a0f08ec9f943f9ad950881120781a9033c2f44ca1af991acca1ec05d11640740361548f0ce178ad35383b0ae631781c0b088d27e17b68698684d9919ec3184960ae05d092c52e2b85628c32c099410d18b70f4235da73a8ec3f424c3148ff8fa8f460eb0d09cd238eac05b888541e012c8c86c357c11b08e6954a5de1330d2463c5d9c609274b2ca990aa4a697f22f7af965c41801542c885e44b8a96157135d37443ac123c54b740a81d493262346091d59a621ba09b08c11c43573347188cecb8d78521880b84944fda5641043d82d067c85d03606f118a97170f2459266550404c01c1188bbcbb992d05c80e84b210686311545e55e8c6102340900022c306884b229c22431047d94cea8c9098efd1e924682705840d80da0b4432601610c8f44e9552107781d8760bae3ac6b634c43165448cc0b896c52048eb908200000002447c66068038c30b438310c40c11b1209809418746465f8afe86a062cd805c95bb79199ad8aa15836f6676d222e34cf108d0b28a08b4438134d3a54b4c01c0f02e34e39bf8c2700d04d24133f2ba341c015c1cd1011014e8503402807f21038e81f4371d666d58a6f4624dc934304e06b22f2ad26040 16 16 6
private def block9_60 := threePacket 6 ⟨12436,1213,1319,1345,7,11,12,12⟩ 0x88685bc060221a16f018088685bc060221a16f01e03983a274d02539fd6f1b03a238c7a161b019d75b186c0676d4a41248df9e60868d674d9420f20ef1f410755630c6c20e40e11d4185a9549b20c1328f6922182f02f266c221ca0ead19034c32669c61d594eacd883f03d47b881a9d993181867e635cf04146948694103423225cc20c00b6575102ac29456c204a04d07f1c5c64c851c123f9cdebd8438039079410c503c895084d422e12c2199183b34885624fe8c060ca0b6143184a42ac5cc41a797671a0835e3527082062042090088466e8a8021cd0dc99d0820a2024b860c80c4917104b837a764615b53a54f087ac1c44542194d7a310102ea25e24c60a70a2135a0af138b7a410d2ca085c0864e5fcbb2108e0270541023822242c22400830f51c51910c0b020d8071072086dc56db54108e8949390873d594a342192091153106ba69e90620eb8e69a9046fe53bb34111e8cc1c2043062f247c1193d81abb045463003f010d30a99530c91324449e111d9131f2087466661f820e384e81e086dd67a8a820000000210859a010078217b56d2fd045a93c448e103802f050083de3b47b0603a01b023086355e4ac4105582a883044c831236c20958760f3040810941aa302500c841084163d47f41156003000045224c693810210258050c5261de434306482e846041380e413430c10be15400 16 16 6
private def folios9_0 : Packet 9 := book [block9_0,block9_1,block9_2,block9_3,block9_4,block9_5,block9_6,block9_7,block9_8,block9_9,block9_10,block9_11,block9_12,block9_13,block9_14,block9_15,block9_16,block9_17,block9_18,block9_19,block9_20,block9_21,block9_22,block9_23]
private def folios9_1 : Packet 9 := book [block9_24,block9_25,block9_26,block9_27,block9_28,block9_29,block9_30,block9_31,block9_32,block9_33,block9_34,block9_35,block9_36,block9_37,block9_38,block9_39,block9_40,block9_41,block9_42,block9_43,block9_44,block9_45,block9_46,block9_47]
private def folios9_2 : Packet 9 := book [block9_48,block9_49,block9_50,block9_51,block9_52,block9_53,block9_54,block9_55,block9_56,block9_57,block9_58,block9_59,block9_60]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem actual9 : Covers 9 m9 := trim (book [folios9_0,folios9_1,folios9_2]).correct (by decide +kernel)
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open PouringTails.Packed PouringTails.Words PouringTails.Three
private def block8_0 := threePacket 5 ⟨1749,1,43,351,6,7,10,9⟩ 0xb903e3c2c22c82c4b80b27c20022a8c277b30002b71f23c1bd8001c1ac1327c2b903e3c2ba2a60c2eb0c27c2b007e3c2b116e1c2ba0e27c2d0280ac2b40b27c26f0d27c4b31027c2ac04e5c672278004b116e1c2622295c2b32023c2b00f27c27b0d27c2b23183c2af1027c2b40b27c49e1327c2b30c27c4b1b160026f102444ac0b27c2b10e27c26d26c002ab0c27c2a5490942c30f61c4e90d27c80d0c27c2a80f27c6b71027c2a41561c2a903e3c49c2d8ac89f04e3c2a41327c8680f27c4922d8ac2a6bfe00265afa002a30463c49d0563c29c0563c2231b0002a20c61c4ac0b61c8a80363c69f04e3c4911b23c2761061c2a01bc002800c27c4071ba7c69b0363c2920463c29b04e3c49d4389455ba420018ac0c84c8a0463c69513e1c45b0ee1c2880463c6990463c6920463c8920463da9704e3c2801127c88c1663c68b280ac4a50ce1ca8c03e3c28712e1c2840363c49b280ac68d03e3c288aae00e7d03e3c6840363c6810363f47503e3dc6b02e3cc6502e3c47302e3c2700363c0 14 16 6
private def block8_1 := threePacket 5 ⟨2196,1,74,533,3,7,10,9⟩ 0x7a1bf5d1dccd8eaa0610f4221c8fa2cafacd0e93a1e9f0711f50228d524925c6136e2d7e93e6fc74ff58d5a7a1d43d69ceb4a9c8080f512188fa12174ad3c8423e97c0a274fa279993127600bcccc249f00c2b49f6955a791f43d3b0523ea44d2ab4904c87a4b2280d4e05abea14211f4895f59aab0e4bd3c150069ec610f4cc1e8fa34a36dd3b0dc069dc392f4ec5201a7244a315c05a3ea04211f4e00e8fa5d07a5d431a55694830a45181697a2a32201231221e88c391f4804487a7d1d43d000ba3e9f4211f4d8168fa372c6ad37123269ac0a0f4bc5311a6d2343d270540e978080f4e434822691d43d4805a5e9b4a2034c358d5aab0a47d2d0da1ea1c451f54c128fa790403d341440681681c74441a03a551a43d3005a5e856b1ab892188fa660203d218523e97d14a54ca3687a620203d338ec00990710f4a2188fa1831ead12d89029002d1f47b3c51a6a0003e2903a3e97c000f2c633c10 14 16 6
private def block8_2 := threePacket 5 ⟨2389,1,63,389,2,9,10,10⟩ 0xa0c551d3f832389b860f4940e5a0d232dcc1fce0b1622a0c3247f278428b65d4982c45625e6d9520b42b02c6287e7752033c74b7a3097c5343f44c3697e690d513c4b23a1fa043247f1eabc08577000092d822c579b6344470a04e87e748ef0ccb9a1c4798e89c493b0a00ba6c14b534ce32618a121143f37852a8e5099a15add3280253246c6314ab3982720650fce2a123f8cb7307f364a283e434a7134db2723f4f23880cb60a683e6a92f0fcf1a845782a2543f29c0f89e568dd2bc7a10a1f9a69003f3605a8fe678650fcb225a1f4004883cb5caa90e4e96025cd53602b9801f45f2fc12886600450fcef09a5f4084903cb603e87d5a9002bacf28a0f4b056000b784a8be11cf80fcca2d4139d61945f246d10ce6686d0fad18d0015382343f1b6470ee3c0750fad39f4005a24647f338a10ae5d87d0fc9945cb798b4b0571aeb007e678ad1fcb6086158154c1712781e97e652a40ac0e0be514f04b056a744a8be774a213cc70aa1f98d4a47f324b180c 14 16 6
private def block8_3 := threePacket 5 ⟨2561,1,53,335,2,9,10,10⟩ 0x30cf0fb618ee4762866010b54a60ae8c0f743b15b5a0651241084c58db0092b0472fd171546c62da40029802b87e48ce01ea199c20662c7fa0ec50e7829718aa3652632c8756836000cd42998d3591e0032aabc6793e6543ea88829458a12b55b0f97a0c61b85448c3e2905d590e912b123840650e7ae2f2407a8e60d0905a2efbac065b425cdec48a5001870d31fb12238024da38097444774651104f0fa242962b63c62010cf45a0d27444c1c30e9000166a5e0672904f8fd87a460030f17867aab31501424cb87d8642404af650ae057460000c08698fd589dc0022619e1f60a6900c902c4661331180030650227a042d84f2d0a4b064713615cec19c3797da0e8b420a893e8290d0fcdc32c8784e23c3f2446a8e678e9b1fd022ac279f224c870d07f9ce8592a33ad41000c4b3638dace467001231a4c0b051180a5940b070c15290211687f0fb658000750035d971f8e489e290a315d1d16e2f8002fc3f4dae307d5957700295950b19ad17c5d2f6f00cc 14 16 6
private def block8_4 := threePacket 5 ⟨2691,1,33,391,3,10,10,10⟩ 0x6bcb5320c2ead0144cc758d42352040f1640a51d4c28e101049739c9a28fac02b92b1635bcc30ab81445f6b1c82b5a102396f2881ecaf4d30384af5856a21c118141980a91c8c305e0044f3370ef3118000395a2454e0c1e0c8184755b0e52ea35c1213a0a6270c20138186166216b315b560816917719896a6306e6556a887251a6e0017b58e1ecb18d60004496887f31e0100c141cfe2221c686a1060502c122e52ea37992cc60dcc215395e9fa6406731ba342397dc190c0be40a814423614a62ba1e45d1860b30bcc30a60144933d472422b4cd72a0ce51e8b766004e613440c93118000398f0f22e8c044602c545678602ff04c0617fd170fcade730324603e1114001c62f96318c0cc8907387e5f50640c3033b458a8dcac0ed074328ea9302cc674efa6e1f97c5a90d0ac0841a05526800027849318211d6d350a14fe8025d63ac5f4d0a409617f1e6028be6b98485e10f047291bf82b97dc90054a7eda1586020f00c2879e43815e1a0000cce518be4dc7d8162ee61c39a84c962c51f47b87e4d271816321b0c358 14 16 6
private def block8_5 := threePacket 5 ⟨2802,1,33,411,2,9,10,10⟩ 0x6adb11030b4897761c4952096091a1d480402c21aad07f6288480c894e0f3985c140cac8ac10764f43420a2c5330174cca13a862d31b452168d4a52aa16d0f9492ba8f9ea885f715418932b64d59e51e2ba80429246530681eab6d24199181407b121c4e490e87b0cc7cdf28973d546e30f5e00c6225ceb2bea7409d5decf4b2530e87255c6ccf6cbe0f01d882668db0d968015085e270b0e9611d1fcdd5f334908275b7b1672c28d2071ab0bf2da58428765c06020cde60c0268d9b4082af2b0675d3394388f2bb3f584d61052ad1aebf60f0000ea5a6725d64cdd0e29a142755d33886ec307dadd8a80a0d300bdc8757942c34a22df9f984a36062c7bad8c57863066c11471ed849cb042e0278914531a448a98bc341980fd003299465f97f8519f2f56854d651d2152f2ae46755e6d420bfe52289000e30fab04bbdc86227958cae630dd679771fb074440044f67b6691eea05988c8c41ac75f07452845c7ebc20c8314114383aae41c00496398d8bd8a3078 14 16 6
private def block8_6 := threePacket 5 ⟨2903,1,33,337,1,10,10,10⟩ 0xa21160ab0be3a93e6d31837a0cc6b0f7f1d22f2941a23ae840701cd28899cf9c12e4aad6b20d55983688edf66f9dd7d8ec2fa573a2f1e5314c08bdca91f157a380cb0f94051edb23827964e63bbae912072d3b18a26c43f810be1283519d8da19b472e6c26ca33834970518ffc38790ab311062fdc076410cff33aa9001182526699468eb63382fb3c701bd480701ea893cee96bb3f010b94e0219c19cc3bb2f232776eb408289a0e9b81af8ee34a591cc745f31b0239046999f9612649af33248060172800bfa8aa49170e610a97479266b33ec1cb532e2af8e06a1bb315ba5657e390dea9063927bc08c0ae912eeaff341f83c9f4b0a191508307e4c38ee46764c01ed00a3a4f311e40aa590ee46de02c858964a090b2f999212e1d32e7e506d830a291811b97c3c11eaf1c8426ec1280acf9082ff3b9200ab4b1363fe9e37410c929a23b2606307ec12809a7061a84ae50518ff701c430317af031e728e012976eb3a3a6c0001e7a3e83b68006c16b64890d4 14 16 6
private def block8_7 := threePacket 5 ⟨2999,17,43,337,1,10,10,10⟩ 0x205503773955ab150e20806bf2d6a25ad56f14353a467e4a836c16bef67371aa05804a8c468c74966d0f0cc29da1d709ac16a6d3e4ead5e7003280e9618fac5aa47e52b5c6cec53c00ca5524cad9a0400ba48b008ae604803ead44d109b610c48acad2325eb03c85cbf0e01314393335aa3cbd2a6a800012978e7bbf9a5801af3718c6c6626f0449e5083491310b05657ba0e76a43f000b2558ca55c5d203f311bc605502188cc233b3bdbb8d818b04a0066d4e4b8c49a6751af9b53a06a693acf2d4b7e808986ecb7d5aa2e26320a167e6491e817976ec3c3a622204aad2248ceb234882af745c9d2b86903f5131a8563632802bb8661a5ad90425a001fc6c6013c848952e638f6dcee02e9c21c8ce152d406b856d51bb58d82831cbf8b5e5ebe886b82b19cd7edcc0ee623aacf4de760149baffbe1341e50bebb23a6f69a34068a45081076787c132953b0ebc3439078a529695f4894715a9b467244fc5b82a95ce5bafaf0dc05b6114046e411e817c02699cc 14 16 6
private def block8_8 := threePacket 5 ⟨3095,31,55,409,1,10,10,10⟩ 0x644db25aae537345e694010c5a992071e99834b59320c5e7ea380cb795c5671ddc6086b8a5e875d81a880ae4b5a6d67586312503c2f66aa000009c50cb8745dda5d6c327ca467e53000c011f42b755b747af1a487a6560e83688e729c907d0c1823c3a2f0e2d0e83f90e701938eb8c0f2fb18463eed1b809d08ebba73886618a79c22d25818ace89dd203679da4c01a423bcf6da27f84e99ad52114c1594caf81c8756743888ad010531b8210e2fa7a47cb04f27e05099b17345c243f13a9c5173e48c3947ed9e789f90d11a082dcc4a3b47813006ae5674a9330ee182293568dedc33880d129815f6397846a9ed1737e026f806bd07b20d1c16032b0247d295bc1f870a4d41d15729f6302473b0f1e913ac2280087a1175a0c0eb3b3b8c8e4a4481baa72c4a15207823b449ec7e5b258884a6d3f4ef0c90035a5b20c7a556358e4c10a11cb2b056092b3551274be39860878b327d93d1e0e6f1cf0ce4401d87cadf5f3ed790d42b29c2007a5cc310149fb1a392 14 16 6
private def block8_9 := threePacket 5 ⟨3191,37,137,419,1,10,10,10⟩ 0x234c606ec053367400230ecc0f79bad2f9b47fb5a91271e8413090b7556d0b5e4cc38e42afef06302f4ecca86ea19218b612aadcdf35c5000048a2e5ea19886737f25f3a8d76b436868c78e5c55718de0d2edc0b344b241864a60a3a257b59d3124ab4ef16729f87ed226723f2159a2422995a8063c0e870bc12eccd0a8d4132f7a9a6e5d26f8eab06ca1adae4bc2e30f3ab196424f828cbb5c21b6319460eb1cc33261c61804a8f1fd371515f6cae5c9ed56584c888918cfb75340c008a5dad6da58c6a02eb3706cc5778be242db96e5a70826016980a4b4f5b55247a8597e6f5b235922c1f56b519c82a082b3c653044600800cd72429b678a129b109907b51a5c07c9a4d43b79287c12334b28ede5268016ba2d81f929cf019a7a334f3cbb28448cb6521adadcbf472f798084dbb6f422914ccbdb29579303073f0dfe342c0e6c1a5f9ed36cb111ab8b2cf3c7c0e469bccc1b497b8893932e9b066dee3982aa34fb4af62d5507a421a48357829078cc6be162 14 16 6
private def block8_10 := threePacket 5 ⟨3287,86,169,343,1,10,10,10⟩ 0xc4a6363b51b679cd7564d1cee6b1c9709e0266c9be91f4ec1907de36c9b1b94ae475e712708d5d2810519c8c2b916b87403ea7b089ce001c835aaefc48b8786d002e84971edb731817d7a691e54199a3de1f1b66c6100886b9d8cb381b58dc1cebdbe521cd45c0bf92e8e9aba3e8210719c7cefc2d28c8b9facfb9b371806768331ec3e1c2f029c9b2fc83398732ae70af8e0e441b0b99aeb2b67bca5a3d6da445395540003b8004a1a762587746bc3d90bef20a0719dcc836565d110a681afee3e22b308b9a6be361298801f6bc306e4f0620448a78dd397a2d0018766950786480c81bb850a4cd9b0a0266a5bc0e0de8180a39beaaa9a 14 16 4
private def block8_11 := threePacket 5 ⟨3351,89,139,362,1,10,10,10⟩ 0x6c660eb1b57f2c4d44e8f2be6a72518e4a834adf4c5446c711c3e9dadebc534d113be6e360ead490b844b972f4f7681620bf3dd30e5cbf1f0a69c8dd36b725b43faf056706cfb6e1da9c6d6b133a5b06c2d9cff2a50a0283bb69454bd4245810b6cb4cc5ef7544c4800669dd49c1909ed9ce73961b250a3c457f4a53c1ae6a22da728ecbd2d8bcb5339cf17d1173f276384edddf04040990cd36d38da92b7145c12ccff0ac4d924a2285c11243dfa53365a6451505c9b8d9bb98f0dc0b63f17a7264b390c2bb959d69a8c7025aefcaf2963500030998d539363a297730c5e32d6631005a9b6d93a7a448e0d35d434f75e324046beb2d3d15b5503aa82b7aeee69b60509c2d8367325986e2611c47fe750703cbdd60d89aef642632d1927c59f6a5d99ae859eb5b2373e2e15031acd9280bcc50f9b11aaa25762a042d0863927848b2d31d119bc6825a2e95e686e3030329c8db30383de0002d7ca7375c139044ae70cc8d3151130f53d12c363b350b0c2d3b3c0 14 16 6
private def block8_12 := threePacket 5 ⟨3447,131,163,437,2,10,10,10⟩ 0x67a407317fe82909690901a98a215889873061e9b95b56695d8d437d281a469d77c9728180a807659400c00188e2290288b2e6d5749000e163e8c8f199a1237996954545711443fd6e24f735cd431111756cd9f9a606c1c5229895fd43e0e72183eb55d16a0c02595d2709ad4395a0d99c91236d7c25828973aca8f1621fe1e178e94751b289214199cdc37e28d4a3897c0540a95aa6e9bd660a00d9556668e9150cc2495fe676c63e9b96c1000d81f159e4e88a8be5c6157988226174eca91d0e06c1b92ada66d5698942b94359b6d90b93036927da06d11c0340212fda76a9505a24254120e86d8903c0c9676ac7b9168e81b1ae1c06ed459ca4e992efb5b94a8000696caa7ab9a0832069802bc8d17f9a03619673a451a5816029562659c960a2c361455465959499f38915d2a4ad1d87f17571ea6909cd89a261a411442d57a5a6f9319a56691d1320a97de5277932092265c8d5e39d489020614f21a8c15b9d906959a57999768d20212b9a96d5359bc6f1a45b46dd9d83a111315a56c8 14 16 6
private def block8_13 := threePacket 5 ⟨3547,181,257,499,2,10,10,10⟩ 0x8ba816b584acc6a94acec479a00aa02974a579716d09f2c581e114f14099d6a550a2d8896cc321e54f22b9995a03c0c9a9d8a67d8467f6a11c554611a80b601155e438bd5ad2e139536318819f86e2711dd586493cd312617467b9111a86e2092416f68992e2e6991ad4a631be0561c16be7b9618182418521d655a98d3221e12055e62d8d5d14a950a319293b8661b12898a6a94119469178680871d50501c16f29899528c0a0d11cd5a6551092c1d940090365906671314f618981750741a180a348697d2ce6891c1383a1c247c19960e2781e60586539500e42b12255e5cd1f0401c955e318612ec461c16d90b55521c401c51e94f6416dccc2c54c6209613c1942811894f6112444809971a72859000c521d63df48897602c19190d174d9761e98556b65a4791982e1619dd7d6b5bc83210d69e88851478361f18fa7b52178d890a15ae048b9af8780019ec863355615d671215205513d502125629f486d7b0001215f94c60d7602c1912495b5796e9702b96f21597d53824009305642e4 14 16 6
private def block8_14 := threePacket 5 ⟨3644,250,263,301,2,10,10,10⟩ 0xc740802187e438b94511f1f182d11475b6ac65d5539604e10ac42109972609013289215d581615a950526455539734ddaced31ed86a3b8cd628320f552d6452554166589a9ac67bd91d6a04193e1f859c983f0e5a7a98841bbb0c2d5549615aa8923c881378c40adb2e887b5821765c593204775698620c5a360e7857b886225b36ab755ceaf00ed591705a2a4aa37adc60300ed55d635ad4f152525af67e7d919c821e19f26d90151c1d00d5195f4f9848fc25d926518668fe1a87d000230014f958569fd9602897415e581a283009da72697b98816c385a92af8457b95f419c171b385b8b00035a3dec7b5238761e56dd531ed9395e59db06b46115787403d976028153f0000154f4e6311b1d4c0e15015b4e592a541d59de0279d6a89604d5715f56d9e6545a59025b78d6007c09d92e5e96d90820095ba68560d5f89415552d645ad6ec2e089a22849514e8d413d9fa8d785715bc4155395b585d70440c59ba8d9bd6c5231cd515474352088b1a14f1574f10d84e08187a3d8c143027014 14 16 6
private def block8_15 := threePacket 5 ⟨3743,229,239,411,2,10,10,10⟩ 0x7126b9a1068b62b974df26a9a4307671a426692d0f47218182697921f70dc179cb5a16611b8bc229ab2528a27c25891d9287c149a7a9686a7a64b809d68b62597ba4a94d58d644cda573c4f9739c84717c6759094f8410f571e6e94951d401f19cde869590a448355fa0771911c8f239702679723ed906497658d5c98563b8598f135125762619197a89810191298619a0f206599765890df685f15577e5d94e912b2a35741ab655419986357289e24192ed98b93b15e54136d6a5a26b20f6d1e41321e17fa5d9999dd344e53e9a3639479a65d97e6808b1239062e9826328d180880211d318c5fd972fa6499a69684d298aa1998cad89adcd48819140562561568b023191e9b9a280a3c8a589c6b0998d6d483a521d16c90009e1997eea4a523453b4619fae363d4019361d9a44f151896c8a5dd3800001d31885ee3c183625800761f16c65a9419444e1053d59250d7899e5c9856878292e0ea1a16d65f90daf04a149431885be3997c4ed398481298be5495e8cab39f57f1ae5793dd94610 14 16 6
private def block8_16 := threePacket 5 ⟨3850,273,292,394,2,10,10,10⟩ 0x90699a39aeedb1e98ce818a9c551928186a558c5454880f5a2ea59710346d0a14396f57aa0296981b6d2b209852318f9b20e11c199ec09e94a56d5e1a1ac780a80e3d8fd0dc7b159a2ecc80e5f9b46f15a45f1017e23c91d760ca139a727f801a25bf5f56d9af6c538c6f1798de649997d464001986bca1aa828776537c631b990ea0955438bd0dd8ea9a99d6ad685a955d745e1c969b1d9836358b5054000059468f8d6a32e37f12d4fd1618464a93545c430e9abeb576563580341966b79ed318ac169a3e5394de2c3d0b9966bb7e9905f95e17098f679b54590a17da3a9028022a8613c4ff2b55a5cd6d1d84af1b97b6458b52dc230c9ab1c562957dad5d99567799d000210c98d65090931106349685dc699e05eb3b598eaa891b24670b97723f8f1924250493ed5d55d78a145d143950579f882f0b978e388e15283d0ad9c677951515935014256358d4ec400e1986af96585ca11c5a767a839a1ec15c98ee5f7858f4210798aa6a8edb7c690d19babb8495455e4057c5fb771c0d371c0 14 16 6
private def block8_17 := threePacket 5 ⟨3952,318,333,463,2,10,10,10⟩ 0x86686981681df28189e4d8fa7f67a7b93e15557d9faa27fd238df27d98a8c93116c6a00187e3c885581d873d8da9c9d53ac6e14d7462e8e691ea67ada0afd59181a187c139134435872579955d0580bd8ba1d88a3bd4f52d0004010591ac192a9d9fa7d98a8e63ad5e9705b68ceaca017101a0358d6ae86e95eb479dc180e04d72a3c901560801e598ae36999ee9e581876845ea6f62c8cd92c4614d7da6e9358da9857d91e9a8a94001c02d8e2a695dbdb2814d7ea6d7cd47970579ac2047b686a8a94d5f1cc1bd94ecd732932508bd8308c22d90a8a946902c06055894d5698da839511d0e2345706208ad3d84410594ac47aa4218558d430be1bd8dab38cda102809d936c077d469364558466c7f57e5040b19262d8d2cdd4b5569b6cf63db58000356ae2c8a525c350ad629c4609471655617fe77949bcae813d8f6ab89d1f8ec0753b15855195ac255d8629892d930020358c25f8ad2cce905d3b54b50d519904357462a7950e8461357221186d3592a3f58629890689e6695d3893a11c 14 16 6
private def block8_18 := threePacket 5 ⟨4062,326,349,499,2,10,10,10⟩ 0x7f43402d4cda96ee926759b57880a05d8f6b59b2922af92dc51e05c1946488c1679204616ca4791d3d9665958c29d952481b56a53b80e04589a7997947800055962779c5d017a52d7a2507a55da057e19467b9f10c08a05d8e2a7a05a5adf5b5601fb7e18716846d8b6a4a328963c8953d95c595896b99468d26396df382202d88e609d9a86c85ad94ed785d3b94a52d78a1c8b9d196459da02ae6e54a0fe3fd5a5de7752391c08d8de6f9f11707c0d582a647829d65a8b5b29543758de8a9cdc282e0e181a8b80d369605957a64985a882ada0d0508c17d901e37e28d29b925190b41ed6d22f8e6926b07bd5adae59985a98a3e78273911559c249555de27a596edd5959ae958118f8ac2357da7c9c68be9b9d5471a566d8ee5899a88e9e97d0408e17da4adc55a866ad8f50000e0017da3a8ba692146b53f15655d8169972d1a4260f187aa79dd6800e0458ae9e8f682a948f5ce8601356be238c9cadd129d9464c6cd3315a53d88e9d9cda812718595a308d93405205d659b660d9fef457c 15 16 6
private def block8_19 := threePacket 5 ⟨4173,353,373,433,2,10,10,11⟩ 0x53165cbd2b0a3dd448a174162ada9c9d252f61d1cb9266576549d893049566d9852de9e29ca98acda9941ccd15ad58540a95453ecd728fac2425815dcb3aa769d8725094ecbc8dc3889652a51f4049968ba2192c670d0a7aab6814fb0c41b29ba7a9b52d8cdaca9456017d9495673e22c09a0995697442528cb127c4a422879aa1a4f98538cdc1c2a9eada5b4c32c0a9299e7c99a53d444fe85a0e44554f5a9116120801395473b4a4a791d07f55059524ab2b015855592a4b125fa668b4260f0252aee4792649f3fcbca2c67874d314591824813a4214b91cb41276a627456e3e622aae2898e65453b4d48500b808545d593dcb32e05c9600b1288a6aa4e3252b2f8c2a9566099d230a324ca98b0a3791f4c91aa0001207149f444a4932320a84d42fcb5a861844795413bc6891a4610e556d15202868000014bf3a4f8a068fa21523bdefb2250ac1194f5514e92c09564c4942a8ab297e7a98252b36ca28300e840544d771d2841ae63152f60b30a1a1744d537547462761530c94bb44cdcaf45655752b49315c9ae809a0 15 16 6
private def block8_20 := threePacket 5 ⟨4292,397,428,499,2,10,10,10⟩ 0xb162f89a9faa89e52c86516991a679de9eabe8c54fc3d1099c6ada1eab23590db6b0754596a9da45d5c650ed95a69979aa9412b99b2a19e698a95a014411937196a9a9fa9c2a6a0aa16af8ba9566c9e9108871819c6919829ce70a156293d5298ea679d94393c4259a64799590a63535a4a638968ba5a985530eb0a1a0aa79069a610859000000419fe629ae9aaac9917b61952d9f6a29328e25d9d296a9aa3a95e9c9e95d5381019b69c9be9168ba39b22bd53195e4697e8f25d99940d3f511b2a2d6f69ba2d90dadccb0419ce819ab77e158c1a025f97aa1e529853a1114819d681842986718d54915126998e8b9beb16477b1b9de75399ceb18ba9aa849690b8590b99826a8868d675985989671f993a799556b8f719194a7e981429234e9a962a83a96e979c1e512d4499725787a9a29d8e51c85719187e559b5659d274570dd1791a5a9a505986708a53b0f93a994a6d9a1720b90919ba84872a1e3d8bd1408919192e8b98dbb0d836590a7c9ddb0a704fd9a25798693285891dc803000 15 16 6
private def block8_21 := threePacket 5 ⟨4416,437,443,549,2,10,10,10⟩ 0x8aa9395d7864080990a708aa97ec09293312045d962a197a9fe508c13c9444d196e8c9e36ba147218c26098285e789b56b4c82d18d69d9d69625c975284a42a1962b6962a3e4f8b1a22c14d595ab690f658921417a22b80e8567a98d4790a041956a798e74a3a861a9a36825916ae951ef93c22992aaf989469464818da9199a8da8a9c52106c1b982e689aa952959494f14b4c597eac8828aa71961381324298ce448c28968e9912f0bc21991aaf94291e9f93d791cc4bd946879a28fa818953a12047999673962982b27a10000000183e2286ea5e4f819b9a0a4b588667826906989551245c11d8427485a94e939253b13448986254956912a8941be2494ac 15 16 4
private def block8_22 := threePacket 5 ⟨4503,467,469,557,3,10,10,11⟩ 0x4bd53d044ed2c88a14df60ce6931ccd1a1224a424c53952b3335b970a62533d5d3ab214a224c5315674524a938cd04892648d34012545c559b98e495352aca893b55d3492248a1a454851f27a4c35650a4d6374a114af405009335753813e3223ec5355793424b750ce85311180314c7504d69395831692249624115ee149594e5514c8937d1339173c95244521c9f18a48941ce647220c6214bd4fcdc92c5353c157562a5252a55538a4f92ac8c4d839ce0949b41c7a93752b2918ec2908c5235293435758324e52cd412ba4e1584885ce27491150f32cac931d4f2991c8971e452e55b3424bd4a4cc522bf8e514d35fc2092bd5b2f91ca9c24052fd2b34b43c2608c52f5572d24b54c4925555f69195475ab6e937d0b2d11908c1d0d28ce7189348eab72529d412fb5517624251fd293224b74948056c3502815292b45c8ff4831f11ac7c19c52c54f2a25092948057453a8f9398fc3b490ecb32717ccd983a5325111c24a7404b042209c2114a150cb89285372191e8a4a685175012ca4a9424b24000a81994a5374ba9205092310980000052a5151a8 15 16 6
private def block8_23 := threePacket 5 ⟨4643,505,539,593,2,10,10,10⟩ 0x9e2a795a96a829f1aaab47b18a2569be99299929b5b0748d9d29399e966839c1799fe6319764699a98e8e999f310c3919968e9f69a66c9bd7e1fd8399d6979669727e9bd6c1544999868f9ca9da8d97d441084999ae9899297281a19af20c4cd946668ebf687a1219d67d9aa9de919493984a1a99c26196e93e72949a52bc7119d67598b3c1104618a22189b8f1424999828598a9926b9b977e088119ee649828ca5f9cd769622b399a88951922736dda0a3792b80a077698fe669929c66496d3d4fc3f198e9790e94a709753e8fe4218b2379329366e98dad2e945d97a8599295e699a96edca6cd9d27e8ba8d6679728de5c9537717e5699927d91b398ea4118e24c98692e709d53c0f44219626e94a89655901ae2d944d94a829868d25d959401102d199e6d932962328d53b1024398d26793b7e9e379991e7c9868ca5b991410fa35995e7c92a93a80951709be6ad8e25895a9aa4492576df07c186e3b88e8ae4c9590000000199a5791297a6790d320c62cb95664941b2ac943593a75904 15 16 6
private def block8_24 := threePacket 5 ⟨4784,739,771,801,3,9,10,10⟩ 0x15c623c4198281d461944939731aed9b0802817374ddedd94f0a65016b9aee32749e1dd17198a4c9771c8dd31403a287739c7de150553b016ddced5b09833091709b4dea765c2d111b8492d3701d1e41599446146e1a37c96f18dce39116a7447cd5a4236b1c5ce137853203661a0d39100382236cda2d7153133a5164db0d84731d1ce30e02818171992d62719acd71569409396a1c2ddb2508e4a3649aed1989a0e4716a9b2d1b8ed7467c110321836a5b6c6e6e990c4a6edc4d3274196cca681bad89399037316d9c0d326b9aece95b92c8796b18ed1b028260c16b1bed7a719acc090e8401f4761508f96ddcec9773168954370f87816b1c6d14641a3d1a699a6c310280e12962198d433a0fc6436c5c5c790281d1336bdbacb92006a261675a7d3a6f59fcb1458de6c16b1c5c7a65dadd213c8c770c0f0382447cd4c211671b3d431100807364d73c81190762615d577c634590f6f161da0bcc69da5cca6bdbdb61464460415f99ac6267db1ca1634b35b16c1a0c0a625a2c8900000000 15 16 6
private def block8_25 := threePacket 5 ⟨4991,721,797,847,5,10,10,10⟩ 0x771fd8b02c6abcc461a75097a1bc4fac26591a603b8909310be9086288be1b98f8c0611205a2408ffc30d385d67c6121868200e04471374fc8b52f8b290541d05c22385d16836f5db8342b41a08d0dd67ba0b0b90e9a76372de080c2d11fc7b0dc0741fe13a4fd406671de382c4e2be8fd91bf6c1fb3384f1c2419a9624a090cb9ab70dc3791fa08541b0a04599644cc8de34ebe95a3751e2137cf63e616292c2288efaacbc85bc79e081ba90225e16edec7c84e13cef704400b0702274b22ea16f1ea7d84ddbc101840f0f0660b9ce63e63190221908e1bb49591c66d94c205a230f81665c47c04d6342f305bc6f99d0b26d7bd62645c27e02110723e91d07898022e49baa416f1d17b46dfb24d20db4785f00b14190f84515525708ff2de91857869de01376e73b41330ea1e889629ab905a0705e8185c160dc36e9b07b02c01902715a471dd1134ae33ea1872482402ccb8aeb0c860f80c224aa92c81691cf7c06000002211ae6c91b2296942c016e5a476061306c3a0da26bddc083c1c0dc446d4a5982ccb16e889a9705de09946d2103611ae720204000000580691e0234ce63a80 15 16 6
private def block8_26 := threePacket 5 ⟨5260,132,307,967,10,11,11,11⟩ 0x1e8000000003d0000000007a000000000f4000000001e8000000003d0000000007a000000000f4000000001e8000000003d0000000007a000000000f4000000001e8000000003d04a6ac500080b31222a2700c514a58460647819081404a96ada118061661ca1701e8eaf18560794f5318bf0738920a008031e64a4230605dc1b40500cc0d4b08c081fca740002337979001066522c784645677a16475190fdbc88e202204859154103ccfca098d86e1a43c503076b1573a0a234688f44042a0e51e88306d14a30f030a02d2696021e46d7054083890c1f2818931c73ab020ba39c7700e1d0850ef4041e6dda1080e61e07494024d243683c06174778ee4082feed21c8186fa0340301cbf40d8fe0295175110c132f701a3d002251653550109c3ba8060397b8091a4090e0be9c18181792c2ef004b53f78f60315c7d91c8011d0d55fe802505dc45d018aebdf8a8009a1840e6000 15 16 4
private def folios8_0 : Packet 8 := book [block8_0,block8_1,block8_2,block8_3,block8_4,block8_5,block8_6,block8_7,block8_8,block8_9,block8_10,block8_11,block8_12,block8_13,block8_14,block8_15,block8_16,block8_17,block8_18,block8_19,block8_20,block8_21,block8_22,block8_23]
private def folios8_1 : Packet 8 := book [block8_24,block8_25,block8_26]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem actual8 : Covers 8 m8 := trim (book [folios8_0,folios8_1]).correct (by decide +kernel)
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open PouringTails.Packed PouringTails.Words PouringTails.Three
private def block7_0 := threePacket 4 ⟨829,1,27,155,5,8,9,8⟩ 0xd7358006c1163e2c82684860126001c447bd88cd5e8c2cf368f8945a1c4181260084d966561c037000755da501c05d800700627e2ca4e8f86fc64021774c0c8a5616b617a488005e8fa3e280368f8a0450442aa7a8f86e544461903c8786e9e4001b6661585c962001b73c878a4e0c4228a511188c158c028c1983860cb20c1881a8886d8001419f368f8aa8d21e2b4568f8808627e288198389c8727e2561c14127cda3e1b11700866cda3e2961c090a88660e2a84a098978860e2a5511185b110001b050158888fa3e2003e8f89dc6402296138386a1580019683108a18561e2a425838a892c1628815838a18560e28c50158ab88e0e28c13838a084e0e26e1da58a184e0e260189f8a389e322a817838a78625e26839818a41405668c17878a283e1e28813839220361e202189f8a2056162860b879020da3e4a60f878a7cc00220d400faa3d36002871b00aa29340048c0d87b2152e00604368fc19cfa3ec7a480009c116000 13 16 6
private def block7_1 := threePacket 4 ⟨1059,1,19,158,2,8,9,9⟩ 0x49455a94c8787103961924a46f716ba64494328989748281d18a516965d382973a2e39782a0ad25b1131790002d152d14d6c9694972a6a953eb78116fac8ad192b8e548441616b8f08971ade892020855142bad12e98999542c9498c9807170b796d7049805481ede121ab059388e8a170c80115a4163e4e2c9496ec80017bac47d4f34401372c92d6fce83132b419113aa9d1649554d6bc8031649c1e96d0f005780c0e911a788180278dd5f8380d4c4464d47aa0015d9b13a5eb703d69b60315fb3aad6605421609447e739008d3badd190ca657639260fe6084c7e4131a5d66968411ea6ea6599c11a4f0988d6445c3117a9a72688e8a21b1d1d65092d5752a8805669a59565a58115b9647d6605421002292a11a3192252487d64c40015bab46e64af08d1eb0041682147d4819c19528e45663944bd4e888a158a947e6aaa0ae0613d5a3a280665aa245656cc094 13 16 6
private def block7_2 := threePacket 4 ⟨1178,1,19,145,2,9,9,9⟩ 0x7bb68b4bb5e8c94006c212275020d731b0c6ac646d56204f0ca9688ad15c379a4bb9349a4d46233310663254d21884adcce704927a44a6761af11728118abde49d558ba062a485be920af9069bdc2b2460581426a6834d52b485c95da4cb534d01c2cc4a199898fc60b4e8ca35f21b0f29e601c15d2f0f2c8168945d80c0b2373ba21890001692d3270550780531b381a58302818ba9e8b36104402290441c5242e8c094968ac4c89a14306889d956ae0a299d74cb4b89a0f2e7571c924af856abdb8a74b06e142d5a3a21362183c8c556b448cc01228d7c4017224024cad146a5605a322737793965ac026afe2aec49c572c2c53c221121609098124a25625200a7b58a117f83024ae0e48254040092fe5012d3ca6ca8a962eaa518ae0f2a96e36d1b2b060bb956585f87c0027b7c409731b0ec9155e585bc9a0e2f66790d8081c28af5daec5b81801a4a592a17c8541894d28a39f069352f30602c 13 16 6
private def block7_3 := threePacket 4 ⟨1275,17,46,188,1,9,9,9⟩ 0x769e4f155cb18519ad499862d58b85144ad3d41a271eaed9d172093128b3da51eb0585149d0ef5bc119f4eab0a16fac9256d93cc1403b5fd508dc9d4fc05d7799acd154391b74e38139784253b6594cb945c05f730b407724ae19d0c9bcad2fae5875ba8c593a3f16131a2ca151a596330b0d9d2f39d85078dca148badd5139e4851aa99732999cbd59cd5a96395cbf3cbd61b0a8e495574b1d9001f89d353b9f177834313f419e75a08c5f221f10d4e8d4a111a51571d9b883373ee151d138915d3e5ed44ab58965b459f2b0003556bbd77409c0e542b95555ecb50730204b7108f09b55ac5951b124515fa94d76f46c4f1ab098727a64614443dfd739c02961968dd9ca148d6929951989d47d112a18150954ad4a970b31fb0d8d52c5545759ec050fa1d3f8290c294c48de10eaa155772b16d83160010927d5d368ac315e411735aabc6d55bc4f1559209b44ab17c 13 16 6
private def block7_4 := threePacket 4 ⟨1371,68,69,194,1,9,9,9⟩ 0xc1b0c75ec36113eac15f44315732193c9d59c7219112609d373497947ae15f6937dbd189785b5c496134c8a04709214f318274c776b29513e38cff5cca9fb229504f763e14148421c351c29bb4c9a8c1543a9cb5e100591a2a94359a289931b7d53059e88b50431c910a485b4c375b769bf1571daad514f9a07743401d3612e05552c11db38b80e71cabd4f599604355485b36b9b04f2f2b13f7f3295330b5d3d343389549b0d7933b584f2d2b94f42b70e75d499af362a04d46bc1cd409107f282b14d2bb014f50c61613994057413b9cf1b8f82b48419ab2cab54d8829d370d1489b60c69912d34c77282954b733354b24a00f75b1c8474ec1de7660c0613c3b91b650d05f659e8cf0d8803f51c5a011300001001c8d332a8d4557491a30888025453b9af110e80117a914156c9145432f93d76898434cb7da7868f8535db392f5bca9432caa53f338f8577030d48 13 16 6
private def block7_5 := threePacket 4 ⟨1467,107,131,166,1,8,9,9⟩ 0xc3890c2e872784c67e84b3ddfa92017d9af3807a5ae4520bcddb9b79c3a62ee656dd763436be9d5d79f908f2be6f6f580b297bee2133138b8b2f57978dba242ab61ebe77fc625adf784edee7c2cbaddff9000386efb7f605be7884bda21919eaa232db6c754323822b61c3896e3ce52935758e9a647abb1f7cb46aaabaee85e34e07b7299cfb155f94052c97062e371c56b7df7f16938e4ac76adc5ca5420ad5a1b3338204a694247dfe6a38b79f5e5532ad0acf61e45421418be1f76d45a4a42ee6df44420e0eabda1af83058b2dd7e7354a878fb45e1c75f8ec7ac65f676d2660eac5818149a323ac1644adf20014b59c3a96b8c8f2fc784ed3e3a1ebba05459f868b2d873f7e52171ab25c9977b9fa327e4144c3a2129b49dddd3a9a052cd4243d726c22b5dedc9bd99092d97c6e4a63618b9e0b455eada2b2b47c27124400aad9394 13 16 6
private def block7_6 := threePacket 4 ⟨1563,131,133,203,2,9,9,9⟩ 0x6dc0dfb419a6ce538a348af3803ad1314870b5e2b006b690382d68c3ad56b4d20bf1f0cf50488312ac73b914a1f8f0b9dcee04ac9447ad189bf1691187eb1e06fd4b472382e48db8198a893cb623af0518461e2c2813b9642986cb2e1aef600d946ad48bb9968c0186aedb0d875c370d2ea7cb8d5db9990b6a3ae652e792b2cd7fbe933aa0eab3e20f84f2ae452e67c3695e3c878b71c6e463cee3a2db88b95553b996b91ece865076192da8a389803417ebee508c6b287312d48b37941a28fab5224eb4163d142c67cb756d43110b6216cd43a5c28ace82b7125a0cf0b59cce34d8a543acc7cb1d3f2f8f4a85c0d24b438132c9843c9322810cb61e4d05e52a422ce853b589a6480b2610ba4cc884027a5a2350e97478b260cec4003c1aaca84bad7ac3d08b11628f6a400002c2783855d0f068ab5c88658496372f385a35302587cb3a18d954c340a2cc813656a45104afe00e56f43a19ad473378 13 16 6
private def block7_7 := threePacket 4 ⟨1660,163,199,233,2,8,9,9⟩ 0x6c2fe0d7638bae6e3a3cd3d21a89703bfc55a2e7516cbc7e96d349ff70b3bc18145a063b221e2281a9f164393c97fc3a016b367b960373316abc3d1619ce5161b877d572e7397034f994b171e16aba39942a81bd69393d97e431f96d3afa1351fa296cbaf9a6a3637d24191c963387d9411c1e16a3a7b12616de16a3cb91442a2e56ab036d0403cbd68373ba502cb21349f65965b17a100054d965bafbd25171d966babb95ca931975b131d43179e16c3438d271417965b7399301da116134f619a161e168ba35d3721a3964b477977be9e16536f7d3b0e90964373bdb48e93d673b7514b27a915fb2fa168b0b596136b4958afaa1513073664b83893f1cdbd6237bad66088f167312514a202115cb4b614109901692a7312b1d86164b5b894aad3015a34b49191085161b7b8970a42ad673823933185cd6237385390a0b96334b6d5f800015fb4f9a5f27ed535149b0 13 16 6
private def block7_8 := threePacket 4 ⟨1765,201,217,292,3,8,9,9⟩ 0x8d9a9c22857f8458af1ee6ef69d795cbf7c92ea03d84da4e4e8935f56154b7b7d2edfbd65cae4a62a5747294131340a99dbe042a5e4a2b97e769512d9dcafde1ca5a704796bb7c721939c9a0a99c5e0c5c646a29a717525ebcb70a79617c97cec732b37d75112999a0ab9f1d096cdbe32f74e5115a3af912c1e7dc5a714692b5766fa583c7a89e558d4588e1d24b678ed16196148ac5d5d44d070552a873f311e9e1b8ab5e3cc954f1e1251493e156bcf8cadded9255cf5d72f9120c150b5b7d299d3c454aa0ad29770e8a50b8f88b4dece455ceecb4aa786c10011510a6dc59c4666e742ab786c14a32acca95b9944344f522a7776f11b151892e5f712526dbe02db7d2e152ba778af5ef3a550d9de2ab73e4957b8b0d28dcdc245e64682a56de925a322d0a1d4550526daca24328ab94bb6ed49a96978528d9d22232e2e150ba360c38b4b8550d6ce2a2644c94fb8b74aa4000084e463c29d736b0 13 16 6
private def block7_9 := threePacket 4 ⟨1891,321,335,369,4,8,8,8⟩ 0x9ca26c39fb9b22a1acad296a6ac1a0c07b5a0b0ae29ab8a61acca6619dbaa83b2d25b19bada9348685e799b1a89829081196b1a433e3e3c194ae9d292b0a119cbc83196b49c3b48f7918ba6a3292a79c491aa9b5a88e7d4122c28192aa993867e5a18cad96292a794164646f498b64f384a29b1182c1638aa49d14d6e741809b9a3b474501899b97288a29b289a69428ba38f19b906d18a90833acae3a17b9894284a492156601c376898a1a14c584ac8a201869788285a28a4819b94191977818a838633e2c2618493852838b8e1484c5616e858e392906917a9b8926687882749285276798619ea42c1738a8b2808b7f176484917b96892728b881140e0a17c968527a98861614a4a1718f8427a997d1486057468665a17b98772778f86100000017c897f3a45a42178907f2768384192b01c375828314c303b3718f7814b5252170837e278787f171635417681750 14 16 6
private def block7_10 := threePacket 4 ⟨2081,367,387,437,7,8,8,8⟩ 0x86a4a3010d4946021a928c04352518086a4a3010d4946021a928e64d6546a88eb67d19150f2405c272943ceb53c0486a994092758de21b9a1ec240b73b837ba99d130160b605e28e701c24d9b048e847b210130de1000b0a81b6444a857ca17502d5352609ba625c22f45468578664c11012cb810c000000b4ca46839c645106b913100559e9cc20c222101638e8a0ed71cf21d35ea200951f1d03597f8602e920a605a1e5fc130c4c3014c4c130aace9020972020842f433f80 14 16 3
private def folios7_0 : Packet 7 := book [block7_0,block7_1,block7_2,block7_3,block7_4,block7_5,block7_6,block7_7,block7_8,block7_9,block7_10]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem actual7 : Covers 7 m7 := trim (book [folios7_0]).correct (by decide +kernel)
end PouringTails.FiniteRoute

-- Prior large-total certificates by @jiyongparkphysics, OMA PR 249199.
namespace VesselShadow

open OMA.S_oeis_a383586

/- The two possible reference shapes have labels (0,0,1,2) and (0,0,2,1).
An upper-to-upper pour swaps the labels 1 and 2. -/
private lemma reference_move {w : State} {i j : Fin 4}
    (shape : w = ![0,0,1,2] ∨ w = ![0,0,2,1]) (ne : i ≠ j) (ord : w i ≤ w j) :
    let w' := Function.update (Function.update w i (2*w i)) j (w j-w i)
    (w' = ![0,0,1,2] ∨ w' = ![0,0,2,1]) ∧ (1 < i.val → j.val < 2 → False) ∧
      (w i = w j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  rcases shape with rfl | rfl <;> fin_cases i <;> fin_cases j <;> first
    | exact (ne (by decide)).elim
    | exact False.elim ((by decide : ¬ _) ord)
    | decide

/- A simultaneous pour on two states at sup distance E leaves them at
sup distance at most 2E, even for truncated natural subtraction. -/
private lemma near_move {a w : State} {E K : ℕ} (i j : Fin 4)
    (near : ∀ u, a u ≤ K*w u+E ∧ K*w u ≤ a u+E) :
    let b := Function.update (Function.update a i (2*a i)) j (a j-a i)
    let z := Function.update (Function.update w i (2*w i)) j (w j-w i)
    ∀ u, b u ≤ K*z u+2*E ∧ K*z u ≤ b u+2*E := by
  intro b z u
  have hi := near i
  have hj := near j
  by_cases huv : u = j
  · subst u
    simp only [b,z,Function.update_self,Nat.mul_sub]
    omega
  · simp only [b,z,Function.update_of_ne huv]
    by_cases hui : u = i
    · subst u
      simp only [Function.update_self]
      rw [show K*(2*w i) = 2*(K*w i) by ring]
      omega
    · simp only [Function.update_of_ne hui]
      have h := near u
      omega

private lemma obstruction {P : ℕ → ℕ → ℕ → Prop}
    (step : ∀ k x y, P (k+1) x y → x ≠ y ∧ P k (2*x) y ∧ P k x (2*y) ∧
      (x ≤ y → P k (2*x) (y-x)) ∧ (y ≤ x → P k (x-y) (2*y)))
    {d m E K : ℕ} {a w : State} (budget : d ≤ m) (gap : 2^d*E < K)
    (pair : P m (a 0) (a 1)) (pos : ∀ i, 0 < a i)
    (shape : w = ![0,0,1,2] ∨ w = ![0,0,2,1])
    (near : ∀ u, a u ≤ K*w u+E ∧ K*w u ≤ a u+E) : ¬ canEmptyWithin d a := by
  induction d generalizing m E a w with
  | zero =>
    rintro ⟨i,h⟩
    exact (pos i).ne' h
  | succ d ih =>
    rintro (⟨i,h⟩ | ⟨b,⟨i,j,hij,hle,hb⟩,reach⟩)
    · exact (pos i).ne' h
    · cases m with
      | zero => omega
      | succ m =>
        have nextGap : 2^d*(2*E) < K := by simpa only [pow_succ,Nat.mul_assoc] using gap
        have room : 2*E < K := (Nat.le_mul_of_pos_left _ (pow_pos (by decide) d)).trans_lt nextGap
        have compatible (u v : Fin 4) (hl : a u ≤ a v) : w u ≤ w v := by
          by_contra h
          have scaled := Nat.mul_le_mul_left K (show w v + 1 ≤ w u by omega)
          rw [Nat.mul_add, Nat.mul_one] at scaled
          have hu := near u
          have hv := near v
          omega
        obtain ⟨hne,hx,hy,hxy,hyx⟩ := step m _ _ pair
        obtain ⟨nextShape,low,collision⟩ := reference_move shape hij (compatible i j hle)
        have strict : a i < a j := by
          by_contra h
          have e := le_antisymm (compatible i j hle) (compatible j i (by omega))
          rcases collision e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
        have nextPos (u : Fin 4) : 0 < b u := by
          rw [hb]
          by_cases hj : u = j
          · subst u; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hj]
            by_cases hi : u = i
            · subst u; simp only [Function.update_self]; have := pos i; omega
            · rw [Function.update_of_ne hi]; exact pos u
        have opts : P m (b 0) (b 1) ∨ P (m+1) (b 0) (b 1) := by
          subst b
          fin_cases i <;> fin_cases j <;> first
            | exact (hij (by decide)).elim
            | exact (low (by decide) (by decide)).elim
            | exact Or.inl (hxy hle)
            | exact Or.inl (hyx hle)
            | exact Or.inl hx
            | exact Or.inl hy
            | exact Or.inr pair
        have nextNear := near_move i j near
        rw [← hb] at nextNear
        rcases opts with h | h
        · exact ih (by omega : d ≤ m) nextGap h nextPos nextShape nextNear reach
        · exact ih (by omega : d ≤ m+1) nextGap h nextPos nextShape nextNear reach

private lemma from_pair {P : ℕ → ℕ → ℕ → Prop}
    (step : ∀ k x y, P (k+1) x y → x ≠ y ∧ P k (2*x) y ∧ P k x (2*y) ∧
      (x ≤ y → P k (2*x) (y-x)) ∧ (y ≤ x → P k (x-y) (2*y)))
    {d x y S : ℕ} (pair : P d x y) (pos : 0 < x) (xy : x ≤ y) (y2 : 2 ≤ y)
    (hS : x+y+3*(2^d*y+1) ≤ S) : ¬ diameterAtMost S d := by
  let K := (S-(x+y))/3
  let D := S-(x+y+K)
  let a : State := ![x,y,K,D]
  let w : State := ![0,0,1,2]
  have gap : 2^d*y < K := by dsimp only [K]; omega
  have lo : 2*K ≤ D := by dsimp only [K,D]; omega
  have hi : D ≤ 2*K+y := by dsimp only [K,D]; omega
  have near (u : Fin 4) : a u ≤ K*w u+y ∧ K*w u ≤ a u+y := by
    fin_cases u <;> norm_num [a,w] <;> omega
  have positive (u : Fin 4) : 0 < a u := by fin_cases u <;> norm_num [a] <;> omega
  have sum : total a = S := by simp [total,a,Fin.sum_univ_four,D]; dsimp only [K]; omega
  exact fun bound => obstruction step (le_refl d) gap pair positive (Or.inl rfl) near (bound a sum)

/- Two small vessels can double independently, or pour between themselves.
The five concrete pairs are checked by a three-branch recursion. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem largeCases :
    (∀ S, 2134 ≤ S → ¬ diameterAtMost S 6) ∧
    (∀ S, 7330 ≤ S → ¬ diameterAtMost S 7) ∧
    (∀ S, 23866 ≤ S → ¬ diameterAtMost S 8) ∧
    (∀ S, 75349 ≤ S → ¬ diameterAtMost S 9) ∧
    (∀ S, 215164 ≤ S → ¬ diameterAtMost S 10) := by
  let ok : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => true) (fun _ f x y =>
    decide (x ≠ y) && f (2*x) y && f x (2*y) &&
      if x ≤ y then f (2*x) (y-x) else f (x-y) (2*y))
  have certificates : ok 6 8 11 = true ∧ ok 7 12 19 = true ∧ ok 8 24 31 = true ∧
      ok 9 33 49 = true ∧ ok 10 51 70 = true := by decide +kernel +revert
  obtain ⟨cert6,cert7,cert8,cert9,cert10⟩ := certificates
  have step (k x y : ℕ) (h : ok (k+1) x y = true) :
      x ≠ y ∧ ok k (2*x) y = true ∧ ok k x (2*y) = true ∧
      (x ≤ y → ok k (2*x) (y-x) = true) ∧ (y ≤ x → ok k (x-y) (2*y) = true) := by
    change (decide (x ≠ y) && ok k (2*x) y && ok k x (2*y) &&
        if x ≤ y then ok k (2*x) (y-x) else ok k (x-y) (2*y)) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne,hx⟩,hy⟩,hp⟩ := h
    refine ⟨hne,hx,hy,?_,?_⟩
    · intro hxy; simpa only [if_pos hxy] using hp
    · intro hyx
      have hxy : ¬ x ≤ y := by omega
      simpa only [if_neg hxy] using hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert6
      (by decide) (by decide) (by decide) hS
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert7
      (by decide) (by decide) (by decide) hS
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert8
      (by decide) (by decide) (by decide) hS
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert9
      (by decide) (by decide) (by decide) hS
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert10
      (by decide) (by decide) (by decide) hS
end VesselShadow

namespace PouringTails.Rigid
set_option maxRecDepth 10000 in
theorem high_row_zero : commonBad 35841 71680 0=0 := by decide +kernel
end PouringTails.Rigid

namespace PouringTails.Rigid
open OMA.S_oeis_a383586
set_option maxRecDepth 10000 in
private theorem row_one : commonBad 35841 71680 1=0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem row_two : commonBad 35841 71680 2=0 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem valid_pair : lowOK 10 51 70=true := by decide +kernel
theorem ten_above_107643 (S : ℕ) (h : 107643<S) : ¬diameterAtMost S 10 := by
  rcases lt_or_ge S 215164 with small|large
  · apply upper_of_masks S h small _ valid_pair
    intro r;fin_cases r
    · exact high_row_zero
    · exact row_one
    · exact row_two
  · exact VesselShadow.largeCases.2.2.2.2 S large
end PouringTails.Rigid

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed
set_option maxRecDepth 20000 in
private theorem band7_0 : inspectOne pool7 1180 1181 1696=true := by decide +kernel
theorem band7 (cert : Covers 7 pool7) (S : ℕ) (lo : 1180<S) (hi : S ≤ 2876) : At 7 1180 S := by
  exact one_at cert band7_0 (by omega) (by omega) (by omega)
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed
set_option maxRecDepth 20000 in
private theorem band8_0 : inspectOne pool8 2876 2877 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band8_1 : inspectOne pool8 2876 4925 1956=true := by decide +kernel
theorem band8 (cert : Covers 8 pool8) (S : ℕ) (lo : 2876<S) (hi : S ≤ 6880) : At 8 2876 S := by
  by_cases h2877 : S < 4925
  · exact one_at cert band8_0 (by omega) h2877 (by omega)
  exact one_at cert band8_1 (by omega) (by omega) (by omega)
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed
set_option maxRecDepth 20000 in
private theorem band9_0 : inspectOne pool9 6880 6881 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band9_1 : inspectOne pool9 6880 8929 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band9_2 : inspectOne pool9 6880 10977 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band9_3 : inspectOne pool9 6880 13025 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band9_4 : inspectOne pool9 6880 15073 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band9_5 : inspectOne pool9 6880 17121 376=true := by decide +kernel
theorem band9 (cert : Covers 9 pool9) (S : ℕ) (lo : 6880<S) (hi : S ≤ 17496) : At 9 6880 S := by
  by_cases h6881 : S < 8929
  · exact one_at cert band9_0 (by omega) h6881 (by omega)
  by_cases h8929 : S < 10977
  · exact one_at cert band9_1 (by omega) h8929 (by omega)
  by_cases h10977 : S < 13025
  · exact one_at cert band9_2 (by omega) h10977 (by omega)
  by_cases h13025 : S < 15073
  · exact one_at cert band9_3 (by omega) h13025 (by omega)
  by_cases h15073 : S < 17121
  · exact one_at cert band9_4 (by omega) h15073 (by omega)
  exact one_at cert band9_5 (by omega) (by omega) (by omega)
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed
set_option maxRecDepth 20000 in
private theorem band10_0 : inspectOne pool10 17496 17497 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_1 : inspectOne pool10 17496 19545 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_2 : inspectOne pool10 17496 21593 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_3 : inspectOne pool10 17496 23641 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_4 : inspectOne pool10 17496 25689 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_5 : inspectOne pool10 17496 27737 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_6 : inspectOne pool10 17496 29785 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_7 : inspectOne pool10 17496 31833 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_8 : inspectOne pool10 17496 33881 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_9 : inspectOne pool10 17496 35929 2048=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem band10_10 : inspectOne pool10 17496 37977 24=true := by decide +kernel
theorem band10 (cert : Covers 10 pool10) (S : ℕ) (lo : 17496<S) (hi : S ≤ 38000) : At 10 17496 S := by
  by_cases h17497 : S < 19545
  · exact one_at cert band10_0 (by omega) h17497 (by omega)
  by_cases h19545 : S < 21593
  · exact one_at cert band10_1 (by omega) h19545 (by omega)
  by_cases h21593 : S < 23641
  · exact one_at cert band10_2 (by omega) h21593 (by omega)
  by_cases h23641 : S < 25689
  · exact one_at cert band10_3 (by omega) h23641 (by omega)
  by_cases h25689 : S < 27737
  · exact one_at cert band10_4 (by omega) h25689 (by omega)
  by_cases h27737 : S < 29785
  · exact one_at cert band10_5 (by omega) h27737 (by omega)
  by_cases h29785 : S < 31833
  · exact one_at cert band10_6 (by omega) h29785 (by omega)
  by_cases h31833 : S < 33881
  · exact one_at cert band10_7 (by omega) h31833 (by omega)
  by_cases h33881 : S < 35929
  · exact one_at cert band10_8 (by omega) h33881 (by omega)
  by_cases h35929 : S < 37977
  · exact one_at cert band10_9 (by omega) h35929 (by omega)
  exact one_at cert band10_10 (by omega) (by omega) (by omega)
end PouringTails.FiniteRoute

namespace PouringTails.Cascade
open PouringTails.Rigid
def lowergroupedaBad : ℕ := 0x1c3ec7b0571143e8c43d03f0cc378439ea110770fc310d710c3b05e1ce7b8d61584e0e7350760cd3795312e3d0561f8b10c435a634fc14a728cc3195f10c3da561ccb74c11d8430f617c702cdb097315d3c8731c7b1cee75d738f61c9774cd30d5794c3f9511ceb9ce3d5d430f3145f32ef35477d2ebd9f71f033cc535e5bef93d770fff39e5f94ebd5dd1ff334f515ecc9ffb51fcbcd3f45fd09ff454bd373ee437e405f917f705fd3974798ffe05c9d3ff6efb1d4c4fcd1377cedff2d7f893ee40df13b7ecb1f430f991ffc4eeba9cfd19fe3637f47f2e5f1f67bfb735f86eebc55799cff75d7f3bf1ed71ff3bfd504feefdfc16ebcc7e549ff1bb5e117af37bcd9efd9fc783f6b9d6e06d3f5f91eab9a739b8f14fd5f67d0f7fd47e8dd5f979bf839d79afcb55fe3f67a1773fce71f75f1b99f97dcf199d95c7e3e67ad7fbd57f1c53f2b98eafccf909f5367d7ef7e5739f7bf9d1bd0bb9f8fccfd7ef50e7d6ce7e3f33f5f7f419d9f7df8dfdfdacbbb1767ddfed737f5b2c685dafb2fcfccfd2cb181763ed3e973bf4bbd76dd8ff6f97dcfd2a355b762fdbe3f73f5f8d7cdd9393fafd9ff3f37d9774f5ff0fe5fcf5b78ff8f93fc3f97d3f65e97c3dfbf07e5f4fd8eaff0bd2fc3b9fdbfb9e1e83d4ff96edf47ef697dcb53fe5bd7d0abdb1ec3dfbb177ff47ea6f3f9f97ec7bd7fefbdf2fefdcfb47edfdfbaed1b3b73fc3997f3eb9f968dddffe76ffcffafcd9f370ffbb9ff6ae9b966ddc7d2777fc7d2eb5dfbfdf7dd8ffcf6fbd77cdcbef5f7fd79fee5d77d3f7f6e7d7fadb867df7bcbdf1f579bff9d5ffbd7b2d7ddfa5ff7dff734e5f7ff71a7fbf7fdbdfbed7ddd71fff3bf777ffbdf7f5eff9d6fdddfd7ef5edffbef59ff7bf5efd7f7fefbd77f5fbf7e75ffbff775fff33edf9cdfceef9dbffdcddff70fd5bd6f36fffbf5fdfbfde77dd737ff5b6f7cff59dbffddff
def lowergroupedaDomain : Domain := ⟨12625,18121,lowergroupedaBad⟩
def lowergroupedaBoard : Frame := ⟨53,74,60,-60⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem lowergroupedaVerified : certify lowergroupedaDomain 10 lowergroupedaBoard=true := by decide +kernel

theorem lowergroupedaHard : RowCover 10 38002 5497 (validBits lowergroupedaDomain) :=
  row_certified _ _ _ _ _ (by decide) (by decide) (by unfold PouringTails.Packed.positive; decide) (by decide +kernel) lowergroupedaVerified

end PouringTails.Cascade

namespace PouringTails.Cascade
open PouringTails.Rigid
def lowergroupedbBad : ℕ := 0x2eb6a4c3269241b214d870834c32c3920812494e4e7049860920e90b483349241921c3260d6cc32eb903aa249871b70432649f0a32c4c2cc92e983b830e9935b38c33608e2c9ad1c6cc1a6d973a30ef832bf2712798a0e1b65cadcb04bcb2cb069c70b306dbeaab1c1a70cbed1269833e796d8b0e3041eeafb0c1a62cb8b5b6b83287d7b836e3161aeaea8edaeae2b95ae9db3e796ba30a2b63afcce8e5ef6cb9b18f9c3baf8e9e33a28e7ff9cace3e70b6bf3b79a7bb38ffc38ab0f9e6dffee5f63a2891df9e3abbcfda2feac75a69eacf7e78a2a91f6dbffb3cf9828a25f5f6feaefda6fe2e91be9b32bfd79b2baa46dafefaef1a6eb2ff9fe9b33fbe6be29fa66daecdfcf1ae9abcd9ad9bbff3a69b6dfb669a6efbffbe6ff7a9b6edb7fe7eefa7dfaed9afccb8f9afdf7999f49bb7eb669f3aea6fdfecdfef5efcdbbd966dbbbfbe6ddb9fafd9bfedbff3bf0cbebb76fb3ff346dfbaeecdda6cfbfd5bf0eba937ddabff37e9ebeff57facafbcffffaeffdd769bfef7fe9ebeeb7d7afefb9d3afffbbfd46fb7fefdebfb8ef071bcbffdf1afaebfd76ffe6ff35ffef9ff07fbd9be9d3efbbffc1fef2ffe37fbeebef1f3b59ba9f7efbf7afbfefceff7cf99ecefdfbb7dbe3dbfe7b7af3cfbf6fcf4fdfedffef1ed9bfff3fe5a7dfbcfdc7feb4ffde9f3c73b71fe3dbff5afef1ef9cffebaff97ff3d7fb59fe2effe5bfdebce9fffebfff9e9f7bf3a7effaebb76e7dffcebebfe327bbb9ef9fbef9ff7e9eeca7de1dfffffeb25b929ff973ff9ff0edfeeabfe9cfbf7fc77fb9a0ef87fed8ff1fbeecdf9f3efbf3ff7ffb870e78fbed7ffdfb6f3dffefefbe3ff7f7bdb1ff8f3ed0ffffb6f28ffebe7fe3af77fbcfdff9dbefcfbdf97fbfbfff5fbebbf767bb6fff977ef8efffb67bbfff7fffefff77d9abcffdd9efbffdf97fbbbdb7ffbebbffed9eeeb7fd3effefdffefeb3cf57
def lowergroupedbDomain : Domain := ⟨12627,18122,lowergroupedbBad⟩
def lowergroupedbBoard : Frame := ⟨51,70,45,-44⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem lowergroupedbVerified : certify lowergroupedbDomain 10 lowergroupedbBoard=true := by decide +kernel

theorem lowergroupedbHard : RowCover 10 38003 5496 (validBits lowergroupedbDomain) :=
  row_certified _ _ _ _ _ (by decide) (by decide) (by unfold PouringTails.Packed.positive; decide) (by decide +kernel) lowergroupedbVerified

end PouringTails.Cascade

namespace PouringTails.Cascade
open PouringTails.Rigid
def lowergroupedcBad : ℕ := 0x13d751d34fa3e37b4bf3e72ee2e69d47c6f697674c9dd54cbe4f8ded6ece9d7faa98fc9f5f5adddd74f795717d3e7e35bb7a69ee6e62d6747c6bff74c3d454c5e0ecfcd7fee9cfe8e9c341d9f1ebfdd31fd1d38603f3e3d6f3a6bf6367adcff746e567cc7e4ecfdd1f6ecdcacedc7c9d5f36bfdd1b957d3cf95e7eecfd3ab7eaf2f072bdfc59f7f46f55e5e1e5fbfcdee7eedeaaebc1cbf7f1f55dd5bdd797c3d5efeb6a97af7bafbfc723d755d5ef76b7d77f2ec6ceed2a5eedefeededdcd3dde57dddbdd5dbcfb1e73f6adbb75bb72f97efc677bd7766bfc65f6f4f8ccd6f6eed7f8e9ede9f191edddd5fd77d353d7fbfb5b93e3fae76607275777f7ef47d546ceae4e2e8defdccf6e8d9d5d9dfddf5f9d5ef55a7b7b3f7336bf723d6e74f6767e66fff664f85ce9e8e4fcccdffccef0f9d1d9cbf9d9f5fbf5f1d7e33395f72beaf36362efce6767e6d5d56ed6c55f8cee4fcdef2aedcd8e9f5f5c9dfb1f5ddf9b9d7e36fd7f36bff97fbf7a74ec72767e7b72f4fcd4ecd8e4ecfcfee9eff1edddf9d959d9f54ff3e3d7b7f3f7f3abee87e7e7a7e74fe5e7cf5dcecfc7cecdafce4f8efadddf1fddffdfd43d1d7dff3adf7bfe7f7efbf479767cfef6747ef4f5e6f2ecf9fceceefd65e9e3f5f9d3fdddd5fac7d3cdeff3efffb763fdc7e707d7e757ff6ec7b74fee6defce8f765dcd5f5f9c5bdd9d5efdff7e9efd78beff7a7df9fe75fe7a70fdf7fcfff6fcfbfaf6e4d7edf977fddddd7dede3affbd9effff3eeefd3d3ddf7a5dfd767fdefef86d36fcfef2ecffd77dfcdffdfd7d6dddf7f7f7f6adfff2fefff7ef4dffadcff7e5fd9fef5fd3cf4f976fcff73fdfff3f9ed57e5f97ee7ffd765f3f2e5fff6fdcff7ee4ff7a54ddfedffdf6fddd7dfde937fdff7bfdfb5a6dff5ee7fbfee7ffff64d7f7a5dfd7eccfffee4fefefcfd7afdd973fdfdb5fdebf7f5fff267fff7ef7fd
def lowergroupedcDomain : Domain := ⟨12633,18129,lowergroupedcBad⟩
def lowergroupedcBoard : Frame := ⟨24,79,45,-45⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem lowergroupedcVerified : certify lowergroupedcDomain 10 lowergroupedcBoard=true := by decide +kernel

theorem lowergroupedcHard : RowCover 10 38002 5497 (validBits lowergroupedcDomain) :=
  row_certified _ _ _ _ _ (by decide) (by decide) (by unfold PouringTails.Packed.positive; decide) (by decide +kernel) lowergroupedcVerified

end PouringTails.Cascade

namespace PouringTails.Cascade
open PouringTails.Rigid
def lowergroupeddBad : ℕ := 0xc10619214ca73a31e32439268b241ce4c5061860932e90f4ab1c906192543243568c3042922d3249851b71e38648f4c12c5cadcb0f1823932eb171b30c39228f6c1ae1d6ceba64872d30cf8f0bf1e1831aa4efb61cadc3862c32d3269c70b38e5aea8b5c9af1cbcd3869832f73698f4e2983ebafb4e9a63eb8f7a6ac32977f9875e39e12aacb4e9ae3e29b7c6adb2d796ba78e2be3ab8cecefaf5db9b28f8e33bbae9e6ba28b7739eace3e7bf6af6d5a8fab39fdc7aa21b16fffbce1f69a2fb2d71e3abbefde6eeacb12e9ebcfde79a3abee76bbeb3ef9868f25f57abcaefde6fe3c938e0a3abff79b69ea4f92b8facf9a6fb3ffbcc8a3abbe6be69f27e5abcffcf9a69abffbafebbfbbe6bb6df36e922afbffbe6dd7af3accb7effe6fafff3fd9abceacdfefdf7bdbb6cbbfbb679d7ae3ef97ecfeefdefff3bfb245abbbbf7ddfbfbdd93bfcafddff1f3ffb36eaffb36fdffaef6c5aa9defddff1ebafb3ffaffbb77de7efb5e7acafaedff7befbd72e1bfff776fefceb7f78eededd1f7febbff0e623ebffefffaef1f19eadfddbef9ebbd74e6eabb3defff9ff2f7ba88eff3ef9bfff3dffaffbbde9eebef1f3df9badd7efbf7af3f7ecebb7cfbbecefdf3d7daa7dbbe7a7af3cf1d6bbfdebdefffff1cf3abff3be5a7ffbc7dcebfb4fbde9ffcf3d31effd3ef5b7ffbcffcfafb0edb7fffdf79b9ebee7e65bfeebcfaffbfbdfb9edff9f3abaeffe3e77fffffcfbebbf7a79ffdeb9f3eb9efdc9eedb78e3dfaffbff87bdedf7bd3b39efdedeffbb8fb4ebf7ff3ffbfe4e79fba78efdfbeffdf9f7cebd3bf3ffbcf6ef9f9b77efefb6f1ffdefc7fcbbdbf7bff7e79d1bfaffef9ef39f9e7e7f6baf777beffff8f3ffefbdf97f9fb9ff5ffebaf7f7bfeff79d7ffaeffdf6fbbfdb3dffefff7fdbefffecdbfffffdffffbbfdf75fbefbf7ffbeefb7ffbefdffdffeffbbcff7fbefffff7
def lowergroupeddDomain : Domain := ⟨12627,18122,lowergroupeddBad⟩
def lowergroupeddBoard : Frame := ⟨51,70,9,-8⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem lowergroupeddVerified : certify lowergroupeddDomain 10 lowergroupeddBoard=true := by decide +kernel

theorem lowergroupeddHard : RowCover 10 38003 5496 (validBits lowergroupeddDomain) :=
  row_certified _ _ _ _ _ (by decide) (by decide) (by unfold PouringTails.Packed.positive; decide) (by decide +kernel) lowergroupeddVerified

end PouringTails.Cascade

namespace PouringTails.Cascade
open PouringTails.Rigid
def middlegroupedaBad : ℕ := 0x8041001081084011000100820021021080220002010400420421004400040208408408020088000804108108100401100010082102102008022000201042042040100440044020800840802008c00880010050810000118011000200a102000023002200040142440040060004000802848800800c00080010050910010018001800200a122002003000200040142440004060000000802848c00080800000010050918001010000000200a123000202000040040142460004040000800802848c00080800410010050918001010008200200a123001242000000040142460024840000000c02c48800090800000018058910001210000100300a162000202000020060142c40004440000000c02858800088800000018050b10001010000804300a122000202000000c601464400000404000188028c8800000908000210051910000016100000200a3224000028200000401464480000504000009028c8800000a08000012051914000010140000200a3228000020280000401464505000400000008028c8a0a000800000014051910100010000000280a322020002000100450146040400040002008a028c0808040804000110051810100810080802200a3020200020100044405420400000402000c880a840804000800001910150810080010000022202a10201000208000444054204020004000008880e8408000008000011101d0810000010000022203a10200000204040444034204000004080c088802840810000800181110050810200010003022204a102000002000604440942040004040018088802840800080800301110050810005010002822200a102000e060000004401560400080c0000008802ac0800101800004110051810002030000082200a3020004160000044401420400082c0000088802844800101800001110050890002030000023200a50200000600000064014a0400000c480004880290080000188004091001201100083000081220024062000064001020440480c88000c8802040880901800001901040810012030000832020850600200600400240010a0c00400c8880048802141801801800000900042830030030000812400c50200200600000248018a0c00400c8801049802140800801800020920042810010430400852000810200208e08000a4001030c00400c9800148802060800801820002d0004081041003000085a000810208200f00000a4001020c10400e8800148802040c20801800002900440818010070000812108810600200a0000024211020c0040148c00048822041800802808400900040830110050008812000810602200a0010424005020c004094882004880a051800c02800100b00048870018014002812000810e80340a0000024101021c0068048a000488025438048008000009000ca870010010001852000910e00220a40080a0001261c00401488004c0802043800803900008840048870010012000910c00810a00a00a4800221801020c1040448800043822040800808940400860048810018112800810c00910210202a4000221801024c204044880004b84204880080094000092084091081001281081040081224020025020024881020c004004a900049802840802800940000920050890810012800812400a1020021025008420801020c004004a800849802040840810900000820040810810212400818200814250a0024c00020001028ca840049800058812040940800920200a0004081281c0164008100408902902002c880120881020d2040249800040942044a008009200008868408108108134408100908102a020024980020061020c0040049b800408428408058009220408008a08908d0012400c10019010240a0820889020822030c8140049846060800040902880c208c08000c081ac11010010810108810248a20202a1020001060494400488420c080a0c0922800802941802000812c1a812010832008052248202600212a0800220490601c88220c08208439208408200408600008324108308008304080302582302080302082202049242049a42040a80840b20800a20040a00010a92410a10000a10008210248204208290200304284b04004a802052820842920802a0044280041281601a81000a81008aa10242b002030102021042068260068802060824c689008208000e080043881203901002091002823026020022001662010022480406c8802a40820a49900a08800250820600912210810600a102080122482002000142441002048042048822848822848902c00902050812408892010012000b122480122402062040922009022448060848822048920840820a10930440822000832010230248830048830204a242009302008a02040b40848a22040b02848a12810a00440a02040a10218a10008a1004ca94200200200310288a80284204004a822042910052800842800442812202a1001281020e81004a0142062002021902828802860040868832060900870800a20800660802024a900340100288940680102202812201902a08802240850248822254900240800e00880240a1220481121801020089c268890200b0020441028080120408e2048802050903240812c00882064a0200081221841600089204c01a2003022800133888822040860078832240920040c20c04a2024082a00083001c0b41008b00480b02023a12840302848612040264258e4a040b00a44a00dc0a18804a12042a94059a10350ad0208a912c0b31a0ea8028c21023da966642d40446802446b028ca8dac0a89004a89685391035a9116129102c2a32206b022ae012207814646cd60461802c60b068e889ec388b40688138f9b153f89106a0914261a322a7b062ad412224e346650fe0e41e82640b86ac8a9fe1c83c2488532d19143f8b90780910a61e3a287b0720f43221483c6450fe6e41e87c429068c8a9ec1883b0e98d60d19523d8f32721d12ac1e3ee07f8a20e03a25dc3e7d40fe044182704aba7cff83f8088702e0d774f9bf07f0d30e09c3aae1f3fa0fb2a31c43825583e6f49f45473a8745fb07cdaeba8b8a750f0bfa
def middlegroupedaDomain : Domain := ⟨18129,35846,middlegroupedaBad⟩
def middlegroupedaBoard : Frame := ⟨24,79,-18,19⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem middlegroupedaVerified : certify middlegroupedaDomain 10 middlegroupedaBoard=true := by decide +kernel
end PouringTails.Cascade

namespace PouringTails.Cascade
open PouringTails.Rigid
def middlegroupedbBad : ℕ := 0x1c000080210800080211e000800008400840108f00800000420802008478800000021800100423c000000218800080219e000000088400040188f00000080460002088438000080023000180421c000800211800880210e008000008c0804010870800000046800200843820000002b000100429c020000291800080290e000000808c00040d0874000080042000282843a0008000214009014219008000210a08080a10c8800004085800401086c00000204a80020084b20000010a14001004a19000000a10a00080a50c80004800854000812860000a00042a0080094300081000215080004a18080080250e800002108800040028f40000108c00002001c3a000008c200001008a1d00000c250020088210e8000821280400c00087000801094020820004380800084a05801000258800004210a80080212c00000210814004000960000010840a0020084b00000084245001080218000084212280080210c040802109100840008602800108488802000434900008420c00100021a080004218200080218d04000218810004008868200018840c0020804301000884206001800218080804210324880210c00800210818a04000860c0001084081020004386000084280081000298300004290004080290c180002908006040808608000908400302800430400808420018900021820c004210008080210c1860021080800400086883001084800020004b04180084a00001000a1820c004a10400480a10810200a10820024800840810810841001a000420408008420808d0002102804042104a02802108900202108a00140008c08010108c1040a000c20000808c20820540821000000c2104102a821080000821082081d000840008010841048a8004200804484208a01000210800224210c10080210800011210820804000840000890841040204842000040842082010a02100002842104100812108000902108208840808400c08148410c0240042082000a420a21120021800000521843089021880004029882080480c84004201884100034824200200884208001a01210010844210400890290800802214820804900840840050a41800208042802002c5288001004290010012290400080394802804a90820000098a400402c0c410000808520020920620800800439041809021400800021882a804a10e0800005084904020087800000284b08201004a80000014a1c410080a10420000a10a22804a10820040850851000a00840002802842880810042044900142104800802102a0800a108a30042508900400108c10802028c08060008c20c00101c20003000c210601088a1000080821083208c25080004c01084180820284004a20084208801014200a10004210c00080a1081080425082200421080084021284104021084000200094208201084200010084a104110802100208802508228c42108010c001284108220084008200094308011004208010004b1840088025800080031882204431a80000011a84100220894000200884208011804a1001080421040088025080084021087284421281080201284380220095090210084288011005a80c008042d00408c129002000129282204729080110009294000238084008a08084a0017980420040804425002a88021012814221292a00421080920a11294800060084808210896a00003044a40400914a10000092a12020058a10822004f10901002812840000a28848092901c420008100424048080e2110800826130a00403108a200423198100201b8c0000201cc80821008c24000110e60040090c21200018a33002004821192200c21880100a010cc810820084408a10086240821004232c008043138200c22108200002189a2006210c05200010848000300860682010862010018843024010842120800c0218124080210c220862108092820108600903008604821008430808180430a40400421a0000c0318520204218832012318829000218840400b0886108215884202410804208000a8521252085021000080421083b802a10800800250841c803008708020128528a4208142824000c5292120000a901200072d082b000290801601392840081280b400a109886200408014a001080c425202800021012800621282b0002109084123109480a020094802401884b42400014a021200c4a13020010a10129006a10823410a10808090b128404b4a00840000818842025a00042001820c42110a90002100a80062108a34802118800043118c00a02008c00012198c20052004c21200918c21202840a21002058e21082312c3308003292108400a820884000929086200c014442108080842108200a22108214072108230203108000222908400a021c840001210843004010e42000080852100214862100010862908230a03148000803108400a1218a40084210853090080e420802008429800040231c001006318822020318a00080318850021208850004118c4280028804204030c86212030800210231826310832801210a00a81218840820200850844090c62800000042803204872900100012900210263908228012908000c32d8940021282840006090d4200118404a0032808625010882021200904631092a001210808082218948400380848024010c4a00100c14a000280d6a10000420a10001036b10822001b11840092a98840000a8cc42014814e42010b00072130a00a62920a00203148a1007210ae2000219890280290cc2800200cc01440158e21020010e3000300ae21080092831806104f210c2210a21884208a39086010920cc4310d050c4214908026218829284310f48425318801412210c3a4242988610a4810961d25214c4208125084a06d290a62100692842503294a5310803492212c1b4a4298c411b6a14d61ca5210863089a40e6b0e57908431a00d20735a32b4a43189206d039ac3b5a4218c5023691cd62cad318a62101f59e6b06d3988431004fa8735833bca421c800fd039ec1bdac214e5082ec18f70cad634a72801341c7b8656b0ad396009a077de33b5853bc8104d139fc1b4ad294ec0027c9ef74ca5394b72
def middlegroupedbDomain : Domain := ⟨18126,35842,middlegroupedbBad⟩
def middlegroupedbBoard : Frame := ⟨36,77,-1,3⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem middlegroupedbVerified : certify middlegroupedbDomain 10 middlegroupedbBoard=true := by decide +kernel
end PouringTails.Cascade

namespace PouringTails.Cascade
open PouringTails.Rigid
def middlegroupedcBad : ℕ := 0x220002010480028e2100440004020800040c4200880008041000081884011000100821001030080220002010420020e0100440004020840040c0200880008041080081804011001100820001030080230022000401020e0000460044000802040c00008c0088001004091801001800100020081230020030002000401024e0040060004000802048c00800c00080010050918001018001000200a123000202000200040142ce0004040004000802848c0008080009001004091800101000120020081230002020012400401024e0004040024800802048c0049080008001004091800921000100030091230002420002000601224e0004840004400c02058c00080800088018040b180011100010003008163000222000200060102ce0004040004010c02048c000808000803180419180000101010062008323000002420200840106ce00000584040008020c8d00000a0808001004191a00001410100024083230000028202000481064f00000405040008020c8e0000080a08001004191c14001000100020083238280020002000501064e0400040004000a020c8c080008000c011404181810001000180228083030201020102004401060e04020402040088020c0c0800080408111014081800001008103220281030100020002064405028e020004000408880a040c0400080008111014081808001000102220381030000020002044407020e000004000408880e040c000008101811100c081800001020302220081030400020006044401020e080004000c088812040c000008001811102408180010100070222008103000202000e044401020e001404000c088802040c003818000801100458180020300010022008b030004060002104481068e00080c00042088020c0c001058000811100408180020b000102220081130004060002044401022e00080c000408c802140c0000180008019004281800003100101220084030800062003024c00080ec0000c0006048800181c800019000c08110020380000320018102a004070800064043020c00080e80000c8086141800081c010009000c2830000038020012801850680400708000240030a0c00808e80000c9007140800081c000009200e2810000038000412c01850280000708008248030a0c00010e90001c80060408000a1c200029000c0c90000038400052801818280000708000b4003020c10000e80001e8006040820081c000029000c0890400038000052801810388000708000a4013020e00001e80000c8426041800082c000009084c08b0000058100012809810680000b0a10024003020c04009e80200c8006041808082c004109001c08b0000258008012803814680100b080402c003021c00200f80088c8006043a00580c000009040c08f000a018080012801950e81000308000240032a1c00000e80049c8006443800080d000028000c98f000005a000130801810e80000f4800221003021c00000e8000cc30060c2800080d200088600c089040011a000010c098102800023d810021803028c0020cea0808c3006440840088d000088608c099080011a000010c118122800003d8000a4823024c00000ea0400c1086048900080d408009220c081001001a840012c01810280a003d800024803420c00000ea0020c90868408000c0d400108200c081000009a800210c018102900043c800020803020c20008e90000c08860d0940080d300008000c0a12a0001a4000148058102d00003c808028003028ca0108f90808c0186240840080f2000480a8c081488009a400010851811280000348000a21a3020c00000ed1000c02c6040880080d260008098c081008001a4e001081181028140034881028022820c03000e900b0c00c40409020a0c20040800880c120c0098411818801010ac080030823020003020e90040e804a0c04860c0920080c088408000c18125800180108100038302c8800b88a5060082028c90088e80c28c80841c8920089c0084a800888812418078008810009010ec8210b08018a1802020c90420ea0020c18040c09608c0c008c0820880812c908184908100810102c8a0038801828082428c90408e80028c00048c0920890c00848800c90a12c00098800814809210ac8000b88118a00124a0d80080e802a0c022c8c0908480c0c84080849081a0880180808180093182c000838803820812e28c80848e8082cc00a48c0980080c80859880c808920001b8800a900090906c008230809ca881a024c88000e98028c0824048928080c00850910480812000818008a122098102c090034881c28c92220c80000e8002cc8924048900098c1084880248891200829828881204901028800434c11820882020c80008e89220c01040c0810090c02cc08020808102c02180888100c181028480438811828083028c08028e80a28c0116850800880c00c40802a80a10800018808810845014a80010b08110a048a0a8c000a0e883a0c010c050818080c08e4080a280a1800001800c81804101c28008830819828082928c00900e80a22d0184040880284c80c40a820808900040980088950410902801803280902848a120cc8200e88020d09842c0800488c118c0a02084810028818200814049c9028490838881928082028c88218f8082ac8114068800488e0084cc02a8881000801c00c890049010388109388090a0a82020c00302f8c020c01040c080868ce108c88921848980990bc3928192c10913803f978e2013a4831aaf0967ae8dc0be4806a44f12cefc1b808c909c48dea59db8b70919a01991bc4a3bf1ef12b24033a2fa94fee8dea4e58ce6c4f1a8edc1bcc8cb80cc89e251db9378919603b993c5a3b7aff1e32d83b2aecbc7efdfe2ce5b86654d9e8edebfc58eb78cc89b2d1dbcff83996e99913e5abb79ff86b2d8f323ecb47efafe0ce5b06646d9f8ede5fc18cb70cc8da2f1dbcbf9b196e1d91b4da3b79ff0632cc3bebf9347eeafe1ced88fe5ef2f8fdc5fc28cb20ecbff5f9fb83f8199e09c9fbe9f3f70fe0333c8393ffd3e7ee9fc16e782f3fef8fcfdc3fcaccf31e4fde1f9fb87f159bfa9d97bc1f3f78ee2b3fd53
def middlegroupedcDomain : Domain := ⟨18129,35846,middlegroupedcBad⟩
def middlegroupedcBoard : Frame := ⟨24,79,0,1⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem middlegroupedcVerified : certify middlegroupedcDomain 10 middlegroupedcBoard=true := by decide +kernel

theorem middlegroupedcHard : RowCover 10 54491 17718 (validBits middlegroupedcDomain) :=
  row_certified _ _ _ _ _ (by decide) (by decide) (by unfold PouringTails.Packed.positive; decide) (by decide +kernel) middlegroupedcVerified

end PouringTails.Cascade

namespace PouringTails.Cascade
open PouringTails.Rigid
def middlegroupeddBad : ℕ := 0x18000220040080200847c002000020042100423e020000010020080211f200000008210040108f8000020060080200867c000000220040100623e000002011020082210f00002000881006010878002020044082200843c020000022060100421e200000011220080210f00000000a81006010a78000020244080200a43c000002022040103421f0000200100200a0a10f8002000081102405086c0200200408a02028436200001020640100421b000000812220080212d8000004281100401286c00002204088020294360001200205400204a1a0002800102a0200250d00204000815200012868200220141a8000084260001000a2d4000042320000800706a0000230900004022835002030948000220041a8002084a4100300020c40200425208208001062200021291600400092300001084aa0022004b08000084245001000248400004212280080212420000210914004200821000210848a00220041090200842440210002084a00042122200800105240002109300040008292000108688002200614900008624400100220a480006212300082010424002210918006000821202010848c1222004108200084246281000208700004212204080010638000210b00204000a21c00010a480102202410e0000a424018102020860002421200c0a00104300202109006240008218300108480202200410e18008424200100020a60c0042120000800124306002129000040028218300128490012220400c080284248009200200604204212400680010030200210920234000801a03010849200a200402c008084268005000220600404232410280030020020230920815020801000030849040aa0040080020842482074002004020042124122a001002201121092280400080300089084b04022004208004484248201000200400224212410081210020010210920804280801000a1084904022404008024084248221020200430205212430090010020800290920844800821002014869042260060080100a62482012032004108062124000d209002080221092000680480104211084900226024008200885248201240200610014292600082010220800b34b20004010a01040068a49000220e50082032242480000262804120b0312400020214020824838920020010e010602608580200208620a2032243c200001420241208021e000000a12420804032b0000005283104222284900002284288203224248010214204402280212020a00a10220204030911240050801200220848a8202284228403034264010004220422080a322218002300300040709000c00308018042228480020208420c023034240013004200602080a1203288021002200407090284001080300022284a042030942080030242402100a4a0041208421202080025002080423090004021280114222084800222094208233024250030024a1042288021202080025002004403092004001282100222096800203086208013026a4000102621040288225202000221082004603294100201080100222094a00212084318213024b40200824200e02880352260040210220044132b03002010b01102320a48080120a4a088138242404400242404028e021202202221203016603090102211090102a2208580a252885a0a00302424240286524240218021222004321202000c13290100341280100122a84808112284208003364240400a2420040228a212120240710020204030901202038901200221948280120c422800303c260400826620402090332020040230120014039901012030a09010220cc808012084648003026240402804323402080213022042218122004031983202011e0f00232084a082021862680138243414001242024020c021a3a0100210024106230d09100210a01200320868490220843080238242524a00042084260c1212120000210420206030929010010a210003308694818308620800782624a400086200503242212421016210029002030920002a10a014821608480020308430a602a24240200094200722040312220006b10229002070b01202310a01492022a4a082338b420a4020242405100e4a00432020252238026211021020032900420310b010a202085a02023884a0a4021342421000c5202422001212009006212121001032900580312a0908122284a42423a842085022242421202c420072b2002120002062100296800309006003109012a402084a220238842285220342600010d422062a0002320024962300214001309002362308010a30288480132308420960b06424100a4842006220822122024242100230051319020202108030823a884a001235842086021642400080a42006221032120124042100211023b0900020214801181238848100230a421842a0e5340020084202622406292023004214020022330920080210a210010388780042308620800a0662c00210862047024022120010063102200220309112832188010020208498062b0d420c202026240220486200602000312211024310220011030b20881318a01042120a480042b0e42082120242410304b6200612020a120018243500300610329300a02189110220a0848024330c424a0024242420208872125020602120090043328204030329000a131a8410030a28480052bac42180026642511202a6200402223312901207bb012020003c940282298a01202020c5a206234842b80020362640200a4320e03000332211015238060810038d000c02b0803012020c69104334843090028262508220e4219402083313c6349c3318324841b89630a4e10c439a6234c6b0852618432cd230a635842930431866b18731ac20598210c334843b8d611a4e108738a623cc6b18d2608432c5230e6358469b8531862b08621ac224db398c335843b0d61226c1cc638ae23886b083360e632c5730e6358409b07318e2b28621ae605de398c33486330d6112ee1cc618ae23c87b083760e732c72b0e53fa60bb0639c62b58f29ff204d871ce336ac3b4fe9426d1de71ce563ceff4c1364e774c53b4e53fa419f273dd62b4e72dfd
def middlegroupeddDomain : Domain := ⟨18126,35842,middlegroupeddBad⟩
def middlegroupeddBoard : Frame := ⟨36,77,-3,5⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem middlegroupeddVerified : certify middlegroupeddDomain 10 middlegroupeddBoard=true := by decide +kernel

theorem middlegroupeddHard : RowCover 10 54493 17717 (validBits middlegroupeddDomain) :=
  row_certified _ _ _ _ _ (by decide) (by decide) (by unfold PouringTails.Packed.positive; decide) (by decide +kernel) middlegroupeddVerified

end PouringTails.Cascade

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Cascade
private def lowerwindow0Mask : ℕ := 0
private theorem lowerwindow0Cover : RowCover 10 38001 5497 lowerwindow0Mask := empty_row _ _ _
set_option maxRecDepth 20000 in
private theorem lowerwindow0Check0 : inspectThree pool10 17496 38001 lowerwindow0Mask 0 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow0Check1 : inspectThree pool10 17496 38001 lowerwindow0Mask 1536 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow0Check2 : inspectThree pool10 17496 38001 lowerwindow0Mask 3072 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow0Check3 : inspectThree pool10 17496 38001 lowerwindow0Mask 4608 889=true := by decide +kernel
private theorem lowerwindow0Step (C : Covers 10 pool10) (j : ℕ) (bound : j < 5497) : At 10 17496 (38001+3*j) := by
  by_cases h0 : j < 1536
  · exact three_at C lowerwindow0Cover lowerwindow0Check0 (by omega) h0 bound (by omega)
  by_cases h1536 : j < 3072
  · exact three_at C lowerwindow0Cover lowerwindow0Check1 (by omega) h1536 bound (by omega)
  by_cases h3072 : j < 4608
  · exact three_at C lowerwindow0Cover lowerwindow0Check2 (by omega) h3072 bound (by omega)
  exact three_at C lowerwindow0Cover lowerwindow0Check3 (by omega) bound bound (by omega)
private def lowerwindow1Mask : ℕ := (validBits lowergroupedaDomain) ||| (validBits lowergroupedcDomain)
private theorem lowerwindow1Cover : RowCover 10 38002 5497 lowerwindow1Mask := row_union lowergroupedaHard lowergroupedcHard
set_option maxRecDepth 20000 in
private theorem lowerwindow1Check0 : inspectThree pool10 17496 38002 lowerwindow1Mask 0 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow1Check1 : inspectThree pool10 17496 38002 lowerwindow1Mask 1536 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow1Check2 : inspectThree pool10 17496 38002 lowerwindow1Mask 3072 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow1Check3 : inspectThree pool10 17496 38002 lowerwindow1Mask 4608 889=true := by decide +kernel
private theorem lowerwindow1Step (C : Covers 10 pool10) (j : ℕ) (bound : j < 5497) : At 10 17496 (38002+3*j) := by
  by_cases h0 : j < 1536
  · exact three_at C lowerwindow1Cover lowerwindow1Check0 (by omega) h0 bound (by omega)
  by_cases h1536 : j < 3072
  · exact three_at C lowerwindow1Cover lowerwindow1Check1 (by omega) h1536 bound (by omega)
  by_cases h3072 : j < 4608
  · exact three_at C lowerwindow1Cover lowerwindow1Check2 (by omega) h3072 bound (by omega)
  exact three_at C lowerwindow1Cover lowerwindow1Check3 (by omega) bound bound (by omega)
private def lowerwindow2Mask : ℕ := (validBits lowergroupedbDomain) ||| (validBits lowergroupeddDomain)
private theorem lowerwindow2Cover : RowCover 10 38003 5496 lowerwindow2Mask := row_union lowergroupedbHard lowergroupeddHard
set_option maxRecDepth 20000 in
private theorem lowerwindow2Check0 : inspectThree pool10 17496 38003 lowerwindow2Mask 0 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow2Check1 : inspectThree pool10 17496 38003 lowerwindow2Mask 1536 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow2Check2 : inspectThree pool10 17496 38003 lowerwindow2Mask 3072 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem lowerwindow2Check3 : inspectThree pool10 17496 38003 lowerwindow2Mask 4608 888=true := by decide +kernel
private theorem lowerwindow2Step (C : Covers 10 pool10) (j : ℕ) (bound : j < 5496) : At 10 17496 (38003+3*j) := by
  by_cases h0 : j < 1536
  · exact three_at C lowerwindow2Cover lowerwindow2Check0 (by omega) h0 bound (by omega)
  by_cases h1536 : j < 3072
  · exact three_at C lowerwindow2Cover lowerwindow2Check1 (by omega) h1536 bound (by omega)
  by_cases h3072 : j < 4608
  · exact three_at C lowerwindow2Cover lowerwindow2Check2 (by omega) h3072 bound (by omega)
  exact three_at C lowerwindow2Cover lowerwindow2Check3 (by omega) bound bound (by omega)
theorem lowerWindow (C : Covers 10 pool10) (S : ℕ) (lo : 38001 ≤ S) (hi : S ≤ 54490) : At 10 17496 S := by
  let j := (S-38001)/3
  have tri : S=38001+3*j ∨ S=38002+3*j ∨ S=38003+3*j := by dsimp [j];omega
  rcases tri with hh|hh|hh
  · exact hh ▸ lowerwindow0Step C j (by omega)
  · exact hh ▸ lowerwindow1Step C j (by omega)
  · exact hh ▸ lowerwindow2Step C j (by omega)
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed PouringTails.Cascade
private theorem upperwindow0middlegroupeda : RowCover 10 54491 17718 (validBits middlegroupedaDomain) :=
  row_certified _ _ _ _ _ (by decide) (by decide) (by unfold positive; decide) (by decide +kernel) middlegroupedaVerified
private def upperwindow0Mask : ℕ := (validBits middlegroupedaDomain) ||| (validBits middlegroupedcDomain)
private theorem upperwindow0Cover : RowCover 10 54491 17718 upperwindow0Mask := row_union upperwindow0middlegroupeda middlegroupedcHard
set_option maxRecDepth 20000 in
private theorem upperwindow0Check0 : inspectThree pool10 17496 54491 upperwindow0Mask 0 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check1 : inspectThree pool10 17496 54491 upperwindow0Mask 1536 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check2 : inspectThree pool10 17496 54491 upperwindow0Mask 3072 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check3 : inspectThree pool10 17496 54491 upperwindow0Mask 4608 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check4 : inspectThree pool10 17496 54491 upperwindow0Mask 6144 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check5 : inspectThree pool10 17496 54491 upperwindow0Mask 7680 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check6 : inspectThree pool10 17496 54491 upperwindow0Mask 9216 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check7 : inspectThree pool10 17496 54491 upperwindow0Mask 10752 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check8 : inspectThree pool10 17496 54491 upperwindow0Mask 12288 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check9 : inspectThree pool10 17496 54491 upperwindow0Mask 13824 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check10 : inspectThree pool10 17496 54491 upperwindow0Mask 15360 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow0Check11 : inspectThree pool10 17496 54491 upperwindow0Mask 16896 822=true := by decide +kernel
private theorem upperwindow0Step (C : Covers 10 pool10) (j : ℕ) (bound : j < 17718) : At 10 17496 (54491+3*j) := by
  by_cases h0 : j < 1536
  · exact three_at C upperwindow0Cover upperwindow0Check0 (by omega) h0 bound (by omega)
  by_cases h1536 : j < 3072
  · exact three_at C upperwindow0Cover upperwindow0Check1 (by omega) h1536 bound (by omega)
  by_cases h3072 : j < 4608
  · exact three_at C upperwindow0Cover upperwindow0Check2 (by omega) h3072 bound (by omega)
  by_cases h4608 : j < 6144
  · exact three_at C upperwindow0Cover upperwindow0Check3 (by omega) h4608 bound (by omega)
  by_cases h6144 : j < 7680
  · exact three_at C upperwindow0Cover upperwindow0Check4 (by omega) h6144 bound (by omega)
  by_cases h7680 : j < 9216
  · exact three_at C upperwindow0Cover upperwindow0Check5 (by omega) h7680 bound (by omega)
  by_cases h9216 : j < 10752
  · exact three_at C upperwindow0Cover upperwindow0Check6 (by omega) h9216 bound (by omega)
  by_cases h10752 : j < 12288
  · exact three_at C upperwindow0Cover upperwindow0Check7 (by omega) h10752 bound (by omega)
  by_cases h12288 : j < 13824
  · exact three_at C upperwindow0Cover upperwindow0Check8 (by omega) h12288 bound (by omega)
  by_cases h13824 : j < 15360
  · exact three_at C upperwindow0Cover upperwindow0Check9 (by omega) h13824 bound (by omega)
  by_cases h15360 : j < 16896
  · exact three_at C upperwindow0Cover upperwindow0Check10 (by omega) h15360 bound (by omega)
  exact three_at C upperwindow0Cover upperwindow0Check11 (by omega) bound bound (by omega)
private theorem upperwindow2middlegroupedb : RowCover 10 54493 17717 (validBits middlegroupedbDomain) :=
  row_certified _ _ _ _ _ (by decide) (by decide) (by unfold positive; decide) (by decide +kernel) middlegroupedbVerified
private def upperwindow2Mask : ℕ := (validBits middlegroupedbDomain) ||| (validBits middlegroupeddDomain)
private theorem upperwindow2Cover : RowCover 10 54493 17717 upperwindow2Mask := row_union upperwindow2middlegroupedb middlegroupeddHard
set_option maxRecDepth 20000 in
private theorem upperwindow2Check0 : inspectThree pool10 17496 54493 upperwindow2Mask 0 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check1 : inspectThree pool10 17496 54493 upperwindow2Mask 1536 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check2 : inspectThree pool10 17496 54493 upperwindow2Mask 3072 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check3 : inspectThree pool10 17496 54493 upperwindow2Mask 4608 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check4 : inspectThree pool10 17496 54493 upperwindow2Mask 6144 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check5 : inspectThree pool10 17496 54493 upperwindow2Mask 7680 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check6 : inspectThree pool10 17496 54493 upperwindow2Mask 9216 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check7 : inspectThree pool10 17496 54493 upperwindow2Mask 10752 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check8 : inspectThree pool10 17496 54493 upperwindow2Mask 12288 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check9 : inspectThree pool10 17496 54493 upperwindow2Mask 13824 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check10 : inspectThree pool10 17496 54493 upperwindow2Mask 15360 1536=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem upperwindow2Check11 : inspectThree pool10 17496 54493 upperwindow2Mask 16896 821=true := by decide +kernel
private theorem upperwindow2Step (C : Covers 10 pool10) (j : ℕ) (bound : j < 17717) : At 10 17496 (54493+3*j) := by
  by_cases h0 : j < 1536
  · exact three_at C upperwindow2Cover upperwindow2Check0 (by omega) h0 bound (by omega)
  by_cases h1536 : j < 3072
  · exact three_at C upperwindow2Cover upperwindow2Check1 (by omega) h1536 bound (by omega)
  by_cases h3072 : j < 4608
  · exact three_at C upperwindow2Cover upperwindow2Check2 (by omega) h3072 bound (by omega)
  by_cases h4608 : j < 6144
  · exact three_at C upperwindow2Cover upperwindow2Check3 (by omega) h4608 bound (by omega)
  by_cases h6144 : j < 7680
  · exact three_at C upperwindow2Cover upperwindow2Check4 (by omega) h6144 bound (by omega)
  by_cases h7680 : j < 9216
  · exact three_at C upperwindow2Cover upperwindow2Check5 (by omega) h7680 bound (by omega)
  by_cases h9216 : j < 10752
  · exact three_at C upperwindow2Cover upperwindow2Check6 (by omega) h9216 bound (by omega)
  by_cases h10752 : j < 12288
  · exact three_at C upperwindow2Cover upperwindow2Check7 (by omega) h10752 bound (by omega)
  by_cases h12288 : j < 13824
  · exact three_at C upperwindow2Cover upperwindow2Check8 (by omega) h12288 bound (by omega)
  by_cases h13824 : j < 15360
  · exact three_at C upperwindow2Cover upperwindow2Check9 (by omega) h13824 bound (by omega)
  by_cases h15360 : j < 16896
  · exact three_at C upperwindow2Cover upperwindow2Check10 (by omega) h15360 bound (by omega)
  exact three_at C upperwindow2Cover upperwindow2Check11 (by omega) bound bound (by omega)
theorem upperWindow (C : Covers 10 pool10) (S : ℕ) (lo : 54491 ≤ S) (hi : S ≤ 107643) : At 10 17496 S := by
  let j := (S-54491)/3
  have tri : S=54491+3*j ∨ S=54492+3*j ∨ S=54493+3*j := by dsimp [j];omega
  rcases tri with hh|hh|hh
  · exact hh ▸ upperwindow0Step C j (by omega)
  · intro ih
    have p : 17496 < 18164+j := by omega
    have small : 18164+j < S := by omega
    have hard := hard_multiple (k:=3) (by omega) (ih _ small p)
    rw [show S=3*(18164+j) by omega]
    exact hard
  · exact hh ▸ upperwindow2Step C j (by omega)
end PouringTails.FiniteRoute

namespace PouringTails.FiniteRoute
open OMA.S_oeis_a383586 PouringTails.Packed

theorem source_of_masks (c7 : Covers 7 m7) (c8 : Covers 8 m8)
    (c9 : Covers 9 m9) (c10 : Covers 10 m10) : OMA.R_oeis_a383586_R1_H2_R1.H2 := by
  have q10 : Covers 10 pool10 := c10
  have q9 : Covers 9 pool9 := covers_union _ _ _ c9 (weaken_covers q10)
  have q8 : Covers 8 pool8 := covers_union _ _ _ c8 (weaken_covers q9)
  have q7 : Covers 7 pool7 := covers_union _ _ _ c7 (weaken_covers q8)
  have ten (S : ℕ) : 17496<S → ¬diameterAtMost S 10 := by
    induction S using Nat.strong_induction_on with
    | h S ih =>
      intro lo
      by_cases low : S ≤ 38000
      · exact band10 q10 S lo low ih
      by_cases middle : S ≤ 54490
      · exact lowerWindow q10 S (by omega) middle ih
      by_cases upper : S ≤ 107643
      · exact upperWindow q10 S (by omega) upper ih
      · exact Rigid.ten_above_107643 S (by omega)
  have nine := lower 9 6880 17496 pool9 ten band9 q9
  have eight := lower 8 2876 6880 pool8 nine band8 q8
  have seven := lower 7 1180 2876 pool7 eight band7 q7
  intro S
  exact ⟨fun h D => seven S h D.1,fun h D => eight S h D.1,fun h D => nine S h D.1,fun h D => ten S h D.1⟩
end PouringTails.FiniteRoute

theorem OMA.solution : OMA.R_oeis_a383586_R1_H2_R1.H2 :=
  PouringTails.FiniteRoute.source_of_masks PouringTails.FiniteRoute.actual7 PouringTails.FiniteRoute.actual8
    PouringTails.FiniteRoute.actual9 PouringTails.FiniteRoute.actual10
