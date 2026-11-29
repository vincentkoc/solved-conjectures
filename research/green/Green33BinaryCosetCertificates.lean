import Mathlib

/-! Integer certificates for the two coset populations in the even-order
defect-one problem. The fifth-dilation count has one residue at each bit
pattern and is otherwise only required to be a nonnegative integer. -/
namespace Green33EvenOrderDefect

structure ColorWeight where
  offset : ℤ
  mean : ℤ
  left : ℤ
  right : ℤ
  energy : ℤ
  deriving DecidableEq

structure Weights where
  rare : ColorWeight
  other : ColorWeight
  pair : ℤ
  crossL : ℤ
  crossR : ℤ
  deriving DecidableEq

def table : ℕ → ℕ → Weights
  | 1, 3 => ⟨⟨0, 8, 0, 0, 14⟩, ⟨-12, 63, -66, -66, 15⟩, 144, 6, 6⟩
  | 1, 5 => ⟨⟨0, 35, -28, 0, 7⟩, ⟨-32, 39, -18, 44, 7⟩, 6, 0, -14⟩
  | 1, 9 => ⟨⟨30, -22, 27, 2, 8⟩, ⟨44, -6, 0, -44, 8⟩, -102, 27, 46⟩
  | 1, 11 => ⟨⟨0, 7, 0, 0, 2⟩, ⟨0, 9, 0, 0, 2⟩, 0, 0, -3⟩
  | 1, 15 => ⟨⟨0, 60, 0, 0, 30⟩, ⟨14, 29, 22, -116, 17⟩, -150, 30, 90⟩
  | 1, 17 => ⟨⟨0, 704, 0, -132, 153⟩, ⟨-880, 1033, 0, 0, 153⟩, -78, -92, -201⟩
  | 1, 21 => ⟨⟨0, 3, 0, -6, 1⟩, ⟨8, 2, 0, -16, 1⟩, 0, 0, 4⟩
  | 1, 23 => ⟨⟨0, 5, 0, 0, 1⟩, ⟨-6, 7, 2, 2, 1⟩, 0, -2, -2⟩
  | 1, 27 => ⟨⟨0, 3, 0, 24, 3⟩, ⟨-12, 12, 8, 12, 3⟩, 0, -5, 3⟩
  | 1, 29 => ⟨⟨5, 0, 88, 15, 5⟩, ⟨0, 10, 104, 0, 5⟩, -102, -16, 15⟩
  | 3, 3 => ⟨⟨0, 0, -7, 0, 25⟩, ⟨84, 47, 0, 0, 25⟩, 0, 32, 0⟩
  | 3, 5 => ⟨⟨0, 123, 0, 0, 37⟩, ⟨-200, 237, 0, 0, 37⟩, 0, -12, 0⟩
  | 3, 9 => ⟨⟨0, 25, 0, 0, 5⟩, ⟨0, 4, 0, 0, 2⟩, 0, 0, 0⟩
  | 3, 11 => ⟨⟨0, 5, 0, 0, 5⟩, ⟨44, 9, 0, 0, 5⟩, 0, -21, 0⟩
  | 3, 15 => ⟨⟨90, 0, 0, 0, 16⟩, ⟨-54, 45, 0, 0, 9⟩, 0, 18, 0⟩
  | 3, 17 => ⟨⟨4, 11, 0, 0, 3⟩, ⟨-18, 21, 18, 0, 3⟩, 0, -12, 0⟩
  | 3, 21 => ⟨⟨0, 2, 0, 0, 1⟩, ⟨8, 2, -14, 0, 1⟩, 0, 3, 0⟩
  | 3, 23 => ⟨⟨0, 1, 0, 0, 1⟩, ⟨0, 5, -4, 0, 1⟩, 0, 0, 0⟩
  | 3, 27 => ⟨⟨0, 3, 0, 0, 1⟩, ⟨4, -3, 14, 0, 1⟩, 0, 0, 0⟩
  | 3, 29 => ⟨⟨0, 25, 0, 0, 5⟩, ⟨0, 4, 0, 0, 2⟩, 0, 0, 0⟩
  | 3, 33 => ⟨⟨0, 0, 0, 0, 4⟩, ⟨0, 16, 0, 0, 4⟩, 0, 3, 0⟩
  | 3, 35 => ⟨⟨0, 11, 0, 0, 8⟩, ⟨0, 35, 0, 0, 8⟩, 0, -3, 0⟩
  | 3, 39 => ⟨⟨0, 9, 0, 0, 3⟩, ⟨-16, 19, 0, 0, 3⟩, 0, 0, 0⟩
  | 3, 41 => ⟨⟨0, 5, 0, 0, 2⟩, ⟨0, 9, 0, 0, 2⟩, 0, -3, 0⟩
  | 3, 45 => ⟨⟨-12, 15, 12, 0, 3⟩, ⟨48, -7, -22, 0, 3⟩, 0, 0, 0⟩
  | 3, 47 => ⟨⟨0, 2, 0, 0, 1⟩, ⟨0, 5, -6, 0, 1⟩, 0, 0, 0⟩
  | 3, 51 => ⟨⟨0, 0, 0, 0, 4⟩, ⟨0, 9, -18, 0, 3⟩, 0, 12, 0⟩
  | 3, 53 => ⟨⟨0, 4, 0, 0, 1⟩, ⟨-6, 7, -4, 0, 1⟩, 0, 0, 0⟩
  | 3, 57 => ⟨⟨0, 0, 0, 0, 3⟩, ⟨8, 2, 8, 0, 3⟩, 0, 6, 0⟩
  | 3, 59 => ⟨⟨0, 9, 0, 0, 3⟩, ⟨-16, 19, 0, 0, 3⟩, 0, 0, 0⟩
  | _, _ => ⟨⟨0,0,0,0,1⟩,⟨0,0,0,0,1⟩,0,0,0⟩

def fixedCount (u:Fin 2):ℕ:=1+2*u.val
def weights (u:Fin 2) (j:Fin 60):Weights:=table (fixedCount u) (if u=0 then j.val%30 else j.val)
def use (j:Fin 60):Bool:=decide (j.val%2=1 ∧ j.val%3≠1)
def quotientCard (u:Fin 2):ℕ:=if u=0 then 2 else 4
def rareBias (u:Fin 2) (j:Fin 60):ℤ:=if u=0 then 1 else if j.val%4=1 then 3 else -3
def bias (u:Fin 2) (j:Fin 60) (c:Fin 2):ℤ:=
  if c=0 then rareBias u j else if u=0 then -1 else if j.val%4=1 then -1 else 1
def rightBit (u y:Fin 2):ℤ:=if u=0 then (y.val:ℤ) else 0
def level (j:Fin 60):ℕ:=2*j.val%3
def predicted (u:Fin 2) (j:Fin 60) (c x y:Fin 2):ℤ:=
  let k:ℤ:=j.val
  let a:ℤ:=level j
  (2*k*(k^2+2)+2*bias u j c-2*(k+fixedCount u-2)*(a+3*x.val)+
    (if u=0 then a+3*y.val else 0))%5

def color (w:Weights) (c:Fin 2):ColorWeight:=if c=0 then w.rare else w.other
def base (w:Weights) (c:Fin 2) (x y:ℤ):ℤ:=
  (color w c).offset+(color w c).left*x+(color w c).right*y+w.pair*x*y
def slope (w:Weights) (c:Fin 2) (x y:ℤ):ℤ:=(color w c).mean+w.crossL*x+w.crossR*y

def expectedGap (u:Fin 2) (j:Fin 60):ℤ:=
  let w:=weights u j
  let T:ℤ:=quotientCard u
  let p:ℤ:=2-(level j:ℤ)
  let t:ℤ:=if u=0 then 1 else 0
  let cost (a:ColorWeight):ℤ:=9*(a.offset+2*a.mean-6*a.energy)+3*p*(a.left+t*a.right)
  cost w.rare+(T-1)*cost w.other+T*(w.pair*t*p^2+6*p*(w.crossL+t*w.crossR))

set_option maxRecDepth 10000 in
private theorem bounded_weights : ∀ (u:Fin 2) (j:Fin 60) (c x y:Fin 2),
    let w:=weights u j
    let a:ℤ:=x.val
    let b:=rightBit u y
    1≤(color w c).energy ∧ (color w c).energy≤153 ∧
    slope w c a b≤9*(color w c).energy ∧ base w c a b≤144 := by decide

set_option maxRecDepth 20000 in
private theorem small_counts : ∀ (u:Fin 2) (j:Fin 60) (c x y:Fin 2) (n:Fin 20), use j=true →
    (n.val:ℤ)%5=predicted u j c x y →
    let w:=weights u j
    base w c x.val (rightBit u y)+slope w c x.val (rightBit u y)*n.val≤(color w c).energy*(n.val:ℤ)^2 := by decide

theorem integer_margins : ∀ (u:Fin 2) (j:Fin 60), use j=true →
    9*(quotientCard u:ℤ)≤expectedGap u j := by decide

theorem integer_cost (u:Fin 2) (j:Fin 60) (c x y:Fin 2) (n:ℕ) (valid:use j=true) :
    let w:=weights u j
    let b:=rightBit u y
    base w c x.val b+slope w c x.val b*n≤(color w c).energy*(n:ℤ)^2+
      (if (n:ℤ)%5=predicted u j c x y then 0 else 32768) := by
  dsimp only
  let w:=weights u j
  let a:ℤ:=x.val
  let b:=rightBit u y
  let E:ℤ:=(color w c).energy
  obtain ⟨ep,em,ls,lb⟩:=bounded_weights u j c x y
  change slope w c a b≤9*E at ls
  change base w c a b≤144 at lb
  change 1≤E at ep
  change E≤153 at em
  have nn:0≤(n:ℤ):=by positivity
  have up:=mul_le_mul_of_nonneg_right ls nn
  change base w c a b+slope w c a b*n≤E*(n:ℤ)^2+_
  by_cases little:n<20
  · by_cases rem:(n:ℤ)%5=predicted u j c x y
    · rw [if_pos rem,add_zero];exact small_counts u j c x y ⟨n,little⟩ valid rem
    · rw [if_neg rem]
      have h:(n:ℤ)≤19:=by omega
      have top:=mul_le_mul_of_nonneg_right em nn
      nlinarith only [up,lb,h,top,mul_nonneg (show 0≤E by omega) (sq_nonneg (n:ℤ))]
  · have h:20≤(n:ℤ):=by omega
    have large:144≤(n:ℤ)^2-9*n:=by nlinarith only [h,mul_nonneg (sub_nonneg.mpr h) nn]
    have bound:=mul_le_mul_of_nonneg_right ep (show 0≤(n:ℤ)^2-9*n by omega)
    split_ifs <;> nlinarith only [large,bound,up,lb]

#print axioms integer_margins
#print axioms integer_cost
end Green33EvenOrderDefect
