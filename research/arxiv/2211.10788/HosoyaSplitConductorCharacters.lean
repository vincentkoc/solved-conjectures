import HosoyaSplitSignedFieldWeights

/-! The dyadic short order controls the character at eleven in the finite field-degree sum. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset OddHosoyaAction
open scoped Classical
noncomputable section

def pTwo : Nat.Primes := ⟨2,by decide⟩
def pFive : Nat.Primes := ⟨5,by decide⟩
def pEleven : Nat.Primes := ⟨11,by decide⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

def remaining (a b c : I) : Finset I := ((univ.erase a).erase b).erase c

theorem prod_three (a b c : I) (ba : b≠a) (ca : c≠a) (cb : c≠b) (w : I → ℝ) :
    ∏ l,w l=w a*w b*w c*∏ l∈remaining a b c,w l := by
  have bmem : b∈univ.erase a := mem_erase.mpr ⟨ba,mem_univ _⟩
  have cmem : c∈(univ.erase a).erase b := mem_erase.mpr ⟨cb,mem_erase.mpr ⟨ca,mem_univ _⟩⟩
  rw [←mul_prod_erase univ w (mem_univ a),←mul_prod_erase _ w bmem,←mul_prod_erase _ w cmem]
  unfold remaining
  ring

theorem remaining_ne {a b c l : I} (h : l∈remaining a b c) : l≠a ∧ l≠b ∧ l≠c := by
  have H := mem_erase.mp h
  have G := mem_erase.mp H.2
  exact ⟨(mem_erase.mp G.2).1,G.1,H.1⟩

def conductorWeight {k : ℕ} (p : ℕ) (s : State k) :=
  (if 0<longExp s then 2 else 1)*weight p s

def twoWeight {k : ℕ} (evenShort : Bool) (s : State k) : ℝ :=
  if evenShort then (if 0<shortExp s then (if 2≤longExp s then 2 else 1)*weight 2 s else 0)
  else if shortExp s=0 then weight 2 s else 0

def sector {k : ℕ} (a b c : I) (q : I → ℕ) (evenShort : Bool) (l : I) (s : State k) : ℝ :=
  if l=a then twoWeight evenShort s
  else if l=b then conductorWeight 5 s
  else if l=c ∧ evenShort then conductorWeight 11 s
  else weight (q l) s

private theorem small_of_odd {k : ℕ} {s : State k} (h : shortExp s=0) : longExp s<2 := by
  rcases s with _|⟨t,b⟩
  · change 0 < 2
    decide
  · cases b
    · simp [shortExp] at h
    · simp [shortExp] at h
      change t.val+1<2
      omega

theorem prime_power_level (S : Finset Nat.Primes) (e : S → ℕ) (l : S) (r : ℕ) :
    prime S l^r∣encoded S e ↔ r≤e l := by
  rw [l.val.property.pow_dvd_iff_le_factorization (encoded_pos S e).ne',factorization_at]

theorem sector_product (S : Finset Nat.Primes) (h2 : pTwo∈S) (h5 : pFive∈S) (h11 : pEleven∈S)
    {k : ℕ} (f : S → State k) :
    let a : S := ⟨pTwo,h2⟩
    let b : S := ⟨pFive,h5⟩
    let c : S := ⟨pEleven,h11⟩
    let n := encoded S (fun l => longExp (f l))
    let i := encoded S (fun l => shortExp (f l))
    (correction n i:ℝ)*(∏ l,weight (prime S l) (f l)) =
      (∏ l,sector a b c (prime S) false l (f l))+(∏ l,sector a b c (prime S) true l (f l)) := by
  let a : S := ⟨pTwo,h2⟩
  let b : S := ⟨pFive,h5⟩
  let c : S := ⟨pEleven,h11⟩
  let n := encoded S (fun l => longExp (f l))
  let i := encoded S (fun l => shortExp (f l))
  have ba : b≠a := fun h => (by decide : (5:ℕ)≠2) (congrArg (prime S) h)
  have ca : c≠a := fun h => (by decide : (11:ℕ)≠2) (congrArg (prime S) h)
  have cb : c≠b := fun h => (by decide : (11:ℕ)≠5) (congrArg (prime S) h)
  let raw := fun l => weight (prime S l) (f l)
  have tail (v : Bool) : (∏ l∈remaining a b c,sector a b c (prime S) v l (f l))=∏ l∈remaining a b c,raw l := by
    apply prod_congr rfl
    intro l hl
    obtain ⟨x,y,z⟩ := remaining_ne hl
    simp [sector,x,y,z,raw]
  have two : 4∣n ↔ 2≤longExp (f a) := prime_power_level S _ a 2
  have short : Even i ↔ 0<shortExp (f a) := by
    rw [even_iff_two_dvd]
    simpa only [pow_one,prime,a,b,c,pTwo,pFive,pEleven,n,i,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using prime_power_level S (fun l => shortExp (f l)) a 1
  have five : 5∣n ↔ 0<longExp (f b) := by simpa only [pow_one,prime,a,b,c,pTwo,pFive,pEleven,n,i,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using prime_power_level S (fun l => longExp (f l)) b 1
  have eleven : 11∣n ↔ 0<longExp (f c) := by simpa only [pow_one,prime,a,b,c,pTwo,pFive,pEleven,n,i,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using prime_power_level S (fun l => longExp (f l)) c 1
  change (correction n i:ℝ)*(∏ l,raw l)=_+_
  rw [prod_three a b c ba ca cb raw,
    prod_three a b c ba ca cb (fun l => sector a b c (prime S) false l (f l)),
    prod_three a b c ba ca cb (fun l => sector a b c (prime S) true l (f l)),tail,tail]
  have qc : prime S c=11 := rfl
  change (correction n i:ℝ)*(weight 2 (f a)*weight 5 (f b)*weight 11 (f c)*_)=_
  simp only [sector,if_true,if_false,eq_self,ba,ca,cb,Bool.false_eq_true,and_false,and_true,qc,
    twoWeight,conductorWeight,correction,two,short,five,eleven]
  by_cases h : shortExp (f a)=0
  · have ha := small_of_odd h
    simp only [h,Nat.lt_irrefl,if_true,if_false,false_and,not_le.mpr ha]
    split_ifs <;> push_cast <;> ring
  · have hp := Nat.pos_of_ne_zero h
    simp only [h,hp,if_true,if_false,true_and]
    split_ifs <;> push_cast <;> ring

#print axioms prime_power_level
#print axioms sector_product
end
end Arxiv.«2211.10788».HosoyaSplitDensity
