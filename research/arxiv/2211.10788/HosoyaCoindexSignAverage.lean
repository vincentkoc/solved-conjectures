import HosoyaCoindexSignSwitch

/-! The two quadratic tests retain one half or one quarter of each odd-level statistic. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open Finset OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def doubleGate (joint present obstructed : Bool) := present && !(joint && obstructed)

private theorem positive_half {m : ℕ} [NeZero (signLevel m)] (away : ¬5∣m) (w : Motion m → ℝ) :
    let W := fun M : Motion (signLevel m) => w (M.reduce (dvd_signLevel m))
    2*(∑ M, if signProduct (five_dvd_signLevel m) (eleven_dvd_signLevel m) M=1 then W M else 0)=
      ∑ M, W M := by
  intro W
  let s := signProduct (five_dvd_signLevel m) (eleven_dvd_signLevel m)
  obtain ⟨E,h⟩ := sign_switch away
  let pos := fun M => if s M=1 then W M else 0
  let neg := fun M => if s M=1 then 0 else W M
  have flip (M : Motion (signLevel m)) : pos (E M)=neg M := by
    have wo : W (E M)=W M := congrArg w (h M).1
    have so : s (E M)= -s M := (h M).2
    rcases signProduct_cases (five_dvd_signLevel m) (eleven_dvd_signLevel m) M with one|minus
    · change s M=1 at one
      simp [pos,neg,so,one]
    · change s M= -1 at minus
      simp [pos,neg,so,wo,minus]
  have equal : (∑ M,pos M)=∑ M,neg M := by
    rw [←Equiv.sum_comp E pos]
    exact sum_congr rfl fun M _ => flip M
  have both (M : Motion (signLevel m)) : pos M+neg M=W M := by
    by_cases h : s M=1 <;> simp [pos,neg,h]
  change 2*(∑ M,pos M)=∑ M,W M
  rw [two_mul,←sum_add_distrib]
  calc
    _ = (∑ M, pos M)+(∑ M,neg M) := by rw [←equal,sum_add_distrib]
    _ = _ := by rw [←sum_add_distrib];exact sum_congr rfl fun M _ => both M

theorem double_gate_average {m : ℕ} [NeZero (signLevel m)] (away : ¬5∣m)
    (joint : Bool) (w : Motion m → ℝ) :
    let W := fun M : Motion (signLevel m) => w (M.reduce (dvd_signLevel m))
    uniform (Motion (signLevel m) × ℤˣ) (fun q =>
      if doubleGate joint (decide (q.2=1))
        (decide (q.2=1 ∧ signProduct (five_dvd_signLevel m) (eleven_dvd_signLevel m) q.1≠1))
      then W q.1 else 0) = uniform (Motion (signLevel m)) W / (if joint then 4 else 2) := by
  intro W
  let s := signProduct (five_dvd_signLevel m) (eleven_dvd_signLevel m)
  have row (M : Motion (signLevel m)) :
      (∑ a : ℤˣ, if doubleGate joint (decide (a=1)) (decide (a=1 ∧ s M≠1)) then W M else 0)=
        if joint=true ∧ s M≠1 then 0 else W M := by
    have units : (univ : Finset ℤˣ)={1,-1} := by
      ext a;simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using Int.units_eq_one_or a
    rw [units,sum_insert (by decide : (1:ℤˣ)∉({-1}:Finset ℤˣ)),sum_singleton]
    by_cases h : s M=1 <;> cases joint <;> simp [doubleGate,h]
  have two : Fintype.card ℤˣ=2 := by decide
  change (∑ q : Motion (signLevel m) × ℤˣ,
    if doubleGate joint (decide (q.2=1)) (decide (q.2=1 ∧ s q.1≠1)) then W q.1 else 0)/
      (Fintype.card (Motion (signLevel m) × ℤˣ):ℝ)=
      ((∑ M,W M)/(Fintype.card (Motion (signLevel m)):ℝ))/(if joint then 4 else 2)
  rw [Fintype.card_prod,two,Nat.cast_mul,Nat.cast_ofNat,Fintype.sum_prod_type]
  change (∑ M, ∑ a : ℤˣ, if doubleGate joint (decide (a=1)) (decide (a=1 ∧ s M≠1)) then W M else 0)/_=_
  simp_rw [row]
  cases joint with
  | false => simp;ring
  | true =>
    simp only [true_and,if_true,ite_not]
    have half := positive_half away w
    change 2*(∑ M, if s M=1 then W M else 0)=∑ M,W M at half
    rw [←half]
    ring

#print axioms double_gate_average
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
