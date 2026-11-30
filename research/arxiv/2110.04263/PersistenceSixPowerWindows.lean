import FormalConjectures.Arxiv.«2110.04263».MultiplicativePersistence
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Digits.Lemmas

/-! Powers of six in decimal digit products. -/
namespace Arxiv.«2110.04263».WordSieve

theorem six_period (t n : ℕ) : 1 ≡ 6^n [MOD 5^(t+1)] ↔ 5^t ∣ n := by
  by_cases hn : n=0
  · simp [hn,Nat.ModEq]
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pos : 1 < 6^n := Nat.one_lt_pow hn (by decide)
  have val := padicValNat.pow_sub_pow (p:=5) (x:=6) (y:=1) (by decide) (by decide)
    (by decide) (by decide) hn
  simp only [one_pow,show 6-1=5 by decide,padicValNat_self] at val
  rw [Nat.modEq_iff_dvd' pos.le,padicValNat_dvd_iff_le (by omega),padicValNat_dvd_iff_le hn,val]
  omega

/-- Multiplying by any integer prime to five preserves all the distinct residues in a period. -/
theorem six_inj (t a : ℕ) (ha : Nat.Coprime 5 a) :
    Function.Injective (fun j : Fin (5^t) => a*6^(j:ℕ) % 5^(t+1)) := by
  suffices ordered : ∀ i j : Fin (5^t), i≤j →
      a*6^(i:ℕ) % 5^(t+1)=a*6^(j:ℕ) % 5^(t+1) → i=j by
    intro i j h
    rcases le_total i j with le|le
    · exact ordered i j le h
    · exact (ordered j i le h.symm).symm
  intro i j le eq
  have cancel := Nat.ModEq.cancel_left_of_coprime (ha.pow_left (t+1)) eq
  have h : 6^(i:ℕ)*1 ≡ 6^(i:ℕ)*6^((j:ℕ)-(i:ℕ)) [MOD 5^(t+1)] := by
    rw [mul_one,←pow_add,Nat.add_sub_of_le le]
    exact cancel
  have cop : Nat.Coprime (5^(t+1)) (6^(i:ℕ)) :=
    ((show Nat.Coprime 5 6 by decide).pow_left _).pow_right _
  have dvd := (six_period _ _).mp (Nat.ModEq.cancel_left_of_coprime cop h)
  have lt : (j:ℕ)-(i:ℕ)<5^t := (Nat.sub_le _ _).trans_lt j.isLt
  apply Fin.ext
  by_contra ne
  have pos : 0<(j:ℕ)-(i:ℕ) := by change (i:ℕ)≤(j:ℕ) at le;omega
  exact lt.not_ge (Nat.le_of_dvd pos dvd)

#print axioms Arxiv.«2110.04263».WordSieve.six_period
#print axioms Arxiv.«2110.04263».WordSieve.six_inj
end Arxiv.«2110.04263».WordSieve

/-! Counting nonzero digits in a fixed decimal window of the original digit product. -/
namespace Arxiv.«2110.04263».WordSieve
open Finset

/-- A fixed-width decimal word with every digit nonzero, viewed as an integer. -/
def nonzeroWords : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => ((nonzeroWords k) ×ˢ Icc 1 9).image (fun p => p.2+10*p.1)

theorem nonzeroWords_card (k : ℕ) : (nonzeroWords k).card ≤ 9^k := by
  induction k with
  | zero => simp [nonzeroWords]
  | succ k h =>
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Nat.card_Icc]
    simpa [pow_succ] using Nat.mul_le_mul_right 9 h

theorem digit_bound {n i : ℕ} (large : 10^i ≤ n) (safe : digitProduct n≠0) :
    n/10^i % 10 ≠ 0 := by
  have hn : n≠0 := (lt_of_lt_of_le (by positivity : 0<10^i) large).ne'
  have eq : digitProduct n=(Nat.digits 10 n).prod := by cases n <;> simp_all [digitProduct]
  have idx := (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr large
  have mem : n/10^i%10 ∈ Nat.digits 10 n := by
    rw [←Nat.getD_digits _ _ (by decide : 2≤10),List.getD_eq_getElem?_getD,List.getElem?_eq_getElem idx]
    exact List.getElem_mem ..
  exact fun h => safe (eq.trans (List.prod_eq_zero (h ▸ mem)))

theorem word_member (k n : ℕ) (safe : ∀ i<k, n/10^i%10≠0) : n%10^k ∈ nonzeroWords k := by
  induction k generalizing n with
  | zero => simp [nonzeroWords,Nat.mod_one]
  | succ k ih =>
    have low := safe 0 (by omega)
    simp only [pow_zero,Nat.div_one] at low
    have high : ∀ i<k,(n/10)/10^i%10≠0 := by
      intro i hi
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact safe (i+1) (by omega)
    refine Finset.mem_image.mpr ⟨((n/10)%10^k,n%10),Finset.mem_product.mpr
      ⟨ih _ high,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩
    simp only
    rw [pow_succ',Nat.mod_mul]

/-- A nonzero digit product forces each decimal window of sufficient width into the small alphabet. -/
theorem window_member (n low k : ℕ) (hl : 10^(low+k) ≤ n) (safe : digitProduct n≠0) :
    (n/10^low)%10^k ∈ nonzeroWords k := by
  apply word_member
  intro i hi
  rw [Nat.div_div_eq_div_mul,←pow_add]
  exact digit_bound ((Nat.pow_le_pow_right (by decide : 0<10) (by omega)).trans hl) safe

#print axioms Arxiv.«2110.04263».WordSieve.nonzeroWords_card
#print axioms Arxiv.«2110.04263».WordSieve.digit_bound
#print axioms Arxiv.«2110.04263».WordSieve.word_member
#print axioms Arxiv.«2110.04263».WordSieve.window_member
end Arxiv.«2110.04263».WordSieve

/-! A counting bound for distinct multiples of a modulus lying in allowed decimal windows. -/
namespace Arxiv.«2110.04263».WordSieve
open Finset

theorem sparse_windows {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℕ) (w : Finset ℕ)
    (H Q : ℕ) (hp : 0<H) (inj : Set.InjOn v s) (dvd : ∀ i∈s, Q ∣ v i)
    (allowed : ∀ i∈s, v i / H ∈ w) : s.card ≤ w.card*(H/Q+2) := by
  let bucket (z : ℕ) := z/H*H
  let code (i : ι) := (v i/H,v i/Q-bucket (v i)/Q)
  have lower (z : ℕ) : bucket z/Q ≤ z/Q := Nat.div_le_div_right (Nat.div_mul_le_self z H)
  have upper (z : ℕ) : z/Q-bucket z/Q < H/Q+2 := by
    have less := Nat.mod_lt z hp
    have eq := Nat.mod_add_div z H
    have step : z ≤ bucket z+H := by dsimp [bucket];nlinarith only [less,eq]
    have up := Nat.div_le_div_right (c:=Q) step
    have carry := Nat.add_div_le_div_add_div_add_one (bucket z) H Q
    have b : z/Q ≤ (H/Q+1)+bucket z/Q := by
      simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using up.trans carry
    exact Nat.lt_succ_of_le ((Nat.sub_le_iff_le_add).mpr b)
  calc s.card ≤ (w ×ˢ range (H/Q+2)).card := by
         apply card_le_card_of_injOn code
         · intro i hi
           exact mem_product.mpr ⟨allowed i hi,mem_range.mpr (upper _)⟩
         · intro i hi j hj eq
           have first := congrArg Prod.fst eq
           have second := congrArg Prod.snd eq
           change v i/H=v j/H at first
           change v i/Q-bucket (v i)/Q=v j/Q-bucket (v j)/Q at second
           have same : bucket (v i)=bucket (v j) := by simp only [bucket,first]
           have ll := lower (v i)
           have lr := lower (v j)
           rw [same] at ll second
           have quotient : v i/Q=v j/Q := by omega
           apply inj hi hj
           simpa only [Nat.div_mul_cancel (dvd i hi),Nat.div_mul_cancel (dvd j hj)]
             using congrArg (fun n => n*Q) quotient
       _ = _ := by simp

#print axioms Arxiv.«2110.04263».WordSieve.sparse_windows
end Arxiv.«2110.04263».WordSieve

/-! A uniform upper bound for the first digit product on a complete six-power orbit. -/
namespace Arxiv.«2110.04263».WordSieve
open Finset

def orbitExceptions (m a : ℕ) : Finset (Fin (5^(2*m))) :=
  univ.filter fun j => digitProduct (a*6^(j:ℕ)) ≠ 0

/-- Uniformly in the starting multiplier, few elements of the orbit avoid a zero in their
decimal expansion. The multiplier has enough factors of two and enough decimal digits. -/
theorem orbit_exception_bound (m a : ℕ) (cop : Nat.Coprime 5 a)
    (two : 2^(2*m+1) ∣ a) (large : 10^(2*m+1) ≤ a) :
    (orbitExceptions m a).card ≤ 9^m * (10^(m+1)/2^(2*m+1)+2) := by
  let v (j : Fin (5^(2*m))) := a*6^(j:ℕ) % 10^(2*m+1)
  have inj : Function.Injective v := by
    intro i j h
    apply six_inj (2*m) a cop
    have dv := pow_dvd_pow_of_dvd (by decide : (5:ℕ) ∣ 10) (2*m+1)
    exact (Nat.mod_mod_of_dvd _ dv).symm.trans
      ((congrArg (fun z => z % 5^(2*m+1)) h).trans (Nat.mod_mod_of_dvd _ dv))
  have dvd (j) : 2^(2*m+1) ∣ v j :=
    (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : (2:ℕ)∣10) _)).mpr (dvd_mul_of_dvd_left two _)
  have each (j) (hj : j∈orbitExceptions m a) : v j / 10^(m+1) ∈ nonzeroWords m := by
    have factor : 2*m+1=m+1+m := by omega
    have enough : 10^(m+1+m) ≤ a*6^(j:ℕ) := by
      rw [←factor]
      exact large.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have h := window_member _ (m+1) m enough (mem_filter.mp hj).2
    simpa only [v,factor,pow_add (10:ℕ) (m+1) m,Nat.mod_mul_right_div_self] using h
  exact (sparse_windows _ v _ _ _ (by positivity) inj.injOn (fun j _ => dvd j) each).trans
    (Nat.mul_le_mul_right _ (nonzeroWords_card m))

#print axioms Arxiv.«2110.04263».WordSieve.orbit_exception_bound
end Arxiv.«2110.04263».WordSieve
