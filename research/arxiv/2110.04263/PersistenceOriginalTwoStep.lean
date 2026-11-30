import PersistenceBlockDensity

/-! Relating the count of original decimal integers to the surviving eight-digit alphabet. -/
namespace Arxiv.«2110.04263».WordSieve
open Finset

def oddAlphabet : Finset ℕ := {1,3,5,7,9}

theorem zero_of_ten {n : ℕ} (h : 10 ∣ n) : digitProduct n=0 := by
  cases n with
  | zero => rfl
  | succ n =>
    change (Nat.digits 10 (n+1)).prod=0
    rw [Nat.digits_def' (by decide) (by omega),List.prod_cons,Nat.mod_eq_zero_of_dvd h,zero_mul]

theorem alphabet_cases {n : ℕ} (hn : n≠0) (safe : digitProduct (digitProduct n)≠0) :
    (∀ d ∈ Nat.digits 10 n,d∈alphabet) ∨ (∀ d ∈ Nat.digits 10 n,d∈oddAlphabet) := by
  have eq : digitProduct n = (Nat.digits 10 n).prod := by cases n <;> simp_all [digitProduct]
  have nz : 0 ∉ Nat.digits 10 n := fun hz => safe (by rw [eq,List.prod_eq_zero hz];rfl)
  by_cases h5 : 5∈Nat.digits 10 n
  · right
    intro d hd
    have less := Nat.digits_lt_base (by decide : 1<10) hd
    have nodvd : ¬2 ∣ d := by
      intro hd2
      have ten : 2*5 ∣ (Nat.digits 10 n).prod :=
        (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd
          (hd2.trans (List.dvd_prod hd)) (List.dvd_prod h5)
      exact safe (zero_of_ten (eq ▸ ten))
    interval_cases d <;> simp_all [oddAlphabet]
  · left
    intro d hd
    have less := Nat.digits_lt_base (by decide : 1<10) hd
    interval_cases d <;> simp_all [alphabet]

def digitsOf {A : Finset ℕ} {k : ℕ} (w : Fin k → A) := List.ofFn (fun i => (w i : ℕ))
def represented {A : Finset ℕ} {k : ℕ} (w : Fin k → A) := Nat.ofDigits 10 (digitsOf w)

theorem encode {A : Finset ℕ} {ds : List ℕ} {k : ℕ} (size : ds.length=k)
    (all : ∀ d ∈ ds,d∈A) : ∃ w : Fin k → A, digitsOf w=ds := by
  subst k
  exact ⟨fun i => ⟨ds[i.val],all _ (List.getElem_mem ..)⟩,List.ofFn_getElem⟩

/-- Original (k+1)-digit inputs with a nonzero value after two iterations. -/
def originalExceptions (k : ℕ) : Finset ℕ :=
  (Ico (10^k) (10^(k+1))).filter fun n => (digitProduct^[2]) n≠0

theorem original_count (k : ℕ) :
    (originalExceptions k).card ≤ countWords (k+1) 1+5^(k+1) := by
  classical
  let S := (univ : Finset (Word (k+1))).filter fun w => digitProduct (value w)≠0
  let R := (univ : Finset (Fin (k+1) → oddAlphabet))
  have sub : originalExceptions k ⊆ S.image represented ∪ R.image represented := by
    intro n hn
    obtain ⟨hh,hs⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hh
    have ne : n≠0 := (lt_of_lt_of_le (by positivity : 0<10^k) lo).ne'
    have size : (Nat.digits 10 n).length=k+1 := by
      have upper := (Nat.digits_length_le_iff (by decide : 1<10) n).mpr hi
      have lower := (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr lo
      omega
    have safe : digitProduct (digitProduct n)≠0 := hs
    rcases alphabet_cases ne safe with A|A
    · obtain ⟨w,hw⟩ := encode size A
      apply mem_union_left
      refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · have eq : value w=digitProduct n := by
          rw [show digitProduct n=(Nat.digits 10 n).prod by cases n <;> simp_all [digitProduct],
            ←hw,digitsOf,Fin.prod_ofFn]
          rfl
        rwa [eq]
      · exact (congrArg (Nat.ofDigits 10) hw).trans (Nat.ofDigits_digits ..)
    · obtain ⟨w,hw⟩ := encode size A
      exact mem_union_right _ (mem_image.mpr ⟨w,mem_univ _,(congrArg (Nat.ofDigits 10) hw).trans (Nat.ofDigits_digits ..)⟩)
  have one : S.card=countWords (k+1) 1 := by
    simp only [S,Finset.card_eq_sum_ones,Finset.sum_filter,countWords,one_mul]
  have odd : R.card=5^(k+1) := by
    have hoa : Fintype.card (↥oddAlphabet)=5 := by decide
    simp only [R,card_univ,Fintype.card_fun,Fintype.card_fin,hoa]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans_eq (congrArg₂ (·+·) one odd)))

#print axioms Arxiv.«2110.04263».WordSieve.zero_of_ten
#print axioms Arxiv.«2110.04263».WordSieve.alphabet_cases
#print axioms Arxiv.«2110.04263».WordSieve.encode
#print axioms Arxiv.«2110.04263».WordSieve.original_count
end Arxiv.«2110.04263».WordSieve

/-! The exact complement gives the count of first hits of zero at the second digit product. -/
namespace Arxiv.«2110.04263».WordSieve
open Finset

def nonzeroFirst (k : ℕ) : Finset ℕ :=
  (Ico (10^k) (10^(k+1))).filter fun n => digitProduct n ≠ 0

def secondHits (k : ℕ) : Finset ℕ := (nonzeroFirst k).filter fun n => (digitProduct^[2]) n=0

theorem nonzeroFirst_card (k : ℕ) : (nonzeroFirst k).card=9^(k+1) := by
  let A := Icc 1 9
  let allWords := (univ : Finset (Fin (k+1) → A))
  have digit_props (w : Fin (k+1) → A) (d : ℕ) (hd : d∈digitsOf w) : 1≤d ∧ d≤9 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
    exact mem_Icc.mp (w i).property
  have roundtrip (w : Fin (k+1) → A) : Nat.digits 10 (represented w)=digitsOf w :=
    Nat.digits_ofDigits _ (by decide) _ (fun d hd => (digit_props w d hd).2.trans_lt (by decide))
      (fun ne => Nat.ne_of_gt (digit_props w _ (List.getLast_mem ne)).1)
  have inj : Function.Injective (@represented A (k+1)) := by
    intro v w e
    have h := congrArg (Nat.digits 10) e
    rw [roundtrip,roundtrip] at h
    apply funext
    intro i
    apply Subtype.ext
    exact congrFun (List.ofFn_injective h) i
  have image_eq : nonzeroFirst k = allWords.image represented := by
    ext n
    constructor
    · intro hn
      obtain ⟨hr,safe⟩ := mem_filter.mp hn
      have r := mem_Ico.mp hr
      have ne : n≠0 := (lt_of_lt_of_le (by positivity : 0<10^k) r.1).ne'
      have len : (Nat.digits 10 n).length=k+1 := by
        have lo := (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr r.1
        have hi := (Nat.digits_length_le_iff (by decide : 1<10) n).mpr r.2
        omega
      have eq : digitProduct n=(Nat.digits 10 n).prod := by cases n <;> simp_all [digitProduct]
      have allowed (d) (hd : d∈Nat.digits 10 n) : d∈A := by
        have lt := Nat.digits_lt_base (by decide : 1<10) hd
        have nz : d≠0 := fun h => safe (eq.trans (List.prod_eq_zero (h ▸ hd)))
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨w,hw⟩ := encode len allowed
      exact mem_image.mpr ⟨w,mem_univ _,(congrArg (Nat.ofDigits 10) hw).trans (Nat.ofDigits_digits ..)⟩
    · intro hn
      obtain ⟨w,_,rfl⟩ := mem_image.mp hn
      have len : (Nat.digits 10 (represented w)).length=k+1 := by rw [roundtrip];simp [digitsOf]
      have lo := (Nat.lt_digits_length_iff (by decide : 1<10) (represented w)).mp (show k<_ by omega)
      have hi := (Nat.digits_length_le_iff (by decide : 1<10) (represented w)).mp len.le
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,?_⟩
      have ne : represented w≠0 := (lt_of_lt_of_le (by positivity : 0<10^k) lo).ne'
      have eq : digitProduct (represented w)=(Nat.digits 10 (represented w)).prod := by
        generalize represented w=z at ne ⊢
        cases z <;> simp_all [digitProduct]
      rw [eq,roundtrip]
      exact fun hz => by have h := (digit_props w 0 (List.prod_eq_zero_iff.mp hz)).1;omega
  rw [image_eq,card_image_of_injective _ inj]
  have ac : Fintype.card (↥A)=9 := by decide
  simp only [allWords,card_univ,Fintype.card_fun,Fintype.card_fin,ac]

theorem first_hit_partition (k : ℕ) :
    (secondHits k).card+(originalExceptions k).card=9^(k+1) := by
  have split : (nonzeroFirst k).filter (fun n => ¬(digitProduct^[2]) n=0) = originalExceptions k := by
    ext n
    simp only [nonzeroFirst,originalExceptions,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,h2⟩
      exact ⟨⟨h,fun h1 => h2 (by change digitProduct (digitProduct n)=0;rw [h1];rfl)⟩,h2⟩
  rw [←split,secondHits,Finset.card_filter_add_card_filter_not,nonzeroFirst_card]

#print axioms Arxiv.«2110.04263».WordSieve.nonzeroFirst_card
#print axioms Arxiv.«2110.04263».WordSieve.first_hit_partition
end Arxiv.«2110.04263».WordSieve

/-! A counting theorem and finite bound for the canonical two-step digit-product iterate. -/
noncomputable section
namespace Arxiv.«2110.04263».WordSieve
open Filter Finset

/-- Explicit bound with a freely chosen width parameter m, on the original decimal inputs. -/
theorem original_finite (m k : ℕ) :
    ((originalExceptions k).card:ℝ)/8^(k+1) ≤
    (5/8:ℝ)^(k+1)+5*(9/10:ℝ)^m+2*(9/25:ℝ)^m+missedFraction m^((k+1)/width m) := by
  have h : ((originalExceptions k).card:ℝ) ≤ countWords (k+1) 1 + (5:ℝ)^(k+1) := by
    exact_mod_cast original_count k
  have up := div_le_div_of_nonneg_right h (show 0≤(8:ℝ)^(k+1) by positivity)
  rw [add_div,←div_pow] at up
  have a := finite_fraction m (k+1) 1 (by decide)
  linarith only [up,a,orbitFraction_bound m]

/-- Among d-digit inputs, only o(8^d) have a nonzero second digit product. -/
theorem original_two_step :
    Tendsto (fun k => ((originalExceptions k).card:ℝ)/8^(k+1)) atTop (nhds 0) := by
  have shift := tendsto_add_atTop_nat 1
  have w := (word_fraction_zero (fun _ => 1) (fun _ => by decide)).comp shift
  have odd := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤5/8) (by norm_num)).comp shift
  apply squeeze_zero (fun k => by positivity) (fun k => ?_) (by simpa using w.add odd)
  have c : ((originalExceptions k).card:ℝ) ≤ countWords (k+1) 1 + (5:ℝ)^(k+1) := by
    exact_mod_cast original_count k
  simpa only [Function.comp_apply,add_div,div_pow] using
    div_le_div_of_nonneg_right c (show 0≤(8:ℝ)^(k+1) by positivity)

/-- The error in the explicit main term for first hits at step two, on the 8^d scale. -/
theorem second_hit_error :
    Tendsto (fun k => ((9:ℝ)^(k+1)-(secondHits k).card)/8^(k+1)) atTop (nhds 0) := by
  convert original_two_step using 1
  funext k
  have h : ((secondHits k).card:ℝ)+(originalExceptions k).card=(9:ℝ)^(k+1) := by
    exact_mod_cast first_hit_partition k
  rw [←h]
  ring

/-- Integers violating the literal eleven-step predicate from the pinned conjecture. -/
def elevenExceptions (k : ℕ) : Finset ℕ :=
  (Ico (10^k) (10^(k+1))).filter fun n => ∀ j ∈ range 12, 10 ≤ (digitProduct^[j]) n

theorem eleven_mem_iff (k n : ℕ) : n∈elevenExceptions k ↔
    n∈Ico (10^k) (10^(k+1)) ∧ ¬∃ j≤11, (digitProduct^[j]) n<10 := by
  simp only [elevenExceptions,mem_filter,mem_range,not_exists,not_and,not_lt]
  simp only [show ∀ j : ℕ, j<12 ↔ j≤11 from fun _ => by omega]

theorem eleven_subset (k : ℕ) : elevenExceptions k ⊆ originalExceptions k := by
  intro n hn
  obtain ⟨hr,h⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hr,(Nat.lt_of_lt_of_le (by decide : 0<10) (h 2 (by decide))).ne'⟩

theorem eleven_exception_count :
    Tendsto (fun k => ((elevenExceptions k).card:ℝ)/8^(k+1)) atTop (nhds 0) := by
  apply squeeze_zero (fun k => by positivity) (fun k => ?_) original_two_step
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (eleven_subset k))) (by positivity)

#check (@Arxiv.«2110.04263».multiplicative_persistence_conjecture :
    ∀ n : ℕ, ∃ k ≤ 11, (digitProduct^[k]) n < 10)
#print axioms Arxiv.«2110.04263».WordSieve.original_finite
#print axioms Arxiv.«2110.04263».WordSieve.original_two_step
#print axioms Arxiv.«2110.04263».WordSieve.second_hit_error
#print axioms Arxiv.«2110.04263».WordSieve.eleven_mem_iff
#print axioms Arxiv.«2110.04263».WordSieve.eleven_subset
#print axioms Arxiv.«2110.04263».WordSieve.eleven_exception_count
end Arxiv.«2110.04263».WordSieve
end
