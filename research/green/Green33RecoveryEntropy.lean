import Green33RecoveryProbe
import Green33RecoveryCount
/-! A finite entropy estimate for dense families of local tests. -/
open Finset
open scoped BigOperators
namespace Green33LiftRecovery
variable {V C G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Counting all assignments close to their predictions. The same decoder
applies to every assignment in P. -/
theorem log_code (P : Finset (V → G)) (S : Finset V) (D : (V → G) → V → G)
    (loc : ∀ f g, (∀ a∈S,f a=g a) → D f=D g) {t : ℝ}
    (near : ∀ f∈P,(weight (f-D f) : ℝ)≤t) (nonempty : P.Nonempty) {z : ℝ} (pos : 0<z) (unit : z≤1) :
    Real.log P.card ≤ S.card*Real.log (Fintype.card G) + t*(-Real.log z) +
      Fintype.card V*Real.log (1+((Fintype.card G : ℝ)-1)*z) := by
  classical
  let n := P.sup fun f => weight (f-D f)
  have max (f : V → G) (hf : f∈P) : weight (f-D f)≤n := le_sup (f:=fun f => weight (f-D f)) hf
  obtain ⟨f,hf,hm⟩ := exists_mem_eq_sup P nonempty (fun f => weight (f-D f))
  have nt : (n : ℝ)≤t := by change ((P.sup (fun f => weight (f-D f)) : ℕ) : ℝ) ≤ t; rw [hm]; exact near _ hf
  have h := code_count P S D loc n max pos unit
  have cnt : (0:ℝ)<P.card := by exact_mod_cast card_pos.mpr nonempty
  have unitG : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α:=G)
  have base : 0<1+((Fintype.card G : ℝ)-1)*z := by positivity
  have lh := Real.log_le_log (mul_pos cnt (pow_pos pos _)) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at lh
  have corr := mul_le_mul_of_nonneg_right nt (neg_nonneg.mpr (Real.log_nonpos pos.le unit))
  linarith

def incident (R : Finset C) (E : C → Finset V) (a : V) := R.filter fun c => a∈E c

def clash (R : Finset C) (E : C → Finset V) (a : V) (c : C) :=
  ((incident R E a).filter fun d => ¬Disjoint ((E c).erase a) ((E d).erase a)).card

omit [Fintype V] in
theorem observed (R : Finset C) (E : C → Finset V) (a : V) (S : Finset V) :
    seenRows (incident R E a) (fun c => (E c).erase a) S=(available R E S a).card := by
  simp [seenRows,incident,available,filter_filter]

theorem total_error (P : Finset (V → G)) (R : Finset C) (E : C → Finset V) (b : C → G)
    (A S : Finset V) (r e : ℕ) (width : ∀ c∈R,(E c).card≤r)
    (viol : ∀ f∈P,(R.filter fun c => ∑ a ∈ E c,f a≠b c).card ≤ e)
    (L : ℝ) (pos : 0<L) (f : V → G) (hf : f∈P) :
    (weight (f-decode R E b S f) : ℝ) ≤ (Aᶜ.card : ℝ)+
      (A.filter fun a => ((available R E S a).card : ℝ)<L).card+2*(e : ℝ)*r/L := by
  classical
  let miss := A.filter fun a => L ≤ ((available R E S a).card : ℝ) ∧ decode R E b S f a≠f a
  have natbound := decoding_error_bound R A S E b f r ⌈L⌉₊ width
  simp_rw [Nat.ceil_le] at natbound
  have cap : (miss.card : ℝ)*⌈L⌉₊ ≤ 2*(e:ℝ)*r := by
    exact_mod_cast natbound.trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 (viol f hf)))
  have mcap : (miss.card : ℝ) ≤ 2*(e:ℝ)*r/L := (le_div_iff₀ pos).mpr
    ((mul_le_mul_of_nonneg_left (Nat.le_ceil L) (Nat.cast_nonneg _)).trans cap)
  have sub : (univ.filter fun a => (f-decode R E b S f) a ≠ 0) ⊆
      (Aᶜ ∪ (A.filter fun a => ((available R E S a).card : ℝ)<L)) ∪ miss := by
    intro a ha
    by_cases ia : a∈A
    · by_cases small : ((available R E S a).card : ℝ)<L
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ia,small⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨ia,le_of_not_gt small,Ne.symm (sub_ne_zero.mp (mem_filter.mp ha).2)⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_compl.mpr ia))
  have sum := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have cast : (weight (f-decode R E b S f) : ℝ) ≤ (Aᶜ.card : ℝ)+
      (A.filter fun a => ((available R E S a).card : ℝ)<L).card+miss.card := by exact_mod_cast sum
  linarith
/-- An explicit upper bound for the logarithm of the number of approximate
solutions. The overlap term counts intersecting recovery sets at a single label. -/
theorem finite_entropy (Q : Type*) [Fintype Q] [DecidableEq Q] [Zero Q]
    (P : Finset (V → G)) (R : Finset C) (E : C → Finset V) (b : C → G)
    (A : Finset V) (r e : ℕ) (width : ∀ c∈R,(E c).card=r+1)
    (viol : ∀ f∈P,(R.filter fun c => ∑ a ∈ E c,f a≠b c).card ≤ e)
    (L : ℝ) (pos : 0<L) (degree : ∀ a∈A, 2*L ≤ (incident R E a).card*(1/(Fintype.card Q : ℝ))^r)
    (nonempty : P.Nonempty) {z : ℝ} (zp : 0<z) (zu : z≤1) :
    Real.log P.card ≤
      (Fintype.card V/(Fintype.card Q : ℝ) + (∑ a ∈ A, ∑ c ∈ incident R E a, (clash R E a c : ℝ))/L^2)*
        (Real.log (Fintype.card G)-Real.log z) +
      ((Aᶜ.card : ℝ)+2*(e : ℝ)*(r+1)/L)*(-Real.log z) +
      Fintype.card V*Real.log (1+((Fintype.card G : ℝ)-1)*z) := by
  classical
  have sz (a : V) (_ : a∈A) (c : C) (hc : c∈incident R E a) : ((E c).erase a).card=r := by
    obtain ⟨hc,ha⟩ := mem_filter.mp hc
    rw [card_erase_of_mem ha,width c hc]; omega
  obtain ⟨S,budget⟩ := exists_sample Q A (incident R E) (fun a c => (E c).erase a) r sz L pos degree
  simp_rw [observed] at budget
  let m := (A.filter fun a => ((available R E S a).card : ℝ)<L).card
  let B : ℝ := Fintype.card V/(Fintype.card Q : ℝ)+(∑ a ∈ A,∑ c ∈ incident R E a,(clash R E a c : ℝ))/L^2
  change (S.card : ℝ)+m ≤ B at budget
  have one : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α:=G)
  have h := log_code P S (decode R E b S) (fun f g h => funext (decode_eq _ _ _ _ h))
    (fun f hf => total_error P R E b A S (r+1) e (fun c hc => (width c hc).le) viol L pos f hf) nonempty zp zu
  have cs : (S.card : ℝ) ≤ B := (le_add_of_nonneg_right (Nat.cast_nonneg m)).trans budget
  have cm : (m:ℝ) ≤ B := (le_add_of_nonneg_left (Nat.cast_nonneg S.card)).trans budget
  have hs := mul_le_mul_of_nonneg_right cs (Real.log_nonneg one)
  have hm := mul_le_mul_of_nonneg_right cm (neg_nonneg.mpr (Real.log_nonpos zp.le zu))
  change _ ≤ B*(Real.log (Fintype.card G)-Real.log z)+_+_
  change _ ≤ _ + ((Aᶜ.card : ℝ)+m+_) * _ + _ at h
  push_cast at h
  linarith only [h,hs,hm]
#print axioms finite_entropy
#print axioms log_code
#print axioms total_error
end Green33LiftRecovery
