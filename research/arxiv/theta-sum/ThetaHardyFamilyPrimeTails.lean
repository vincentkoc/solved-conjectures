import ThetaHardyFamilyRisk

/-! Class-normalized prime tail bounds for the maximum over a finite family, simultaneously at all positive thresholds. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyFamilyPrimeTails
open ThetaPrimeDensity ThetaDyadicLaw ThetaNaturalPrimeMeans ThetaHardyFamilyLaw ThetaHardyFamilyRisk ThetaHardyEndpointPowerSaving

def fraction (q r : ℕ) (f : ℕ → ℝ) (t : ℝ) (X : ℕ) :=
  (((primeSet (fun n => n%q=r) X).filter (fun p => t≤f p)).card:ℝ)/(primeSet (fun n => n%q=r) X).card

lemma count {f : ℕ → ℝ} (hf : ∀ p,0≤f p) {t : ℝ} (ht : 0<t) (q r X : ℕ) :
    fraction q r f t X≤progressionMean q r (fun p => f p^3) X/t^3 := by
  let P := primeSet (fun n => n%q=r) X
  let Q := P.filter (fun p => t≤f p)
  have S : (Q.card:ℝ)*t^3≤∑ p∈P,f p^3 := by
    rw [←nsmul_eq_mul,←sum_const]
    exact (sum_le_sum (fun p hp => pow_le_pow_left₀ ht.le (mem_filter.mp hp).2 3)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => pow_nonneg (hf p) _))
  rw [le_div_iff₀ (pow_pos ht 3)]
  change (Q.card:ℝ)/P.card*t^3≤(∑ p∈P,f p^3)/P.card
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right S (Nat.cast_nonneg _)

lemma compare (q r : ℕ) {f : ℕ → ℝ} (hf : ∀ p,0≤f p) {X : ℕ} (hx : 2≤X) :
    progressionMean q r f X≤(X.primeCounting:ℝ)/(primeSet (fun n => n%q=r) X).card*primeMean f X := by
  let P := primeSet (fun n => n%q=r) X
  have sub : P⊆Nat.primesLE X := by
    intro p hp
    simp only [P,primeSet,mem_filter] at hp
    exact hp.1
  have pp : (0:ℝ)<X.primeCounting := by
    apply Nat.cast_pos.mpr
    rw [←Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2,Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩⟩
  change (∑ p∈P,f p)/(P.card:ℝ)≤(X.primeCounting:ℝ)/P.card*((∑ p∈Nat.primesLE X,f p)/X.primeCounting)
  apply (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => hf p)) (Nat.cast_nonneg _)).trans_eq
  by_cases e : (P.card:ℝ)=0
  · simp [e]
  · field_simp

theorem uniform {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) (hAP : ProgressionMangoldt) :
    ∃ C : ℝ,0<C ∧ ∀ (n : ℕ) (K : Fin n → ℕ) (d : Fin n → ℝ), (∀ i,0<K i) → (∀ i,0<d i) →
      ∀ q r : ℕ,0<q → r<q → r.Coprime q → ∀ ε : ℝ,0<ε →
        let Z := maximum K d (fun i => weight b (K i) (d i))
        ∀ᶠ X : ℕ in atTop,∀ t : ℝ,0<t → fraction q r Z t X≤(q.totient*C+ε)/t^3 := by
  obtain ⟨C,cp,H⟩ := moments hb h hAP
  refine ⟨C,cp,?_⟩
  intro n K d hk hd q r hq hr hu ε he
  let Z := maximum K d (fun i => weight b (K i) (d i))
  obtain ⟨v,_,vc,L⟩ := H n K d hk hd
  have qt : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have R := (class_prime_density hAP hq hu hr).inv₀ (one_div_pos.mpr qt).ne'
  simp only [inv_div,div_one] at R
  have T := R.mul L
  have lt : (q.totient:ℝ)*v<q.totient*C+ε :=
    (mul_le_mul_of_nonneg_left vc qt.le).trans_lt (lt_add_of_pos_right _ he)
  filter_upwards [eventually_ge_atTop 2,T.eventually_lt_const lt] with X hX hx
  intro t ht
  apply (count (f:=Z) (fun p => norm_nonneg _) ht q r X).trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le 3)
  exact (compare q r (fun p => pow_nonneg (norm_nonneg _) 3) hX).trans hx.le

#print axioms count
#print axioms uniform
end Arxiv.«2501.03234».ThetaHardyFamilyPrimeTails
