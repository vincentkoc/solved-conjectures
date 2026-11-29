import HosoyaWindowDuplicateBudget
import HosoyaWindowDivisorTest
import HosoyaWindowExponentDeterminant

/-! Almost all sites in sublinear windows are jointly multiplicatively
independent. The discarded sites are determined by integer divisibility. -/
namespace Arxiv.«2211.10788».WindowRank
open Finset WindowValuations HosoyaPowerIsolation
noncomputable section
open scoped Classical

def core (T : Finset Site) := T \ exceptional T WindowValuations.val

theorem core_by_divisibility (T : Finset Site) {u : Site} :
    u∈core T ↔ u∈T ∧ ¬ (WindowValuations.val u)^2∣∏ v∈T,WindowValuations.val v := by
  simp only [core,mem_sdiff]
  apply and_congr_right
  intro hu
  exact not_congr (exceptional_iff_square_dvd T _ (fun v _ => (positive_value v).ne') hu)

theorem core_defect {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) :
    n*(T.card-(core T).card)≤32*(H+1)*(H+10) := by
  have eq := card_sdiff_add_card_eq_card (show exceptional T WindowValuations.val⊆T from filter_subset ..)
  have c : T.card-(core T).card=(exceptional T WindowValuations.val).card := by dsimp [core];omega
  rw [c];exact exceptional_budget T sub

theorem core_independent {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) (e : Site → ℤ) :
    (∏ u∈core T,siteUnit u^e u)=1 ↔ ∀ u∈core T,e u=0 := by
  let G := core T
  have subG : G⊆T := sdiff_subset
  have dom (u : Site) (hu : u∈G) : HasDominantPrime G WindowValuations.val u := by
    have ok := (mem_sdiff.mp hu).2
    have more : HasDominantPrime T WindowValuations.val u := by
      by_contra nd;exact ok (mem_filter.mpr ⟨subG hu,nd⟩)
    obtain ⟨p,pp,strict⟩ := more
    refine ⟨p,pp,lt_of_le_of_lt ?_ strict⟩
    exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ subG) (by intros;omega)
  obtain ⟨D,nz,_,rows⟩ := window_determinant_of_dominance G (subG.trans sub) dom
  constructor
  · intro eq u hu
    have dv := rows e 0 1 (by simpa [G] using eq) u hu
    exact (mul_eq_zero.mp (zero_dvd_iff.mp dv)).resolve_left nz
  · intro eq
    exact prod_eq_one (fun u hu => by rw [eq u hu,zpow_zero])

/-- At relative width at most 1/(16R), up to the explicit endpoint shift,
at most one site in R is lost from the full two-diagonal window. -/
theorem full_core_fraction {n H R : ℕ} (room : 16*R*(H+10)≤n) :
    R*((sites n H).card-(core (sites n H)).card)≤(sites n H).card := by
  let d := (sites n H).card-(core (sites n H)).card
  have h := core_defect (sites n H) (Subset.rfl : sites n H⊆sites n H)
  change n*d≤_ at h
  have left := Nat.mul_le_mul_right d room
  change R*d≤(sites n H).card
  conv_rhs => rw [sites_card]
  have product : (16*(H+10))*(R*d)≤(16*(H+10))*(2*(H+1)) := by nlinarith only [left,h]
  exact Nat.le_of_mul_le_mul_left product (by positivity)

#print axioms core_by_divisibility
#print axioms core_defect
#print axioms core_independent
#print axioms full_core_fraction
end
end Arxiv.«2211.10788».WindowRank
