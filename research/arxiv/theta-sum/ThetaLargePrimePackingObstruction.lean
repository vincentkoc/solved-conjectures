import ThetaFixedOrderConductorPacking
import ThetaThreePrimePacking

/-! Each bounded modulus can carry at most one distinct prime above the square root. -/
open Finset
namespace Arxiv.«2501.03234».ThetaLargePrimePackingObstruction
open ThetaFixedOrderConductorPacking (fits)

lemma divides_one {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (d : p∣s.lcm id) : ∃ a∈s,p∣a := by
  classical
  have all : s.lcm id∣∏ a∈s,a := lcm_dvd (fun a m => dvd_prod_of_mem (f:=id) m)
  have pr := hp.prime
  exact (pr.dvd_finsetProd_iff id).mp (d.trans all)

theorem count {r H q : ℕ} (fit : fits r H q) (s : Finset ℕ)
    (h : ∀ p∈s,p.Prime ∧ H.sqrt<p ∧ p∣q) : s.card≤r := by
  classical
  obtain ⟨u,size,ok,dv⟩ := fit
  have choice (p : s) : ∃ a∈u.toFinset,p.val∣a := divides_one (h p.val p.prop).1 u.toFinset ((h p.val p.prop).2.2.trans dv)
  let f (p : s) : u.toFinset := ⟨(choice p).choose,(choice p).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro p b eq
    apply Subtype.ext
    by_contra diff
    have same := congrArg Subtype.val eq
    have d₁ : p.val∣(f p).val := (choice p).choose_spec.2
    have d₂ : b.val∣(f p).val := same ▸ (choice b).choose_spec.2
    have bound := ok (f p).val (List.mem_toFinset.mp (f p).prop)
    exact ThetaThreePrimePacking.clash (mem_Icc.mpr bound) (h _ p.prop).1 (h _ b.prop).1 diff
      (h _ p.prop).2.1 (h _ b.prop).2.1 d₁ d₂
  exact (card_le_card_of_injective inj).trans (u.toFinset_card_le.trans size)

end Arxiv.«2501.03234».ThetaLargePrimePackingObstruction
#print axioms Arxiv.«2501.03234».ThetaLargePrimePackingObstruction.count
