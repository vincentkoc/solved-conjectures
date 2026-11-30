import BetrothedRootDensity

/-! Counting original endpoints up to a cutoff, with unrestricted partner. -/
namespace BetrothedNumbers.ParitySieve

open Finset Filter
open scoped Topology

noncomputable def endpoints (X : ℕ) : Finset ℕ :=
  sample (fun m => ∃ n, m≠n ∧ IsBetrothed m n ∧ (Even m ↔ Even n)) (X+1)

theorem mem_endpoints {m X : ℕ} : m∈endpoints X ↔
    m≤X ∧ ∃ n, m≠n ∧ IsBetrothed m n ∧ (Even m ↔ Even n) := by
  simp only [endpoints,mem_sample,Nat.lt_succ_iff]

theorem endpoints_bound (X : ℕ) :
    (endpoints X).card ≤ 2*(sample rootCandidate (X.sqrt+1)).card := by
  classical
  let A := sample rootCandidate (X.sqrt+1)
  have sub : endpoints X ⊆ A.image (fun a => a^2) ∪ A.image (fun a => 2*a^2) := by
    intro m hm
    obtain ⟨lo,n,_,pair,par⟩ := mem_endpoints.mp hm
    obtain ⟨d,a,hd,pos,eq⟩ := partner_shape pair.symm par.symm
    have bound : a^2 ≤ X := by rcases hd with h|h <;> rw [eq,h] at lo <;> omega
    have ina : a∈A := mem_sample.mpr ⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mpr bound),pos,d,n,hd,eq ▸ pair,eq ▸ par⟩
    rcases hd with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨a,ina,by simpa using eq.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a,ina,eq.symm⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have left : (A.image (fun a => a^2)).card ≤ A.card := card_image_le
  have right : (A.image (fun a => 2*a^2)).card ≤ A.card := card_image_le
  change (endpoints X).card ≤ 2*A.card
  omega

theorem original_square_root_saving :
    Tendsto (fun X : ℕ => ((endpoints X).card:ℝ)/Real.sqrt X) atTop (𝓝 0) := by
  have grow : Tendsto (fun X : ℕ => X.sqrt+1) atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [eventually_ge_atTop (K^2)] with X h
    have := Nat.le_sqrt'.mpr h
    omega
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have small := grow.eventually (root_rare (ε/8) (by positivity))
  filter_upwards [small,eventually_ge_atTop (1:ℕ)] with X h posX
  have hr : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr posX : (1:ℝ)≤X)
  have sq := Real.nat_sqrt_le_real_sqrt (a:=X)
  have cap := Nat.cast_le (α:=ℝ).mpr (endpoints_bound X)
  push_cast at cap h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (by linarith : 0 < Real.sqrt X)).mpr
  nlinarith [mul_le_mul_of_nonneg_left sq pos.le,mul_le_mul_of_nonneg_left hr pos.le]

#print axioms BetrothedNumbers.ParitySieve.mem_endpoints
#print axioms BetrothedNumbers.ParitySieve.endpoints_bound
#print axioms BetrothedNumbers.ParitySieve.original_square_root_saving

end BetrothedNumbers.ParitySieve
