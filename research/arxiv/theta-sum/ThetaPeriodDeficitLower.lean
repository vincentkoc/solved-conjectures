import ThetaEveryConductorLower
import ThetaOddDivisorDeficit
import ThetaFullVarianceTail

/-! A single fixed odd dilation carries all omitted odd divisors into distinct conductor layers. -/
namespace Arxiv.«2501.03234».ThetaPeriodDeficitLower
open Finset Filter Topology ThetaNaturalPrimeMeans ThetaFiniteProjection ThetaLevelCoefficients
open ThetaSpectralVariance ThetaConductorLayerLower ThetaOddDivisorDeficit
noncomputable section

private theorem finite_lower {N m : ℕ} (hN : Odd N) [NeZero m] {V : ℝ}
    (hV : Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 V)) (hAP : ProgressionMangoldt)
    (H : ∀ q≥N,∀ [NeZero q],Odd q → 1/(32768*(q:ℝ)^2)≤∑ u∈layer q,u.mass)
    (s : Finset ℕ) (hs : ∀ q∈s,Odd q ∧ ¬q∣m) :
    (1/(32768*(N:ℝ)^2))*∑ q∈s,w q≤V-energy m := by
  classical
  let b := fun q : ℕ => if h : N*q=0 then (∅:Finset Mode) else
    @layer (N*q) ⟨h⟩
  have hn (q : ℕ) (hq : q∈s) : 0<N*q := Nat.mul_pos hN.pos (hs q hq).1.pos
  have hmod (q : ℕ) (hq : q∈s) {u : Mode} (hu : u∈b q) : u.modulus=N*q := by
    let : NeZero (N*q) := ⟨(hn q hq).ne'⟩
    simp only [b,dif_neg (hn q hq).ne'] at hu
    exact mem_layer hu
  have hlow (q : ℕ) (hq : q∈s) : (1/(32768*(N:ℝ)^2))*w q≤∑ u∈b q,u.mass := by
    let : NeZero (N*q) := ⟨(hn q hq).ne'⟩
    have he := H (N*q) (Nat.le_mul_of_pos_right _ (hs q hq).1.pos) (hN.mul (hs q hq).1)
    simpa only [b,dif_neg (hn q hq).ne',w,Nat.cast_mul,mul_pow,one_div,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using he
  have hunion : ∑ u∈s.biUnion b,u.mass=∑ q∈s,∑ u∈b q,u.mass := by
    apply sum_biUnion;intro q hq r hr hne;apply disjoint_left.mpr;intro u hu hv
    exact hne (Nat.eq_of_mul_eq_mul_left hN.pos ((hmod q hq hu).symm.trans (hmod r hr hv)))
  have ht (u : Mode) (hu : u∈s.biUnion b) : ¬u.modulus∣m := by
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hu;rw [hmod q hq h]
    exact fun hd => (hs q hq).2 ((dvd_mul_left q N).trans hd)
  have hh := ThetaFullVarianceTail.missing_mass hV hAP m
  have he := hh.summable.sum_le_tsum (s.biUnion b) (fun u _ => by split_ifs <;> simp [Mode.mass])
  rw [hh.tsum_eq] at he
  rw [mul_sum]
  apply (sum_le_sum hlow).trans;rw [←hunion]
  apply le_trans _ he
  exact sum_le_sum (fun u hu => (if_neg (ht u hu)).ge)

theorem original : ∃ c : ℝ,0<c ∧ ∀ {V : ℝ},
    Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 V) → ProgressionMangoldt →
    ∀ m : ℕ,[NeZero m] → c*gap m≤V-energy m := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp ThetaEveryConductorLower.original
  let N := 2*B+1
  have ho : Odd N := ⟨B,rfl⟩
  have hr := Nat.cast_pos (α:=ℝ).mpr ho.pos
  let c := 1/(32768*(N:ℝ)^2)
  refine ⟨c,by dsimp [c];positivity,?_⟩
  intro V hV hAP m inst
  apply le_of_tendsto ((ThetaOddDivisorDeficit.hasSum m).mul_left c)
  apply Eventually.of_forall;intro s
  let t := s.filter (fun q => Odd q ∧ ¬q∣m)
  have he : ∑ q∈s,c*miss m q=c*∑ q∈t,w q := by
    unfold miss
    simp only [t,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [he]
  exact finite_lower ho hV hAP (fun q hq inst => hB q (by dsimp [N] at hq;omega)) t
    (fun _ h => (mem_filter.mp h).2)

#print axioms original
end
end Arxiv.«2501.03234».ThetaPeriodDeficitLower
