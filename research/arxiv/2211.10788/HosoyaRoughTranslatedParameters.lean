import HosoyaRoughNeighborRankProjection
import HosoyaRoughLocalSieve

/-! Translates of the parameter interval all contain a simultaneous survivor. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset Erdos478.SchurSieve

def depthParameter (h : ℕ) := 800*radius h/h+1

/-- Both the size of each translated excluded set and its total density are uniform
in the starting parameter. -/
theorem translated_parameter_survivor {h : ℕ} (hh : 2≤h) (a : ℕ) :
    ∃ k, 0<k ∧ k<parameterWindow (valueLimit h) (depthParameter h) ∧
      ∀ q∈eligibleRanks h, (↑(a+k:ℕ):ZMod q)∉pairedBad (sieveLevel h) (valueLimit h) (radius h) q := by
  classical
  let R := radius h
  let Y := valueLimit h
  let z := sieveLevel h
  let Q := eligibleRanks h
  let B (q : ℕ) := (pairedBad z Y R q).image (fun x => x-(a:ZMod q))
  have info {q : ℕ} (hq : q∈Q) : R<q ∧ q≤Y ∧ q.Prime := by
    obtain ⟨iv,pr⟩ := mem_filter.mp hq
    exact ⟨(mem_Ioc.mp iv).1,(mem_Ioc.mp iv).2,pr⟩
  have card (q : ℕ) : (B q).card≤2*(rankCandidates z Y R q).card :=
    card_image_le.trans (paired_bad_card ..)
  have half (q : ℕ) (hq:q∈Q) : 2*(B q).card≤q := by
    have bound :=  local_rank_quarter hh hq
    change 4*(rankCandidates z Y R q).card ≤ q at bound
    have upper := card q
    omega
  have dim : Q.card≤Y+1 := by
    have sub : Q ⊆ range (Y+1) := fun q hq => mem_range.mpr (Nat.lt_succ_of_le (info hq).2.1)
    simpa using card_le_card sub
  have localB (q : ℕ) (hq:q∈Q) : 0≤density B q ∧ density B q≤1/2 := by
    have qp : (0:ℝ)<q := by exact_mod_cast (info hq).2.2.pos
    dsimp [density]
    refine ⟨by positivity,(div_le_div_iff₀ qp (by norm_num : (0:ℝ)<2)).mpr ?_⟩
    have H := half q hq
    exact_mod_cast (show (B q).card*2≤1*q by omega)
  have compare (q : ℕ) (_ : q∈Q) : density B q ≤ 2*rankMass z Y R q := by
    unfold density rankMass
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card q) (by positivity)
  have sm := sum_le_sum (s:=Q) compare
  rw [←mul_sum] at sm
  have total := total_rank_mass hh
  change (∑ q∈Q,rankMass z Y R q)*(h:ℝ)≤100*R at total
  have hp : 0<h := by omega
  have nbound : 800*R < depthParameter h*h :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hb : 800*(R:ℝ)<(depthParameter h:ℝ)*h := by exact_mod_cast nbound
  have sumD : ∑ q∈Q,density B q≤(depthParameter h:ℝ)/4 := by
    apply le_of_mul_le_mul_right (a:=(h:ℝ)) _ (by exact_mod_cast hp)
    nlinarith only [total,hb,mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg (α:=ℝ) h)]
  obtain ⟨k,kp,kl,avoid⟩ := positive_local_survivor Q B (fun q hq => (info hq).2.2)
    dim (fun q hq => by have := half q hq;have := (info hq).2.1;omega) localB sumD
  refine ⟨k,kp,kl,?_⟩
  intro q hq bad
  apply avoid q hq
  refine mem_image.mpr ⟨_,bad,?_⟩
  push_cast
  ring

#print axioms translated_parameter_survivor
end Arxiv.«2211.10788».NeighborRoughGaps
