import HosoyaDilateResidueClasses
import HosoyaDilateLocalMass
import HosoyaRoughTranslatedParameters

/-! Simultaneous multiplicative exclusions in every translate of a parameter interval. -/
namespace Arxiv.«2211.10788».RoughMultiples
open Finset NeighborRoughGaps Erdos478.SchurSieve

theorem limit_le (h H : ℕ) : limit h H ≤ valueLimit (2*h) := by
  unfold limit valueLimit
  exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_right _ (by omega))

theorem block_parameter {h H : ℕ} (hh : 2≤h) (hp : 0<H) (width : 8*H≤radius h)
    (a : ℕ) :
    let T := radius (2*h)
    let Y₀ := valueLimit (2*h)
    let Y := limit h H
    let M := returnStep Y₀ T
    ∃ k, 0<k ∧ k<parameterWindow Y₀ (depthParameter (2*h)) ∧ ∀ q∈rankPrimes T Y,
      (↑(a+k:ℕ):ZMod q)∉dilateClasses (sieveLevel h) Y (radius h) M H q := by
  classical
  let T := radius (2*h)
  let Y₀ := valueLimit (2*h)
  let Y := limit h H
  let z := sieveLevel h
  let B := radius h
  let M := returnStep Y₀ T
  let Q := rankPrimes T Y
  let F (q : ℕ) := (dilateClasses z Y B M H q).image (fun x => x-(a:ZMod q))
  have info {q : ℕ} (hq : q∈Q) : T<q ∧ q≤Y ∧ q.Prime := by
    obtain ⟨iv,pr⟩ := mem_filter.mp hq
    exact ⟨(mem_Ioc.mp iv).1,(mem_Ioc.mp iv).2,pr⟩
  have card (q : ℕ) : (F q).card≤2*H*(rankCandidates z Y B q).card :=
    card_image_le.trans (dilate_card ..)
  have half (q : ℕ) (hq : q∈Q) : 2*(F q).card≤q := by
    have bound := local_charge hh hp width hq
    change 4*H*(rankCandidates z Y B q).card≤q at bound
    have c := Nat.mul_le_mul_left 2 (card q)
    exact c.trans (by nlinarith only [bound])
  have cap : Y≤Y₀ := limit_le h H
  have dim : Q.card≤Y₀+1 := by
    have sub : Q ⊆ range (Y₀+1) := fun q hq =>
      mem_range.mpr (Nat.lt_succ_of_le ((info hq).2.1.trans cap))
    simpa using card_le_card sub
  have localB (q : ℕ) (hq:q∈Q) : 0≤density F q ∧ density F q≤1/2 := by
    have qp : (0:ℝ)<q := by exact_mod_cast (info hq).2.2.pos
    dsimp [density]
    refine ⟨by positivity,(div_le_div_iff₀ qp (by norm_num : (0:ℝ)<2)).mpr ?_⟩
    have h := half q hq
    exact_mod_cast (show (F q).card*2≤1*q by omega)
  have compare (q : ℕ) (_ : q∈Q) : density F q≤(2*(H:ℝ))*rankMass z Y B q := by
    unfold density rankMass
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card q) (by positivity)
  have sm := sum_le_sum (s:=Q) compare
  rw [←mul_sum] at sm
  have mass := total_charge hh hp width
  change (∑ q∈Q,rankMass z Y B q)*(H:ℝ)*h≤50*T at mass
  have hpos : 0<2*h := by omega
  have nbound : 800*T < depthParameter (2*h)*(2*h) :=
    (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
  have hb : 800*(T:ℝ)<(depthParameter (2*h):ℝ)*(2*h) := by exact_mod_cast nbound
  have sumD : ∑ q∈Q,density F q≤(depthParameter (2*h):ℝ)/4 := by
    apply le_of_mul_le_mul_right (a:=(h:ℝ)) _ (by exact_mod_cast (by omega : 0<h))
    nlinarith only [mass,hb,mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg (α:=ℝ) h)]
  obtain ⟨k,kp,kl,avoid⟩ := positive_local_survivor Q F (fun q hq => (info hq).2.2)
    dim (fun q hq => by have := half q hq;have := (info hq).2.1;omega) localB sumD
  refine ⟨k,kp,kl,?_⟩
  intro q hq bad
  apply avoid q hq
  refine mem_image.mpr ⟨_,bad,?_⟩
  push_cast;ring

#print axioms limit_le
#print axioms block_parameter
end Arxiv.«2211.10788».RoughMultiples
