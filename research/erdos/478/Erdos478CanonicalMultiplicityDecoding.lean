import Erdos478HistogramPrecisionBudgets

/-! The finite alphabet is all p residues. Its zero cell measures absent
residues, and its other cells count the exact numbers of factorial representations. -/
namespace Erdos478.MultiplicitySamples
open Filter Finset BinomialReadout ThinnedImages
open scoped Classical Topology

noncomputable def factorialLoss (s : ℕ → ℝ) (R : ℕ) (e : ℝ) (p : ℕ) (J : Finset ℕ) :=
  readsLoss (window p) (range p) (fun i : ℕ ↦ i.factorial%p) (s p) (degree p) R e J/(p:ℝ)

def factorialCells (p j : ℕ) := multiplicity (window p) (range p) (fun i : ℕ ↦ i.factorial%p) j

theorem factorial_cover {p : ℕ} (hp : 0<p) : (window p).image (fun i : ℕ ↦ i.factorial%p)⊆range p := by
  rintro _ hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr (Nat.mod_lt _ hp)

theorem zero_and_image {p : ℕ} (hp : 0<p) :
    factorialCells p 0+((Ico 1 p).image (fun i : ℕ ↦ i.factorial%p)).card=p := by
  let f := fun i : ℕ ↦ i.factorial%p
  let V := window p
  have same : (range p).filter (fun y ↦ (V.filter (fun i ↦ f i=y)).card=0)=range p\(V.image f) := by
    ext y
    constructor
    · intro hy
      obtain ⟨yr,empty⟩ := mem_filter.mp hy
      apply mem_sdiff.mpr ⟨yr,?_⟩
      rintro inside
      obtain ⟨i,hi,eq⟩ := mem_image.mp inside
      exact (filter_eq_empty_iff.mp (card_eq_zero.mp empty)) hi eq
    · intro hy
      obtain ⟨yr,miss⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨yr,card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi eq ↦ miss (mem_image.mpr ⟨i,hi,eq⟩))⟩
  change ((range p).filter _).card+(V.image f).card=p
  rw [same,card_sdiff_add_card_eq_card (factorial_cover hp),card_range]

theorem finite_factorial_risk {p : ℕ} (hp : 2≤p) (s : ℕ → ℝ) (R : ℕ) {e : ℝ} (ep : 0<e) {m : ℕ}
    (mp : 0<m) (fit : 2*m≤degree p) (floorRate : rate (degree p) m≤s p) (small : s p≤1/4) :
    probability s p (fun J ↦ errorBudget R e m<factorialLoss s R e p J)≤
      (requiredNodes (range (R+1)) (depth e)).card*(2*Real.exp (-(frame p:ℝ))) := by
  let V := window p
  let f := fun i : ℕ ↦ i.factorial%p
  have sz : V.card=p-1 := Nat.card_Ico ..
  have size : V.card≤(range p).card := by rw [sz,card_range];omega
  have b := full_histogram_risk V (range p) f (factorial_cover (by omega)) size R ep mp fit floorRate small
  rw [card_range,sz] at b
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have sp := (rate_range mp fit).1.trans_le floorRate
  apply (chance_mono V sp.le (by linarith : s p≤1) ?_).trans (b.trans ?_)
  · intro J _ fail
    exact (mul_comm (p:ℝ) _ ▸ (lt_div_iff₀ pp).mp fail)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  exact neg_le_neg (frame_ratio hp)

theorem fixed_histogram_reads {ε : ℝ} (pos : 0<ε) :
    ∃ (R : ℕ) (e : ℝ) (m : ℕ),0<e ∧ 0<m ∧ ∀ η : ℝ,0<η → ∀ᶠ p : ℕ in atTop,
      probability (fixedRate m) p (fun J ↦ ε≤factorialLoss (fixedRate m) R e p J ∨
        8*m*Real.log 1024*p/Real.log p≤(J.card:ℝ))<η := by
  obtain ⟨R,e,m,ep,mp,enough⟩ := enough_precision pos
  let Z := requiredNodes (range (R+1)) (depth e)
  refine ⟨R,e,m,ep,mp,fun η et ↦ ?_⟩
  have two := half_pos et
  filter_upwards [degree_grows.eventually_ge_atTop (4*m),eventually_ge_atTop 5,
    (histogram_risk_vanishes Z.card).eventually_lt_const two,
    (risk_vanishes.comp frame_grows).eventually_lt_const two,fixed_accuracy m mp] with p big hp small risk' read
  have fit : 2*m≤degree p := by omega
  have dp : 0<(degree p:ℝ) := by exact_mod_cast (show 0<degree p by omega)
  have fq : fixedRate m p≤1/4 := by
    change (m:ℝ)/degree p≤1/4
    rw [div_le_iff₀ dp]
    have h : 4*(m:ℝ)≤degree p := by exact_mod_cast big
    linarith
  have sp : 0≤fixedRate m p := (rate_range mp fit).1.le
  have su : fixedRate m p≤1 := by linarith
  have a := finite_factorial_risk (by omega : 2≤p) (fixedRate m) R ep mp fit le_rfl fq
  have x := chance_mono (window p) sp su (fun J _ (bad : ε≤factorialLoss (fixedRate m) R e p J) ↦ (enough m le_rfl).trans_le bad)
  let B (J : Finset ℕ) := 8*m*Real.log 1024*p/Real.log p≤(J.card:ℝ)
  have y := chance_mono (window p) sp su (fun J _ (bad : B J) ↦ Or.inr (a:=tolerance m≤|normalized (fixedRate m) p J-target p|) bad)
  exact (chance_or (window p) sp su _ _).trans_lt (by linarith only [(x.trans a).trans_lt small,(y.trans read).trans_lt risk'])

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.factorialLoss
#print axioms Erdos478.MultiplicitySamples.factorialCells
#print axioms Erdos478.MultiplicitySamples.factorial_cover
#print axioms Erdos478.MultiplicitySamples.zero_and_image
#print axioms Erdos478.MultiplicitySamples.finite_factorial_risk
#print axioms Erdos478.MultiplicitySamples.fixed_histogram_reads
