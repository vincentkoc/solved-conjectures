import HosoyaPolynomialIndexMotions
import HosoyaPolynomialValueSetGap
import HosoyaCollisionPrimeWitnesses

/-! A collision in a polynomial value set forces a uniform reciprocal loss at that auxiliary prime. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Polynomial Finset
open scoped Classical
noncomputable section

def lost (P : ℤ[X]) (q : ℕ) [NeZero q] : ℝ := ((q:ℝ)+1-(residues P q).card)/(q:ℝ)^2

theorem lost_bounds (P : ℤ[X]) (q : ℕ) [Fact q.Prime] : 0≤lost P q ∧ lost P q≤1 := by
  have le : (residues P q).card≤q := by simpa using card_le_univ (residues P q)
  have b : 1≤(residues P q).card := card_pos.mpr ⟨value P 0,mem_image_of_mem _ (mem_univ _)⟩
  have qp : 1≤(q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_le
  unfold lost
  constructor
  · exact div_nonneg (by exact_mod_cast (show 0≤(q:ℤ)+1-((residues P q).card:ℤ) by omega)) (sq_nonneg _)
  · rw [div_le_one (by positivity)]
    have bp : 1≤((residues P q).card:ℝ) := by exact_mod_cast b
    nlinarith [mul_nonneg (sub_nonneg.mpr qp) (show (0:ℝ)≤q by positivity)]

theorem gap_of_collision (P : ℤ[X]) (deg : 2≤P.natDegree) {q : ℕ} [Fact q.Prime]
    {x : ZMod q} (same : value P (x+1)=value P x) :
    (q:ℝ)⁻¹≤(2*P.natDegree:ℝ)*lost P q := by
  let Q := P.map (Int.castRingHom (ZMod q))
  have val (t : ZMod q) : Q.eval t=value P t := eval_map ..
  have not_inj : ¬Function.Injective Q.eval := by
    intro inj
    have bad := inj ((val (x+1)).trans (same.trans (val x).symm))
    simp at bad
  obtain ⟨y,hy⟩ : ∃ y,∀ t, Q.eval t≠y := by
    by_contra! all;exact not_inj (Finite.injective_iff_surjective.mpr all)
  have qdeg : Q.natDegree≤P.natDegree := natDegree_map_le
  have gap := value_set_gap Q P.natDegree (by omega) qdeg ⟨y,hy⟩
  have size : imageSize Q.eval=(residues P q).card := by
    unfold imageSize residues
    apply congrArg Finset.card
    ext u;simp only [mem_image,mem_univ,true_and,val]
  rw [size] at gap
  have le : (residues P q).card≤q := by simpa using card_le_univ (residues P q)
  have qp : 1≤q := (Fact.out : q.Prime).one_le
  have num : q≤2*P.natDegree*(q+1-(residues P q).card) := by
    have plus : q+1-(residues P q).card=(q-(residues P q).card)+1 := by omega
    rw [plus,Nat.mul_add,Nat.mul_one]
    nlinarith [Nat.sub_add_cancel qp]
  have realnum : (q:ℝ)≤(2*P.natDegree:ℝ)*((q:ℝ)+1-(residues P q).card) := by
    have raw : (q:ℝ)≤(2*P.natDegree:ℝ)*((q+1-(residues P q).card:ℕ):ℝ) := by exact_mod_cast num
    simpa only [Nat.cast_sub (by omega : (residues P q).card≤q+1),Nat.cast_add,Nat.cast_one] using raw
  have pos : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  unfold lost
  rw [←mul_div_assoc,←one_div,div_le_div_iff₀ pos (sq_pos_of_pos pos)]
  nlinarith [mul_le_mul_of_nonneg_right realnum pos.le]

#print axioms lost_bounds
#print axioms gap_of_collision
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
