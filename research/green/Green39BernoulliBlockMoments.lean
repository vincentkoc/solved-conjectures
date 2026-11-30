import Green39TemplateLossProfile
import Green39IndependentHitting

/-! # Exact Bernoulli vacancy moments on a prescribed test block -/

open Finset Green39WeightedSubsetAverage Green39IndependentHitting Green39TemplateLossProfile
open scoped Classical Pointwise

namespace Green39BernoulliBlockMoments

variable {p : ℕ} [NeZero p]

noncomputable def score (T B A : Finset (ZMod p)) : ℝ :=
  ∑ x∈B, mark (x∉A+T)

omit [NeZero p] in
private theorem missing (T A : Finset (ZMod p)) (x : ZMod p) :
    x∉A+T ↔ Disjoint A (x +ᵥ (-T)) := by
  rw [disjoint_left]
  constructor
  · intro out a ha hit
    obtain ⟨b,hb,rfl⟩ := mem_vadd_finset.mp hit
    exact out (mem_add.mpr ⟨x +ᵥ b,ha,-b,by simpa using hb,by simp [vadd_eq_add]⟩)
  · intro out hit
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hit
    exact out ha (mem_vadd_finset.mpr ⟨-b,by simpa using hb,by simp [vadd_eq_add]⟩)

private theorem avg_sum {X J : Type*} [DecidableEq X] (s q : ℝ) (S : Finset X)
    (B : Finset J) (f : J → Finset X → ℝ) :
    avg s q S (fun A => ∑ j∈B,f j A)=∑ j∈B,avg s q S (f j) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

theorem mean (T B : Finset (ZMod p)) {s q : ℝ} (norm : s+q=1) :
    avg s q univ (score T B)=(B.card:ℝ)*q^T.card := by
  unfold score
  rw [avg_sum]
  have row (x : ZMod p) : avg s q univ (fun A => mark (x∉A+T))=q^T.card := by
    simp_rw [missing]
    simpa using avoid norm (univ : Finset (ZMod p)) (x +ᵥ (-T))
  simp [row]

theorem pair (T : Finset (ZMod p)) (x y : ZMod p) {s q : ℝ} (norm : s+q=1) :
    avg s q univ (fun A => mark (x∉A+T)*mark (y∉A+T))=q^T.card*q^(defect T (-x+y)) := by
  let L := x +ᵥ (-T)
  let R := y +ᵥ (-T)
  have point (A : Finset (ZMod p)) :
      mark (x∉A+T)*mark (y∉A+T)=mark (Disjoint A (L∪R)) := by
    simp only [missing,disjoint_union_right]
    change mark (Disjoint A L)*mark (Disjoint A R)=mark (Disjoint A L ∧ Disjoint A R)
    by_cases a : Disjoint A L <;> by_cases b : Disjoint A R <;> simp [mark,a,b]
  simp_rw [point]
  rw [avoid norm,univ_inter,←pow_add]
  congr 1
  have card := card_inter_add_card_union L R
  have overlapSize : (L∩R).card=T.addConvolution (-T) (-x+y) := by
    dsimp [L,R]
    rw [card_vadd_inter_vadd,neg_neg,Green39TruncatedConvolution.comm (-T) T]
  simp only [overlapSize,L,R,card_vadd_finset,card_neg] at card
  unfold defect
  change (L∪R).card=T.card+(T.card-T.addConvolution (-T) (-x+y))
  dsimp [L,R]
  have cap : T.addConvolution (-T) (-x+y) ≤ T.card := Finset.addConvolution_le_card_left
  omega

theorem second (T B : Finset (ZMod p)) {s q : ℝ} (norm : s+q=1) :
    avg s q univ (fun A => (score T B A)^2) =
      q^T.card*∑ x∈B,∑ y∈B,q^(defect T (-x+y)) := by
  have point (A : Finset (ZMod p)) : (score T B A)^2=
      ∑ x∈B,∑ y∈B,mark (x∉A+T)*mark (y∉A+T) := by
    unfold score;rw [sq,sum_mul];simp_rw [mul_sum]
  simp_rw [point,avg_sum,pair T _ _ norm]
  simp_rw [mul_sum]

#print axioms mean
#print axioms pair
#print axioms second

end Green39BernoulliBlockMoments
