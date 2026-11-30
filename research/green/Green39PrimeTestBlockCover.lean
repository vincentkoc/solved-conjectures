import Green39PrimeTestBlockBound
import Green39TranslatedBlockProduct

/-! # A shape-sensitive Bernoulli bound for prime cyclic translate covers -/

open Finset Real Green39WeightedSubsetAverage Green39IndependentHitting Green39BernoulliBlockMoments
open scoped Classical Pointwise

namespace Green39PrimeTestBlockCover

variable {p : ℕ} [NeZero p]

private theorem complement (T B : Finset (ZMod p)) {s q : ℝ} (sq : s+q=1) :
    avg s q univ (fun A => mark (B⊆A+T))+
      avg s q univ (fun A => mark (0<score T B A))=1 := by
  have point (A : Finset (ZMod p)) : mark (B⊆A+T)+mark (0<score T B A)=1 := by
    by_cases h : B⊆A+T
    · have zero : score T B A=0 := sum_eq_zero fun x hx => by simp [mark,h hx]
      simp [mark,h,zero]
    · obtain ⟨x,hx,out⟩ := not_subset.mp h
      have le : mark (x∉A+T) ≤ score T B A := single_le_sum (f:=fun y => mark (y∉A+T)) (fun y _ => nonneg_mark _) hx
      have pos : 0<score T B A := lt_of_lt_of_le (by simp [mark,out]) le
      simp [mark,h,pos]
  have total : avg s q (univ : Finset (ZMod p)) (fun _ => 1)=1 := by
    simpa [mark] using avoid sq (univ : Finset (ZMod p)) (∅ : Finset (ZMod p))
  rw [←total]
  unfold avg
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro A _
  rw [←mul_add,point]

theorem bound (hp : p.Prime) (T B : Finset (ZMod p)) (bn : B.Nonempty)
    (small : B.card≤T.card) (fit : 2*T.card≤p) {s q : ℝ} (sp : 0<s) (qp : 0<q) (sq : s+q=1) :
    avg s q univ (fun A : Finset (ZMod p) => mark (A+T=univ)) ≤
      exp (-(p:ℝ)*B.card*s*q^T.card/(3*(T-B).card)) := by
  let v := s*(B.card:ℝ)*q^T.card/3
  have en : T.Nonempty := card_pos.mp ((card_pos.mpr bn).trans_le small)
  have localBound (j : ZMod p) : avg s q univ (fun A : Finset (ZMod p) => mark (∀ b∈B,j+b∈A+T)) ≤ 1-v := by
    let C := B.image (fun b => j+b)
    have cs : C.card=B.card := card_image_of_injective _ (add_right_injective _)
    have eq (A : Finset (ZMod p)) : (∀ b∈B,j+b∈A+T) ↔ C⊆A+T := by
      constructor
      · intro hit x hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        exact hit b hb
      · intro sub b hb
        exact sub (mem_image.mpr ⟨b,hb,rfl⟩)
    simp_rw [eq]
    have success := complement T C sq
    have fail := Green39PrimeTestBlockBound.vacancy hp T C fit (cs.le.trans small) sp qp sq
    rw [cs] at fail
    dsimp [v]
    linarith only [success,fail]
  have up : 0≤1-v := by
    apply le_trans _ (localBound 0)
    unfold avg
    exact sum_nonneg fun A _ => mul_nonneg (mul_nonneg (pow_nonneg sp.le _) (pow_nonneg qp.le _)) (nonneg_mark _)
  have f := Green39TranslatedBlockProduct.covering B T bn en sp qp sq up localBound
  rw [ZMod.card] at f
  apply f.trans
  have e : 1-v≤exp (-v) := by linarith only [add_one_le_exp (-v)]
  apply (rpow_le_rpow up e (show 0≤(p:ℝ)/(T-B).card by positivity)).trans_eq
  rw [←exp_mul]
  congr 1
  dsimp [v]
  ring

#print axioms bound

end Green39PrimeTestBlockCover
