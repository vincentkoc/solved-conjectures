import Erdos722PrescribedOverlapBarriers

/-! The exact permutation average and simultaneous relative error for the
partial packing obtained by isolated Bernoulli marks. -/
namespace Erdos722.UnavoidableOverlap
open Finset Equiv BlockRefinements CriticalOrbitPacking
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def meanIntersection (v k d e : ℕ) : ℝ := (d:ℝ)*e/v.choose k

theorem mean_interval (E D : Finset (Finset X)) {k : ℕ} (uE : ∀ A∈E,A.card=k)
    (uD : ∀ A∈D,A.card=k) (pos : 0 < (Fintype.card X).choose k)
    {a b : ℝ} (bounds : ∀ g : Perm X,a≤((E∩transport g.toEmbedding D).card:ℝ) ∧
      ((E∩transport g.toEmbedding D).card:ℝ)≤b) :
    a≤meanIntersection (Fintype.card X) k D.card E.card ∧
      meanIntersection (Fintype.card X) k D.card E.card≤b := by
  have total : (((Fintype.card X).choose k:ℕ):ℝ) *
      (∑ g : Perm X,((E∩transport g.toEmbedding D).card:ℝ)) =
      (Fintype.card (Perm X):ℝ)*D.card*E.card := by exact_mod_cast overlap_total E D uE uD
  have pc : 0<(((Fintype.card X).choose k:ℕ):ℝ) := by exact_mod_cast pos
  have pp : 0<(Fintype.card (Perm X):ℝ) := by exact_mod_cast Fintype.card_pos
  have eq : (∑ g : Perm X,((E∩transport g.toEmbedding D).card:ℝ)) =
      (Fintype.card (Perm X):ℝ)*meanIntersection (Fintype.card X) k D.card E.card := by
    unfold meanIntersection
    field_simp
    linarith
  have lo := sum_le_sum (s:=(univ:Finset (Perm X))) (fun g _ => (bounds g).1)
  have hi := sum_le_sum (s:=(univ:Finset (Perm X))) (fun g _ => (bounds g).2)
  simp only [sum_const,card_univ,nsmul_eq_mul,eq] at lo hi
  exact ⟨(mul_le_mul_iff_right₀ pp).mp lo,(mul_le_mul_iff_right₀ pp).mp hi⟩

theorem normalized_barrier {E D : Finset (Finset X)} {r k : ℕ} (e : packing r k E)
    (d : packing r k D) (pos : 0<(Fintype.card X).choose k) (dp : 0<D.card)
    {q δ : ℝ} (hq : 0≤q) (hd : 0≤δ) (sm : δ≤1/6)
    (bounds : ∀ g : Perm X,(1-3*δ)*(q*D.card)<((E∩transport g.toEmbedding D).card:ℝ) ∧
      ((E∩transport g.toEmbedding D).card:ℝ)<(1+3*δ)*(q*D.card)) :
    q*((Fintype.card X).choose k)/2≤(E.card:ℝ) ∧
      ∀ g : Perm X,q*D.card/2≤((E∩transport g.toEmbedding D).card:ℝ) ∧
      |((E∩transport g.toEmbedding D).card:ℝ)-meanIntersection (Fintype.card X) k D.card E.card|≤
        12*δ*meanIntersection (Fintype.card X) k D.card E.card := by
  let μ := meanIntersection (Fintype.card X) k D.card E.card
  have m := mean_interval E D e.1 d.1 pos (fun g => ⟨(bounds g).1.le,(bounds g).2.le⟩)
  change (1-3*δ)*(q*D.card)≤μ ∧ μ≤(1+3*δ)*(q*D.card) at m
  have mass : 0≤q*(D.card:ℝ) := by positivity
  have half : q*D.card/2≤(1-3*δ)*(q*D.card) := by nlinarith [mul_nonneg (show 0≤1/2-3*δ by linarith) mass]
  have hμ := half.trans m.1
  constructor
  · have pc : 0<(((Fintype.card X).choose k:ℕ):ℝ) := by exact_mod_cast pos
    have pd : 0<(D.card:ℝ) := by exact_mod_cast dp
    change q*D.card/2≤(D.card:ℝ)*E.card/((Fintype.card X).choose k) at hμ
    have hc := (le_div_iff₀ pc).mp hμ
    apply (mul_le_mul_iff_right₀ pd).mp
    linarith
  · intro g
    obtain ⟨lo,hi⟩ := bounds g
    change q*D.card/2≤_ ∧ |_-μ|≤12*δ*μ
    refine ⟨half.trans lo.le,abs_le.mpr ⟨?_,?_⟩⟩
    all_goals
      nlinarith [m.1,m.2,mul_le_mul_of_nonneg_left hμ hd]
#print axioms mean_interval
#print axioms normalized_barrier
end
end Erdos722.UnavoidableOverlap
