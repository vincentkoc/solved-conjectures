import MinModulusWitnessMoments

/-! # Bounding the number of tails and anchors with no multiplicity collision -/

open Finset
namespace Arxiv.«2607.08366».RandomValidity

noncomputable def survivors {k p : ℕ} [Fact p.Prime] (P : Finset (Fin k →₀ ℕ))
    (x : Fin k → ZMod p) := (univ : Finset (ZMod p)).filter fun y => score P x y=0

theorem unhit_bound {k p : ℕ} [Fact p.Prime] (hp : k+1 < p)
    (P : Finset (Fin k →₀ ℕ)) (hP : P ⊆ profiles k (k+1)) (hpos : P.Nonempty) :
    (∑ x : Fin k → ZMod p, ((survivors P x).card:ℝ))*P.card ≤ (p:ℝ)^k*p^2 := by
  let M := (P.card:ℝ)
  let μ := M/p
  let T := (p:ℝ)^k
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have mp : 0 < M := by dsimp [M];exact_mod_cast card_pos.mpr hpos
  have ex (x : Fin k → ZMod p) (y : ZMod p) :
      (score P x y-μ)^2 = (score P x y)^2-(2*μ)*score P x y+μ^2 := by ring
  have var : (∑ x : Fin k → ZMod p, ∑ y : ZMod p, (score P x y-μ)^2) ≤ T*M := by
    simp_rw [ex,sum_add_distrib,sum_sub_distrib,←mul_sum]
    simp only [sum_const,card_univ,Fintype.card_pi,Fintype.card_fin,ZMod.card,
      prod_const,nsmul_eq_mul,Nat.cast_pow]
    rw [first_moment]
    have sec := second_moment hp P hP
    change _ ≤ T*(M+M^2/p) at sec
    have ident : T*(M+M^2/p)-(2*μ)*(T*M)+T*((p:ℝ)*μ^2)=T*M := by
      dsimp [μ];field_simp;ring
    change _-(2*μ)*(T*M)+T*((p:ℝ)*μ^2) ≤ T*M
    linarith only [sec,ident]
  have loc (x : Fin k → ZMod p) :
      ((survivors P x).card:ℝ)*μ^2 ≤ ∑ y : ZMod p, (score P x y-μ)^2 := calc
    _ = ∑ y ∈ survivors P x, (score P x y-μ)^2 := by
      rw [sum_congr rfl (g:=fun _ => μ^2) (fun y hy => by rw [(mem_filter.mp hy).2];ring)]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
  have h := (sum_le_sum (s:=univ) (fun x _ => loc x)).trans var
  rw [←sum_mul] at h
  change _*M ≤ T*p^2
  dsimp only [μ] at h
  field_simp [pp.ne'] at h
  simpa only [mul_comm T] using h

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.unhit_bound
