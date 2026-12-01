import Green51PolynomialFibreCancellation

/-! # The error of a decoder for reciprocal-trace colours -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs Green53PolynomialColours
open scoped BigOperators Topology Classical

namespace Green51ReciprocalCubes

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

theorem decoder_bound {X : Type*} [Fintype X] (f : X → V) (w : X → ℤ) (g : V → F) :
    |((∑ x : X,w x*sign (g (f x)):ℤ):ℝ)/(Fintype.card X:ℝ)| ≤
      ∑ v : V,|(cellSum f w v:ℝ)/(Fintype.card X:ℝ)| := by
  classical
  rw [decoder_sum f w (fun v => sign (g v)),Int.cast_sum,Finset.sum_div]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro v _
  rw [mul_div_assoc,abs_mul,sign_abs,one_mul]

noncomputable def errors {X : Type*} [Fintype X] (a b : X → F) : ℕ :=
  (univ.filter (fun x => a x≠b x)).card

theorem error_identity {X : Type*} [Fintype X] [Nonempty X] (a b : X → F) :
    (errors a b:ℝ)/(Fintype.card X:ℝ)=
      (1-((∑ x : X,sign (a x)*sign (b x):ℤ):ℝ)/(Fintype.card X:ℝ))/2 := by
  classical
  have row (v w : F) : sign v*sign w=1-(if v≠w then (2:ℤ) else 0) := by decide +revert
  have eq : (∑ x : X,sign (a x)*sign (b x))=(Fintype.card X:ℤ)-2*(errors a b:ℤ) := by
    simp_rw [row]
    simp [errors,sum_sub_distrib,sum_ite,mul_comm]
  rw [eq,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_ofNat]
  have nz : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [nz] <;> ring

theorem decoded_distance [Fintype (Module.Dual F V)]
    (d : ℕ) (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, CharP (K n) 2]
    [∀ n, Algebra F (K n)] [∀ n, Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (P : ∀ n,K n → V)
    (degrees : ∀ n (l : Module.Dual F V), Degree d (fun x => l (P n x))) (g : ℕ → V → F) :
    Tendsto (fun n => (errors (fun x : K n => Algebra.trace F (K n) (c n*x⁻¹))
      (fun x => g n (P n x)):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  classical
  let w (n : ℕ) (x : K n) := additive (c n*x⁻¹)
  have hsum : Tendsto (fun n => ∑ v : V,|(cellSum (P n) (w n) v:ℝ)/(Fintype.card (K n):ℝ)|)
      atTop (𝓝 0) := by
    simpa only [abs_zero,sum_const_zero] using (tendsto_finsetSum univ
      (fun v _ => (fibre_vanishes d K grow c nonzero P degrees v).abs))
  have corr : Tendsto (fun n => ((∑ x : K n,w n x*sign (g n (P n x)):ℤ):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε pos
    filter_upwards [hsum.eventually_lt_const pos] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (decoder_bound (P n) (w n) (g n)).trans_lt hn
  simp_rw [error_identity]
  simpa only [sub_zero,w,additive] using ((tendsto_const_nhds (x := (1:ℝ))).sub corr).div_const 2

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.decoder_bound
#print axioms Green51ReciprocalCubes.error_identity
#print axioms Green51ReciprocalCubes.decoded_distance
