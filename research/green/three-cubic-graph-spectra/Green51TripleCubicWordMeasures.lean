import Green51CubicPairShearRanks

/-! # the eight measurable hit words and the three observable correlations -/

open scoped Pointwise

open Green51FibreBalance Green51CubicRelationRanks Green51QuarticGraphs
open scoped Classical

namespace Green51TripleCubicSpectra

noncomputable def law (a b c : ℕ) (w : Fin 3 → F) : ℝ :=
  (1+(sign (w 0+w 1):ℝ)/(2:ℝ)^a+(sign (w 0+w 2):ℝ)/(2:ℝ)^b+(sign (w 1+w 2):ℝ)/(2:ℝ)^c)/8

theorem word_model {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] (u : K) (nu : u≠0)
    {L : K →ₗ[F] (Fin 3 → K)} {a b c : ℕ} (r : PairRanks L a b c) (w : Fin 3 → F) :
    explicitProfile (fun _ : Fin 3 => u) L (w-parityVector K (Fin 3))=law a b c w := by
  rw [triple_model u nu,image_of_pair u nu L (by decide : (0:Fin 3)≠1),
    image_of_pair u nu L (by decide : (0:Fin 3)≠2),image_of_pair u nu L (by decide : (1:Fin 3)≠2),
    r.1,r.2.1,r.2.2]
  simp only [law,Nat.cast_pow,Nat.cast_ofNat]

theorem recover_first (a b c : ℕ) :
    4*(law a b c 0+law a b c ![0,0,1])-1=1/(2:ℝ)^a := by
  simp only [law,Pi.zero_apply,show (![0,0,1] : Fin 3 → F) 0=0 by rfl,
    show (![0,0,1] : Fin 3 → F) 1=0 by rfl,
    show (![0,0,1] : Fin 3 → F) 2=1 by rfl]
  norm_num [Green51FibreBalance.sign] <;> ring

theorem recover_second (a b c : ℕ) :
    4*(law a b c 0+law a b c ![0,1,0])-1=1/(2:ℝ)^b := by
  simp only [law,Pi.zero_apply,show (![0,1,0] : Fin 3 → F) 0=0 by rfl,
    show (![0,1,0] : Fin 3 → F) 1=1 by rfl,
    show (![0,1,0] : Fin 3 → F) 2=0 by rfl]
  norm_num [Green51FibreBalance.sign] <;> ring

theorem recover_third (a b c : ℕ) :
    4*(law a b c 0+law a b c ![1,0,0])-1=1/(2:ℝ)^c := by
  simp only [law,Pi.zero_apply,show (![1,0,0] : Fin 3 → F) 0=1 by rfl,
    show (![1,0,0] : Fin 3 → F) 1=0 by rfl,
    show (![1,0,0] : Fin 3 → F) 2=0 by rfl]
  norm_num [Green51FibreBalance.sign] <;> ring

theorem identifiable {a b c a' b' c' : ℕ} (eq : law a b c=law a' b' c') : a=a' ∧ b=b' ∧ c=c' := by
  have inj {x y : ℕ} (h : 1/(2:ℝ)^x=1/(2:ℝ)^y) : x=y := by
    have p : (2:ℝ)^x=2^y := by simpa only [one_div,inv_inj] using h
    exact (pow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)) p
  refine ⟨inj ?_,inj ?_,inj ?_⟩
  · rw [←recover_first a b c,←recover_first a' b' c',eq]
  · rw [←recover_second a b c,←recover_second a' b' c',eq]
  · rw [←recover_third a b c,←recover_third a' b' c',eq]

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.word_model
#print axioms Green51TripleCubicSpectra.recover_first
#print axioms Green51TripleCubicSpectra.recover_second
#print axioms Green51TripleCubicSpectra.recover_third
#print axioms Green51TripleCubicSpectra.identifiable
