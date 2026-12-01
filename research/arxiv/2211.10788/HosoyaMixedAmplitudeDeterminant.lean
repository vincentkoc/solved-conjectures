import HosoyaMixedGoldenAmplitudes

/-! Different translated sites give different projective pairs of Binet coefficients. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open HosoyaRadicalClasses
noncomputable section

private theorem shifted_det (s t : HosoyaNeighbor) (h : ℕ) (hd : s≠t ∨ 0<h) (j : ℕ) :
    (s.value j:ℚ)*t.value (j+h+1)-(s.value (j+1):ℚ)*t.value (j+h)≠0 := by
  induction j with
  | zero => simpa [Nat.add_comm h 1] using s.pair_independent t h hd
  | succ j ih =>
    intro z
    apply ih
    rw [show j+1+h+1=(j+h)+2 by omega,t.value_step,
      show j+1+1=j+2 by omega,s.value_step,show j+1+h=j+h+1 by omega] at z
    push_cast at z
    linear_combination -z

private theorem ordered_det (e : ℕ) (i j : Site) (ne : i≠j) (le : i.2≤j.2) :
    (i.1.value (i.2+e):Golden)*j.1.value (j.2+e+1)-
      (i.1.value (i.2+e+1):Golden)*j.1.value (j.2+e)≠0 := by
  have hd : i.1≠j.1 ∨ 0<j.2-i.2 := by
    by_cases eq : i.1=j.1
    · right
      have diff : i.2≠j.2 := fun h => ne (Prod.ext eq h)
      exact Nat.sub_pos_of_lt (lt_of_le_of_ne le diff)
    · exact Or.inl eq
  have det := shifted_det i.1 j.1 (j.2-i.2) hd (i.2+e)
  rw [show i.2+e+(j.2-i.2)=j.2+e by omega] at det
  have image := (Rat.castHom Golden).injective.ne det
  simpa only [map_sub,map_mul,map_natCast,map_zero] using image

theorem coefficient_det (e : ℕ) (i j : Site) (ne : i≠j) :
    siteAmp e i*star (siteAmp e j)-siteAmp e j*star (siteAmp e i)≠0 := by
  suffices ordered : ∀ u v : Site, u≠v → u.2≤v.2 →
      siteAmp e u*star (siteAmp e v)-siteAmp e v*star (siteAmp e u)≠0 by
    rcases le_total i.2 j.2 with lo|lo
    · exact ordered i j ne lo
    · intro z
      apply ordered j i ne.symm lo
      linear_combination -z
  intro u v h le z
  apply ordered_det e u v h le
  have zer (i : Site) := binet_site i 0 e
  have one (i : Site) := binet_site i 1 e
  simp only [Nat.add_zero,pow_zero,mul_one] at zer
  simp only [pow_one] at one
  rw [zer u,one v,one u,zer v]
  linear_combination (star phi-phi)*z

#print axioms coefficient_det
end
end Arxiv.«2211.10788».HosoyaMixedRank
