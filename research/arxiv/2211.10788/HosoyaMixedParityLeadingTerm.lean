import HosoyaMixedGoldenAmplitudes

/-! Three parity checks ensure the product of dominant Binet coefficients is a positive square. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open HosoyaRadicalClasses
noncomputable section

def weight : Fin 3 → Site → ℕ
  | 0, i => if i.1 = .upper then 1 else 0
  | 1, i => if i.1 = .lower then 1 else 0
  | 2, i => i.2

def Neutral (A : Finset Site) : Prop := ∀ j : Fin 3, Even (∑ i ∈ A,weight j i)

theorem side_weights (i : Site) : weight 0 i + weight 1 i = 1 := by
  rcases i with ⟨s,b⟩
  cases s <;> rfl

theorem parity_lead (A : Finset Site) (h : Neutral A) (e : ℕ) :
    ∃ r : ℕ, A.card=2*r ∧ ∃ a : Golden, 0<realPlace a ∧ (∏ i∈A,siteAmp e i)=a^2 := by
  obtain ⟨u,hu⟩ := h 0
  obtain ⟨l,hl⟩ := h 1
  obtain ⟨b,hb⟩ := h 2
  have card : A.card=2*(u+l) := by
    have count : (∑ i∈A,weight 0 i)+(∑ i∈A,weight 1 i)=A.card := by
      rw [←Finset.sum_add_distrib];simp [side_weights]
    omega
  let a := (amp .upper)^u*(amp .lower)^l*phi^(b+(u+l)*e)
  refine ⟨u+l,card,a,?_,?_⟩
  · dsimp [a]
    rw [map_mul,map_mul,map_pow,map_pow,map_pow,real_phi]
    exact mul_pos (mul_pos (pow_pos (amp_pos _) _) (pow_pos (amp_pos _) _)) (pow_pos Real.goldenRatio_pos _)
  · have one (i : Site) : siteAmp e i=
        (amp .upper)^(weight 0 i)*(amp .lower)^(weight 1 i)*phi^(weight 2 i+e) := by
      rcases i with ⟨s,j⟩
      cases s <;> simp [weight,siteAmp]
    simp only [one,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,
      Finset.sum_const,smul_eq_mul,hu,hl,hb,card]
    have ep : b+b+2*(u+l)*e=(b+(u+l)*e)+(b+(u+l)*e) := by ring
    simp only [a,ep,pow_add]
    ring

#print axioms parity_lead
end
end Arxiv.«2211.10788».HosoyaMixedRank
