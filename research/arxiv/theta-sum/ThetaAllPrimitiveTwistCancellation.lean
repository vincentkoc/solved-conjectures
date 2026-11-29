import ThetaMixedGaussCancellation
import ThetaPrimitiveParity

/-! Parity and even conductors eliminate the remaining fixed primitive twists. -/
namespace Arxiv.«2501.03234».ThetaAllPrimitiveTwistCancellation
open Filter Topology Finset Complex DirichletCharacter ThetaPrimitiveSpectrum ThetaLevelCoefficients
open ThetaPrimitiveMomentLower ThetaCoprimeCharacterTensor ThetaConductorPolynomials
open ThetaNaturalPrimeMeans ThetaConductorDecay ThetaDirichletEuler ThetaMixedGaussCancellation
noncomputable section

private theorem even_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (pr : χ.IsPrimitive)
    (ee : χ.Even) (odd : _root_.Odd q) (hq : 1 < q) : value χ=0 := by
  by_cases hn : χ=1
  · simp [value,hn]
  have hi : (χ⁻¹).IsPrimitive := (conductor_inv χ).trans pr
  have inv : (χ⁻¹).Even := by change χ⁻¹ (-1)=1;rw [MulChar.inv_apply_eq_inv',ee,inv_one]
  rw [primitive_value χ pr hn odd]
  simp [ThetaPrimitiveSpectrum.coefficient,initial,ThetaPrimitiveParity.parity_zero χ⁻¹ hi inv odd hq]

variable {d : ℕ} [NeZero d] {η : DirichletCharacter ℂ d}

private theorem zero {p : ℕ} [Fact p.Prime] (hp : _root_.Odd p) (hc : d.Coprime p) (pr : η.IsPrimitive)
    (bad : ¬_root_.Odd d ∨ η.Odd) (χ : DirichletCharacter ℂ p) (hχ : χ∈good p) :
    value (tensor η χ)=0 := by
  have ⟨hodd,hpr⟩ := (mem_good _).mp hχ
  have π := primitive hc pr hpr
  by_cases h : _root_.Odd d
  · have j := bad.resolve_left (not_not_intro h)
    have eo : (tensor η χ).Even := by
      let u : (ZMod (d*p))ˣ := -1
      change tensor η χ (u:ZMod (d*p))=1
      rw [tensor,MulChar.mul_apply,changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd]
      simp [u,show η (-1)= -1 from j,show χ (-1)= -1 from hodd]
    exact even_zero _ π eo (h.mul hp) ((Fact.out (p:=p.Prime)).one_lt.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos d)))
  · have hn : ¬_root_.Odd (d*p) := fun ho => h (Nat.odd_mul.mp ho).1
    by_cases t : tensor η χ=1
    · simp [value,t]
    · simp [value,t,show (tensor η χ).conductor=d*p from π,hn]

theorem original (hAP : ProgressionMangoldt) (pr : η.IsPrimitive) (hn : η≠1) (P : Poly) :
    Tendsto (primeMeanC (series η P)) atTop (𝓝 0) := by
  by_cases goodTwist : _root_.Odd d ∧ η.Even
  · exact ThetaMixedGaussCancellation.original η hAP goodTwist.1 pr goodTwist.2 hn P
  have bad : ¬_root_.Odd d ∨ η.Odd := by
    by_cases h : _root_.Odd d
    · exact Or.inr (η.even_or_odd.resolve_left (fun hh => goodTwist ⟨h,hh⟩))
    · exact Or.inl h
  apply replace_at_primes (g:=fun _ => 0) _ (by apply tendsto_const_nhds.congr;intro X;simp [primeMeanC])
  filter_upwards [eventually_gt_atTop d,eventually_gt_atTop 2] with p hd h₂
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have hc := (hp.coprime_iff_not_dvd.mpr fun u => hd.not_ge (Nat.le_of_dvd (NeZero.pos d) u)).symm
  simp only [series,dif_pos hp,pair]
  rw [sum_eq_zero (fun χ hh => by rw [zero (hp.odd_of_ne_two h₂.ne') hc pr bad χ hh,zero_mul]),mul_zero]

#print axioms original
end
end Arxiv.«2501.03234».ThetaAllPrimitiveTwistCancellation
