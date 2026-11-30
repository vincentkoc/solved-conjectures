import Erdos478LocalFrobeniusLift
import Erdos478LocalRootReduction
import Mathlib.RingTheory.Ideal.Int

/-! Reduction of a split monic polynomial lifts each residue root through
one fixed prime ideal, including primes of inseparable reduction. -/
namespace Erdos478.MultiplicativeErasures
open NumberField Ideal Polynomial LocalWitness
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
variable (J : Ideal (𝓞 K)) [J.IsMaximal] [J.LiesOver (span {(p:ℤ)})]

theorem lift_modular_root (f : ℤ[X]) (hm : f.Monic)
    (sep : (f.map (Int.castRingHom K)).Separable) (sp : (f.map (Int.castRingHom K)).Splits)
    {y : ZMod p} (hy : (f.map (Int.castRingHom (ZMod p))).IsRoot y) :
    ∃ z : Roots (f.map (Int.castRingHom (𝓞 K))),
      Ideal.Quotient.mk J z.val=residueEmbedding J y := by
  classical
  let O := 𝓞 K
  let R := O ⧸ J
  let : Field R := Ideal.Quotient.field J
  let π := Ideal.Quotient.mk J
  let ι := residueEmbedding J (p:=p)
  let g := f.map (Int.castRingHom O)
  have same : g.map π=(f.map (Int.castRingHom (ZMod p))).map ι := by
    simp only [g,Polynomial.map_map]
    rw [Subsingleton.elim (π.comp (Int.castRingHom O)) (ι.comp (Int.castRingHom (ZMod p)))]
  have root : (g.map π).IsRoot (ι y) := by
    rw [same,IsRoot.def,eval_map_apply,hy.eq_zero,map_zero]
  have eq := (hm.map (Int.castRingHom O)).roots_map_of_card_eq_natDegree π
    (integral_root_count K f hm sep sp)
  have mem := (mem_roots ((hm.map _).map π).ne_zero).mpr root
  rw [←eq] at mem
  obtain ⟨z,hz,val⟩ := Multiset.mem_map.mp mem
  exact ⟨⟨z,Multiset.mem_toFinset.mpr hz⟩,val⟩

omit [Fact p.Prime] [J.IsMaximal] in
theorem prime_dvd_norm {z : 𝓞 K} (zero : Ideal.Quotient.mk J z=0) :
    p∣(Algebra.norm ℤ z).natAbs := by
  have d := Int.absNorm_under_dvd_absNorm J
  have under := Ideal.over_def J (span {(p:ℤ)})
  rw [←under,absNorm_span_natCast] at d
  have hp : p∣J.absNorm := by simpa using d
  have dz := absNorm_dvd_norm_of_mem (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  exact hp.trans (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr dz))

#print axioms lift_modular_root
#print axioms prime_dvd_norm
end
end Erdos478.MultiplicativeErasures
