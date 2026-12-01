import CunninghamJonesCyclicDegreeSplit

/-! Degree residues for repunit divisors when one cyclotomic constituent
is irreducible and all the other roots have large Frobenius orbit factors. -/
namespace CunninghamChain.CyclicJones
open Polynomial Finset
open scoped Polynomial

theorem semiprime_residues {p j a b k : ℕ} [Fact p.Prime] (jp : 0<j)
    (ab : a≠b) (aj : a≠j) (bj : b≠j)
    (ds : j.divisors.erase 1={a,b,j}) (ca : p.Coprime a) (cb : p.Coprime b) (cj : p.Coprime j)
    (full : orderOf (p:ZMod a)=a.totient)
    (ob : k∣orderOf (p:ZMod b)) (oj : k∣orderOf (p:ZMod j))
    {F : (ZMod p)[X]} (dv : F∣∑ i ∈ range j, (X:(ZMod p)[X])^i) :
    F.natDegree ≡ 0 [MOD k] ∨ F.natDegree ≡ a.totient [MOD k] := by
  let C (d : ℕ) := cyclotomic d (ZMod p)
  have prod : F∣C a*(C b*C j) := by
    rw [←prod_cyclotomic_eq_geom_sum jp,ds] at dv
    simpa [C,ab,aj,bj] using dv
  obtain ⟨f,g,df,dg,eq⟩ := exists_dvd_and_dvd_of_dvd_mul prod
  obtain ⟨u,v,du,dv,uv⟩ := exists_dvd_and_dvd_of_dvd_mul dg
  have da := cyclotomic_divisor_degree ca df
  have db := ob.trans (cyclotomic_divisor_degree cb du)
  have dj := oj.trans (cyclotomic_divisor_degree cj dv)
  rw [full] at da
  have cap := natDegree_le_of_dvd df (cyclotomic_ne_zero a (ZMod p))
  rw [show (C a).natDegree=a.totient from natDegree_cyclotomic ..] at cap
  have small : f.natDegree=0 ∨ f.natDegree=a.totient := by
    by_cases z : f.natDegree=0
    · exact Or.inl z
    · exact Or.inr (le_antisymm cap (Nat.le_of_dvd (Nat.pos_of_ne_zero z) da))
  have nf := ne_zero_of_dvd_ne_zero (cyclotomic_ne_zero a (ZMod p)) df
  have nu := ne_zero_of_dvd_ne_zero (cyclotomic_ne_zero b (ZMod p)) du
  have nv := ne_zero_of_dvd_ne_zero (cyclotomic_ne_zero j (ZMod p)) dv
  rw [eq,uv,natDegree_mul nf (mul_ne_zero nu nv),natDegree_mul nu nv]
  have zero := Nat.modEq_zero_iff_dvd.mpr (dvd_add db dj)
  rcases small with h|h
  · exact Or.inl (by simpa [h] using zero)
  · exact Or.inr (by simpa [h] using zero.add_left a.totient)

#print axioms semiprime_residues
end CunninghamChain.CyclicJones
