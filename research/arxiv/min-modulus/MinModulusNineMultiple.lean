import MinModulusTernaryTower
/-! Cyclic moduli divisible by nine: exact occupancy in a second residue class. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking

theorem nine_multiple {M : ℕ} [NeZero M] (div : 3 ∣ M)
    {A : Finset (ZMod (3*M))} (valid : IsValidMod A) {a b : ZMod (3*M)}
    (ha : a∈A) (hb : b∈A) (ne : a≠b)
    (same : (ZMod.castHom (dvd_mul_left M 3) (ZMod M)) a =
      (ZMod.castHom (dvd_mul_left M 3) (ZMod M)) b) :
    3*(2^(A.card-2)+2^(((A.erase a).erase b).filter (fun x =>
      ZMod.castHom (div.trans (dvd_mul_left M 3)) (ZMod 3) x =
      ZMod.castHom (div.trans (dvd_mul_left M 3)) (ZMod 3) a)).card) ≤ 3*M := by
  classical
  let φ := (ZMod.castHom (dvd_mul_left M 3) (ZMod M)).toAddMonoidHom
  let ψ := (ZMod.castHom div (ZMod 3)).toAddMonoidHom
  have surj : Function.Surjective φ := ZMod.castHom_surjective (dvd_mul_left M 3)
  have sz := size_eq φ surj
  rw [ZMod.card] at sz
  have ker : kernelSize φ=3 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero M)
    (sz.symm.trans (Nat.mul_comm 3 M))
  have H := tower_bound valid ha hb ne φ surj ker same ψ (ZMod.castHom_surjective div)
  have trans (x : ZMod (3*M)) : ψ (φ x) = (ZMod.castHom (div.trans (dvd_mul_left M 3)) (ZMod 3)) x := by
    obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective x
    change ZMod.castHom div (ZMod 3) (ZMod.castHom (dvd_mul_left M 3) (ZMod M) (i:ZMod (3*M)))=_
    simp only [map_natCast]
  simpa only [trans] using H

#print axioms Arxiv.«2607.08366».SubgroupPacking.nine_multiple
end Arxiv.«2607.08366».SubgroupPacking
