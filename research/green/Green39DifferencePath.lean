import Green39SeparatedIntervals
import Green39IndependentSliceProbability

/-! # A missing cyclic difference gives a separated subset of a path -/

open Finset Green39SeparatedIntervals Green39SliceExtensions Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39DifferencePath

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) :=
  fun a b => Classical.propDecidable (a=b)

private def coordinate {p : ℕ} [Fact p.Prime] (x : ZMod p) (nz : x≠0) : ZMod p ↪ ℕ :=
  ⟨fun a => (x⁻¹*a).val, fun _ _ eq => mul_left_cancel₀ (inv_ne_zero nz) (ZMod.val_injective p eq)⟩

theorem compressed_count {p : ℕ} [Fact p.Prime] (x : ZMod p) (nz : x≠0) (k : ℕ) :
    (good (fun A : Finset (ZMod p) => x∉A-A) k).card ≤ (p+1-k).choose k := by
  classical
  let e := coordinate x nz
  apply le_trans _ (path_count p k)
  apply card_le_card_of_injOn (Finset.map e) _ (map_injective e).injOn
  intro A hA
  obtain ⟨size,miss⟩ := mem_good.mp hA
  apply path_mem.mpr ⟨?_,by simpa using size,?_⟩
  · intro j hj
    obtain ⟨a,_,rfl⟩ := mem_map.mp hj
    exact mem_range.mpr (ZMod.val_lt _)
  · intro j hj hj1
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    obtain ⟨b,hb,h⟩ := mem_map.mp hj1
    change (x⁻¹*b).val = (x⁻¹*a).val+1 at h
    have scaled := congrArg (fun v : ℕ => (v : ZMod p)) h
    simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at scaled
    have eq := congrArg (fun v => x*v) scaled
    simp only [mul_add,mul_one,←mul_assoc,mul_inv_cancel₀ nz,one_mul] at eq
    exact miss (mem_sub.mpr ⟨b,hb,a,ha,by rw [eq];abel⟩)

#print axioms compressed_count

end Green39DifferencePath
