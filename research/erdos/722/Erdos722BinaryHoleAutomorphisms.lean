import Erdos722PuncturedQuadruplePartition
import Erdos722ReciprocalAdditiveMaps

/-! The normalized stabilizer of the binary hole relation. -/

namespace Erdos722.HoleGeometry
open OnePoint Matrix Finset
variable {K : Type*} [Field K] [DecidableEq K]

/-- An ambient permutation carrying each hole and all its blocks together. -/
def preservesHoles (u : Equiv.Perm (OnePoint K)) : Prop :=
  ∀ (t : OnePoint K) (B : Finset (OnePoint K)), centered (u t) (B.map u.toEmbedding) ↔ centered t B

theorem preserves_projective (g : GL (Fin 2) K) : preservesHoles (K:=K) (MulAction.toPerm g) :=
  centered_move g

theorem preserves_trans {u v : Equiv.Perm (OnePoint K)}
    (hu : preservesHoles u) (hv : preservesHoles v) : preservesHoles (u.trans v) := by
  intro t B
  have emb : (u.trans v).toEmbedding = u.toEmbedding.trans v.toEmbedding := by ext; rfl
  rw [emb, ← Finset.map_map]
  exact (hv (u t) (B.map u.toEmbedding)).trans (hu t B)

/-- Restrict a permutation fixing infinity to the affine line. -/
noncomputable def affinePart (u : Equiv.Perm (OnePoint K)) (hi : u ∞ = ∞) : Equiv.Perm K := by
  let f (x : K) := coord (u (↑x : OnePoint K))
  have he (x : K) : ((f x : K) : OnePoint K) = u (↑x : OnePoint K) := by
    cases h : u (↑x : OnePoint K) with
    | coe y => simp [f,h,coord]
    | infty => exact ((coe_ne_infty x) (u.injective (h.trans hi.symm))).elim
  apply Equiv.ofBijective f
  constructor
  · intro x y hh
    exact coe_eq_coe.mp (u.injective ((he x).symm.trans ((congrArg OnePoint.some hh).trans (he y))))
  · intro y
    obtain ⟨p,hp⟩ := u.surjective (↑y : OnePoint K)
    cases p with
    | infty => exact ((infty_ne_coe y) (hi.symm.trans hp)).elim
    | coe x => exact ⟨x, coe_eq_coe.mp ((he x).trans hp)⟩

omit [DecidableEq K] in
theorem affinePart_apply (u : Equiv.Perm (OnePoint K)) (hi : u ∞ = ∞) (x : K) :
    u (↑x : OnePoint K) = ↑(affinePart u hi x) := by
  change u (↑x : OnePoint K) = ↑(coord (u (↑x : OnePoint K)))
  cases h : u (↑x : OnePoint K) with
  | infty => exact ((coe_ne_infty x) (u.injective (h.trans hi.symm))).elim
  | coe y => rfl

local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

private def finiteQuartet (x y z : K) : Finset (OnePoint K) :=
  {((0:K):OnePoint K), (x:OnePoint K), (y:OnePoint K), (z:OnePoint K)}

private theorem flat_finite {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    flat (finiteQuartet x y z) ↔ x+y+z=0 := by
  simp [flat, finiteQuartet, hx.symm, hy.symm, hz.symm, hxy, hxz, hyz, coord, add_assoc]

theorem affinePart_add [CharP K 2] (u : Equiv.Perm (OnePoint K)) (hi : u ∞ = ∞)
    (hz : u (↑(0:K)) = ↑(0:K)) (hu : preservesHoles u) (x y : K) :
    affinePart u hi (x+y) = affinePart u hi x + affinePart u hi y := by
  let f := affinePart u hi
  have f0 : f 0 = 0 := coe_eq_coe.mp ((affinePart_apply u hi 0).symm.trans hz)
  change f (x+y) = f x + f y
  by_cases h0 : x = 0
  · simp [h0,f0]
  by_cases h1 : y = 0
  · simp [h1,f0]
  by_cases he : x = y
  · simp [he, CharTwo.add_self_eq_zero, f0]
  have hn : x+y ≠ 0 := fun h ↦ he (CharTwo.add_eq_zero.mp h)
  have hx : x ≠ x+y := fun h ↦ h1 (add_left_cancel (a:=x) (by simpa using h.symm))
  have hy : y ≠ x+y := fun h ↦ h0 (add_right_cancel (b:=y) (by simpa using h.symm))
  have hb := (flat_finite h0 h1 hn he hx hy).mpr (CharTwo.add_self_eq_zero (x+y))
  have him := (hu ∞ _).mpr ((centered_infty _).mpr hb)
  rw [hi, centered_infty] at him
  have im : (finiteQuartet x y (x+y)).map u.toEmbedding = finiteQuartet (f x) (f y) (f (x+y)) := by
    simp only [finiteQuartet,map_insert,map_singleton,Equiv.coe_toEmbedding, hz, affinePart_apply u hi]
    rfl
  rw [im] at him
  have fne {a : K} (ha : a ≠ 0) : f a ≠ 0 := f0 ▸ f.injective.ne ha
  exact (CharTwo.add_eq_zero.mp ((flat_finite (fne h0) (fne h1) (fne hn)
    (f.injective.ne he) (f.injective.ne hx) (f.injective.ne hy)).mp him)).symm

/-- Restriction of a hole-preserving permutation fixing zero and infinity. -/
noncomputable def affineAddEquiv [CharP K 2] (u : Equiv.Perm (OnePoint K)) (hi : u ∞ = ∞)
    (h0 : u (↑(0:K)) = ↑(0:K)) (hu : preservesHoles u) : K ≃+ K where
  toEquiv := affinePart u hi
  map_add' := affinePart_add u hi h0 hu

#print axioms preserves_trans
#print axioms affinePart_add
#print axioms affineAddEquiv
end Erdos722.HoleGeometry
