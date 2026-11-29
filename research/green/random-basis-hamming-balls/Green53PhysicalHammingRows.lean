import Green53PinnedHammingRows

/-! # Hamming distance in distinct binary coordinate systems -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2
variable {n K : ℕ}

def readings (b : Fin K → Cube n ≃ₗ[F] Cube n) (z : Fin K × Fin n) : Cube n →ₗ[F] F :=
  (LinearMap.proj z.2).comp (b z.1).toLinearMap

def pins (P : Finset (Fin n)) : Finset (Fin K × Fin n) := univ ×ˢ P
def unpinned (P : Finset (Fin n)) (i : Fin K) : Finset (Fin K × Fin n) := {i} ×ˢ Pᶜ

theorem separate_rows (P : Finset (Fin n)) (i : Fin K) : Disjoint (pins P) (unpinned P i) := by
  rw [Finset.disjoint_left]
  intro j h₁ h₂
  exact (mem_compl.mp (mem_product.mp h₂).2) (mem_product.mp h₁).2

theorem outside_count (b : Fin K → Cube n ≃ₗ[F] Cube n) (P : Finset (Fin n))
    (c : Fin K → Cube n) (x : Cube n)
    (pinned : x ∈ cylinder (readings b) (pins P) (fun z => c z.1 z.2+1)) (i : Fin K) :
    (agreeing_bits (readings b) (unpinned P i) (fun z => c z.1 z.2) x).card +
      hammingDist (b i x) (c i) = n := by
  classical
  let A := univ.filter fun j => b i x j = c i j
  have fixed : ∀ z ∈ (pins P : Finset (Fin K × Fin n)), readings b z x = c z.1 z.2+1 := by
    simpa only [cylinder,mem_filter,mem_univ,true_and] using pinned
  have missed (j : Fin n) (hj : j ∈ P) : b i x j ≠ c i j := by
    have h := fixed (i,j) (mem_product.mpr ⟨mem_univ _,hj⟩)
    change b i x j = c i j + 1 at h
    rw [h]
    simp
  have eqn : agreeing_bits (readings b) (unpinned P i) (fun z => c z.1 z.2) x =
      A.image (Prod.mk i) := by
    ext ⟨l,j⟩
    simp only [agreeing_bits,unpinned,mem_filter,mem_product,mem_singleton,
      mem_compl,mem_image,A,mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl,_⟩,h⟩
      exact ⟨j,h,rfl,rfl⟩
    · rintro ⟨a,ha,rfl,rfl⟩
      exact ⟨⟨rfl,fun h => missed a h ha⟩,ha⟩
  rw [eqn,card_image_of_injective _ (fun j k h => congrArg Prod.snd h)]
  simpa [A,hammingDist] using
    (card_filter_add_card_filter_not (s:=(univ : Finset (Fin n))) (p:=fun j => b i x j=c i j))

end Green53BasisHoles

#print axioms Green53BasisHoles.readings
#print axioms Green53BasisHoles.pins
#print axioms Green53BasisHoles.unpinned
#print axioms Green53BasisHoles.separate_rows
#print axioms Green53BasisHoles.outside_count
