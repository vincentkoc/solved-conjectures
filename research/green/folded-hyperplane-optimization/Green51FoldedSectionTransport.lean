import Green51MixedAddressRows
import Green51CircuitCosetSections
import Green51CircuitSectionMass

/-! # Realizing and recovering arbitrary prescribed cube sections -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51CircuitQuantization Green53ParityThreshold Module
open scoped Classical
namespace Green51FoldedBalance

noncomputable def assemble {n t h : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n)
    (A : Cube t → Finset (Cube h)) := (univ.filter (fun p : Cube t × Cube h => p.2∈A p.1)).map e.toEquiv.toEmbedding

theorem membership {n t h : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n)
    (A : Cube t → Finset (Cube h)) (x : Cube t) (y : Cube h) :
    e (x,y)∈assemble e A ↔ y∈A x := by simp [assemble]

theorem sections {n t h : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n)
    (A : Cube t → Finset (Cube h)) (x : Cube t) : sectionAt e (assemble e A) x=A x := by
  ext y; simp [sectionAt,membership]

theorem assemble_volume {n t h : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n) (A : Cube t → Finset (Cube h)) :
    (assemble e A).card=∑ x, (A x).card := by
  simpa only [sections] using (Green51SharpLoss.section_mass e (assemble e A)).symm

theorem assemble_direction {n t h : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n) (A : Cube t → Finset (Cube h)) (v : Cube h) :
    (representatives (assemble e A) (e (0,v))).card=∑ x, (representatives (A x) v).card := by
  simpa only [sections] using (Green51SharpLoss.section_pairs e (assemble e A) v).symm

end Green51FoldedBalance

#print axioms Green51FoldedBalance.assemble
#print axioms Green51FoldedBalance.membership
#print axioms Green51FoldedBalance.sections
#print axioms Green51FoldedBalance.assemble_volume
#print axioms Green51FoldedBalance.assemble_direction
