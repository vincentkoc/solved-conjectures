import MinModulusAnchoredSubsetSums
/-! Translation of the canonical multiplicity condition and its counting identities. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]

def shifted (A : Finset (G N)) (a : G N) := A.image (·-a)

theorem shift_card (A : Finset (G N)) (a : G N) : (shifted A a).card=A.card :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

theorem shift_valid {A : Finset (G N)} (valid : IsValidMod A) (a : G N) : IsValidMod (shifted A a) := by
  classical
  intro m count weighted z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  have sum (f : G N → G N) : ∑ x ∈ shifted A a,f x=∑ x∈A,f (x-a) :=
    sum_image (fun _ _ _ _ h => sub_left_inj.mp h)
  have C : ∑ x∈A,m (x-a)=A.card := by
    rw [shift_card] at count
    rwa [shifted,sum_image (fun _ _ _ _ h => sub_left_inj.mp h)] at count
  have W : ∑ x∈A,(m (x-a):G N)*x=∑ x∈A,x := by
    have e := weighted
    rw [sum (fun x => (m x:G N)*x),sum (fun x => x)] at e
    simp only [id_eq,mul_sub,sum_sub_distrib,←sum_mul,sum_const,nsmul_eq_mul] at e
    have cast : ∑ x∈A,(m (x-a):G N)=(A.card:G N) := by rw [←Nat.cast_sum,C]
    rw [cast] at e
    exact sub_left_inj.mp e
  exact valid _ C W b hb

theorem zero_mem {A : Finset (G N)} {a : G N} (ha : a∈A) : 0∈shifted A a :=
  mem_image.mpr ⟨a,ha,sub_self a⟩

#print axioms Arxiv.«2607.08366».SubgroupPacking.shift_card
#print axioms Arxiv.«2607.08366».SubgroupPacking.shift_valid
#print axioms Arxiv.«2607.08366».SubgroupPacking.zero_mem
end Arxiv.«2607.08366».SubgroupPacking
