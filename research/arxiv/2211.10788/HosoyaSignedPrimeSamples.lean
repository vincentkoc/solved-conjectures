import HosoyaSignedPrimeTailEstimate
import HosoyaJointPrimeSupport

/-! Gcd tests with independent integer shifts at one prime input. -/
namespace Arxiv.«2211.10788».SignedPrimeGcd
open Finset Filter Topology SignedPrimeTails ShiftedGcdLaw CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

structure Test where
  c : ℤ
  b : ℕ
  d : ℕ
  k : ℕ
  deriving DecidableEq

def translate (A : ℕ) (t : Test) : JointPrimeGcd.Test :=
  ⟨translatedSeed A t.c,translatedOffset A t.c t.b t.d,t.d,t.k⟩

def family (F : Finset Test) (A : ℕ) := F.image (translate A)
def good (F : Finset Test) := ∀ t∈F,0<t.d ∧ 0<t.k
def hit (F : Finset Test) (p : ℕ) := ∀ t∈F,signedValue t.c t.b t.d p=t.k
def localHit (F : Finset Test) (A p : ℕ) := ∀ t∈F,A.gcd (signedValue t.c t.b t.d p)=t.k
def seeds (F : Finset Test) (x : ℕ) := x.primesLE.filter (hit F)
def localSeeds (F : Finset Test) (A x : ℕ) := x.primesLE.filter (localHit F A)
def localUnits (F : Finset Test) (A : ℕ) := (reduced A).filter (localHit F A)
def frequency (F : Finset Test) (x : ℕ) : ℝ := (seeds F x).card/(x.primeCounting:ℝ)

theorem family_good {F : Finset Test} (ok : good F) (A : ℕ) : JointPrimeGcd.good (family F A) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  exact ok s hs

theorem local_translate (F : Finset Test) {A M : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (dv : M∣A) (p : ℕ) :
    localHit F M p ↔ JointPrimeGcd.localHit (family F A) M p := by
  have eq (t : Test) : M.gcd (signedValue t.c t.b t.d p) =
      clipped M (translate A t).c (translate A t).r t.d p := by
    have h := congrArg (Nat.gcd M) (clipped_translate ap ret t.c t.b t.d p)
    simpa only [clipped,←Nat.gcd_assoc,Nat.gcd_eq_left dv,translate] using h
  constructor
  · intro h t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (eq s).symm.trans (h s hs)
  · intro h t ht
    exact (eq t).trans (h _ (mem_image_of_mem _ ht))

theorem local_frequency (bv : BombieriVinogradov) (F : Finset Test) {A : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) :
    ∃ z : ℝ,Tendsto (fun x : ℕ => ((localSeeds F A x).card:ℝ)/x.primeCounting) atTop (𝓝 z) := by
  have eq (x : ℕ) : localSeeds F A x=JointPrimeGcd.localSeeds (family F A) A x := by
    ext p
    simp only [localSeeds,JointPrimeGcd.localSeeds,mem_filter]
    exact and_congr_right (fun _ => local_translate F ap ret dvd_rfl p)
  simp only [eq]
  exact JointPrimeGcd.local_frequency bv _ ap

#print axioms local_translate
#print axioms local_frequency
end
end Arxiv.«2211.10788».SignedPrimeGcd
