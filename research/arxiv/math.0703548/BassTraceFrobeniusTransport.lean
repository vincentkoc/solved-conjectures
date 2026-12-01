import BassTraceClassVector
import BassTraceAdditivePower

/-! Frobenius transports a finite trace vector along the power map on conjugacy classes. -/

set_option pp.fullNames true

namespace Arxiv.«math.0703548».PrimeCycles

variable {R G : Type*} [CommRing R] [Group G] {p : ℕ} [Fact p.Prime] [CharP R p]

def classPower (k : ℕ) : ConjClasses G → ConjClasses G :=
  Quotient.map (· ^ k) (fun _ _ h => IsConj.pow k h)

@[simp] theorem classPower_mk (k : ℕ) (g : G) :
    classPower k (ConjClasses.mk g) = ConjClasses.mk (g^k) := rfl

noncomputable def transport (p : ℕ) [Fact p.Prime] [CharP R p] :
    (ConjClasses G →₀ R) →+ (ConjClasses G →₀ R) :=
  (Finsupp.mapDomain.addMonoidHom (classPower p)).comp
    (Finsupp.mapRange.addMonoidHom (frobenius R p).toAddMonoidHom)

@[simp] theorem transport_single (c : ConjClasses G) (r : R) :
    transport p (Finsupp.single c r) = Finsupp.single (classPower p c) (r^p) := by
  simp [transport,Finsupp.mapRange_single,Finsupp.mapDomain_single, frobenius_def]

noncomputable def tracedPower {S C : Type*} [Ring S] (T : S →+ (C →₀ R))
    (cyc : ∀ a b, T (a*b) = T (b*a)) (p : ℕ) [Fact p.Prime] [CharP R p] :
    S →+ (C →₀ R) where
  toFun x := T (x^p)
  map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_add' a b := by
    ext c
    let L := (Finsupp.applyAddHom c).comp T
    exact trace_add_pow Fact.out L (fun a b => congrArg (fun u : C →₀ R => u c) (cyc a b)) a b

theorem classVector_power (x : MonoidAlgebra R G) :
    classVector (x^p) = transport p (classVector x) := by
  have eq : tracedPower classVector classVector_cyclic p = (transport p).comp
      (classVector : MonoidAlgebra R G →+ _) := by
    apply MonoidAlgebra.addMonoidHom_ext
    intro g r
    change classVector (MonoidAlgebra.single g r ^p) = transport p (classVector _)
    simp
  exact DFunLike.congr_fun eq x

#print axioms Arxiv.«math.0703548».PrimeCycles.classPower_mk
#print axioms Arxiv.«math.0703548».PrimeCycles.transport_single
#print axioms Arxiv.«math.0703548».PrimeCycles.classVector_power
end Arxiv.«math.0703548».PrimeCycles
