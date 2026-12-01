import Erdos722TitsPlaneTranslations
import Erdos722QuadraticChartNorm

/-! Over a field of order 2^(2m+1), the (m+1)-st power of Frobenius
is a square root of Frobenius. Both circle systems use the same point set. -/
namespace Erdos722.OvoidSections
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem companion_design (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) :
    (design (classicalNorm (K:=K))).IsBlockDesign 3 (Fintype.card K+1) := by
  apply reversible_design _ (fun _ ↦ 0) (classical_zero θ sq) (fun _ _ h ↦ classical_reversal h)
  exact fun a b ↦ ⟨b,a,classicalNorm a b,fun x y ↦ by simpa using classical_shift a b x y⟩

theorem tits_field_power (m : ℕ) (ord : Fintype.card K=2^(2*m+1)) (x : K) :
    iterateFrobenius K 2 (m+1) (iterateFrobenius K 2 (m+1) x)=x^2 := by
  simp only [iterateFrobenius_def,←pow_mul,←pow_add]
  rw [show m+1+(m+1)=(2*m+1)+1 by omega,pow_succ,←ord,pow_mul,FiniteField.pow_card]

theorem paired_graph_designs (m : ℕ) (ord : Fintype.card K=2^(2*m+1)) :
    (design (titsNorm (iterateFrobenius K 2 (m+1)))).IsBlockDesign 3 (2^(2*m+1)+1) ∧
    (design (classicalNorm (K:=K))).IsBlockDesign 3 (2^(2*m+1)+1) := by
  have tt := suzuki_design _ (tits_field_power m ord)
  have cc := companion_design _ (tits_field_power m ord)
  rw [ord] at tt cc
  exact ⟨tt,cc⟩

omit [CharP K 2] in
theorem identical_at_infinity (N M : K → K → K) {B : Finset (Label K)} (inf : none∈B) :
    circle N B ↔ circle M B := by
  have imp (P R : K → K → K) (h : circle P B) : circle R B := by
    obtain ⟨size,c,u,v,w,rfl⟩ := h
    have wz : w=0 := (mem_cut ..).mp inf
    subst w
    refine ⟨size,c,u,v,0,?_⟩
    ext z
    rw [mem_cut,mem_cut]
    rcases z with _|⟨x,y⟩
    · rfl
    · simp [onPlane]
  exact ⟨imp N M,imp M N⟩

#print axioms companion_design
#print axioms tits_field_power
#print axioms paired_graph_designs
#print axioms identical_at_infinity
end Erdos722.OvoidSections
