import Erdos722SubfieldScalarRigidity

/-! Recover the unique automorphism of the scalar subfield attached to a
normalized affine pencil permutation. -/
namespace Erdos722.SublinePencils
variable {K : Type*} [Field K]

theorem scalar_intertwines {E : Subfield K} (ep : E≠⊤) (f : K ≃+ K)
    (hf : preservesLines E f.toEquiv) (a : E) : ∃ b : E,∀ x : K,f ((a:K)*x)=(b:K)*f x := by
  let D (x : K) := f ((a:K)*f.symm x)
  have add (x y : K) : D (x+y)=D x+D y := by simp [D,mul_add]
  have ray (x : K) : ∃ b : E,D x=(b:K)*x := by
    have mem : (a:K)*f.symm x ∈ line E 0 (f.symm x) := ⟨a,by simp⟩
    have im := (hf 0 (f.symm x) _).mp mem
    simpa [D,line,axis] using im
  obtain ⟨b,eq⟩ := scalar_on_all ep D add ray
  exact ⟨b,fun x ↦ by simpa [D] using eq (f x)⟩

theorem scalar_automorphism {E : Subfield K} [Finite E] (ep : E≠⊤) (f : K ≃+ K)
    (hf : preservesLines E f.toEquiv) :
    ∃! e : E ≃+* E,∀ (a : E) (x : K),f ((a:K)*x)=(e a:K)*f x := by
  classical
  choose σ hs using scalar_intertwines ep f hf
  have unique {b c : E} (h : ∀ x : K,(b:K)*f x=(c:K)*f x) : b=c :=
    Subtype.ext (by simpa using h (f.symm 1))
  let φ : E →+* E := {
    toFun := σ
    map_zero' := unique (fun x ↦ by simp [←hs])
    map_one' := unique (fun x ↦ by simp [←hs])
    map_add' := fun a b ↦ unique (fun x ↦ by simp only [←hs,Subfield.coe_add,add_mul,map_add])
    map_mul' := fun a b ↦ unique (fun x ↦ by
      calc
        (σ (a*b):K)*f x = f ((a:K)*((b:K)*x)) := by rw [←hs,Subfield.coe_mul,mul_assoc]
        _ = (σ a:K)*((σ b:K)*f x) := by rw [hs a,hs b]
        _ = ((σ a*σ b:E):K)*f x := by rw [Subfield.coe_mul,mul_assoc]) }
  let e := RingEquiv.ofBijective φ ⟨φ.injective,Finite.injective_iff_surjective.mp φ.injective⟩
  refine ⟨e,hs,?_⟩
  intro e' he'
  exact RingEquiv.ext (fun a ↦ unique (fun x ↦ (he' a x).symm.trans (hs a x)))

#print axioms scalar_intertwines
#print axioms scalar_automorphism
end Erdos722.SublinePencils
