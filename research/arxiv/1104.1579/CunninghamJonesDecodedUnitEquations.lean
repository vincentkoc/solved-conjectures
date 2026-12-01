import CunninghamJonesUnitSolutionTuples
import CunninghamJonesUnitFactorExtraction
import CunninghamJonesUnitParameterDecoder
/-! Recover exactly the exceptional parameters from nondegenerate equations fixed by the degree. -/
namespace CunninghamChain.JonesUnitEquations
open Finset Polynomial
open scoped Polynomial Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def factorBank (j : ℕ) (A : ℤ[X]) : Prop :=
  A.Monic ∧ 0<A.natDegree ∧ A.natDegree≤j/2 ∧
  ∃ (hj : 0<j) (hd : A.natDegree<j) (u : Finset (Node j)),
    u⊆sample hj A.natDegree hd ∧ u.Nonempty ∧ ∃ v : Node j→Tower j,
      equation (sample hj A.natDegree hd) u v ∧ ∀ i∈u,v i=value A i

def passes (j : ℕ) (A : ℤ[X]) : Prop :=
  let t:=exponentOf A j
  Odd t ∧ 3≤t ∧ j≠t ∧ jonesSumPolynomial 0 j %ₘ A=C (-(jonesConstant t:ℤ))

def exceptions (j : ℕ) : Set ℕ :=
  {t | Odd t ∧ 3≤t ∧ j≠t ∧ ¬Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))}

theorem exact_decoding {j : ℕ} (hj : 0<j) :
    exceptions j=(fun A=>exponentOf A j) '' {A : ℤ[X] | factorBank j A ∧ passes j A} := by
  ext t
  constructor
  · rintro ⟨odd,ge,ne,red⟩
    obtain ⟨A,B,ma,_,fac,pos,half⟩:=(short_split hj).mp red
    have hd : A.natDegree<j:=by omega
    have dv : A∣jonesSumPolynomial (jonesConstant t) j:=⟨B,fac.symm⟩
    have et:=read_exponent odd ma pos dv
    obtain ⟨u,us,un,v,uv,m⟩:=extract_tuple hj odd ma fac hd
    refine ⟨A,⟨⟨ma,pos,half,hj,hd,u,us,un,v,uv,m⟩,?_⟩,et⟩
    dsimp only [passes];rw [et]
    exact ⟨odd,ge,ne,(remainder_constant ma pos ..).mp dv⟩
  · rintro ⟨A,⟨⟨ma,pos,half,_⟩,pass⟩,rfl⟩
    obtain ⟨odd,ge,ne,rem⟩:=pass
    have dv:=(remainder_constant ma pos ..).mpr rem
    obtain ⟨B,e⟩:=dv
    have mb:=ma.of_mul_monic_left (e ▸ (jonesSumPolynomial_shape _ _).2 hj)
    exact ⟨odd,ge,ne,(short_split hj).mpr ⟨A,B,ma,mb,e.symm,pos,half⟩⟩

/-- Once a nonempty support and one tuple have been selected, at most one monic
factor of degree below the fibre degree can produce that tuple. -/
theorem unique_decoding {j : ℕ} (hj : 0<j) {u : Finset (Node j)} (ne : u.Nonempty)
    {v : Node j→Tower j} {A B : ℤ[X]} (da : A.natDegree<j) (db : B.natDegree<j)
    (a : ∀ i∈u,v i=value A i) (b : ∀ i∈u,v i=value B i) : A=B := by
  obtain ⟨i,hi⟩:=ne
  exact evaluation_determines_factor hj da db i ((a i hi).symm.trans (b i hi))

#print axioms exact_decoding
#print axioms unique_decoding
end
end CunninghamChain.JonesUnitEquations
