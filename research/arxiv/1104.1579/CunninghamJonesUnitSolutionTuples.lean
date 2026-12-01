import CunninghamJonesUnitInterpolationNodes
import CunninghamJonesNondegenerateFactorUnits
import CunninghamJonesPrimeSupportUnits
/-! Fixed unit equations whose solutions encode the possible monic factors at a given degree. -/
namespace CunninghamChain.JonesUnitEquations
open Finset Polynomial
open scoped Polynomial Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def value {j : ℕ} (A : ℤ[X]) (v : Node j) : Tower j := aeval (point v) A

def equation {j : ℕ} (s u : Finset (Node j)) (v : Node j→Tower j) : Prop :=
  (∀ i∈u,SupportedUnit (v i)) ∧ (∀ i∉u,v i=1) ∧
  (∑ i∈u,weight s point i*v i)=1 ∧ Nonvanishing u (fun i=>weight s point i*v i)

theorem weight_ne_zero {j : ℕ} {s : Finset (Node j)} {i : Node j} (hi : i∈s) :
    weight s point i≠0 := weight_nonzero (point_injective j).injOn hi

theorem extract_tuple {j t : ℕ} (hj : 0<j) (odd : Odd t) {A B : ℤ[X]}
    (ma : A.Monic) (fac : A*B=jonesSumPolynomial (jonesConstant t) j)
    (d : A.natDegree<j) :
    let s:=sample hj A.natDegree d
    ∃ u⊆s,u.Nonempty ∧ ∃ v : Node j→Tower j,equation s u v ∧ ∀ i∈u,v i=value A i := by
  let s:=sample hj A.natDegree d
  let P:=A.map (algebraMap ℤ (Tower j))
  have mono : P.Monic:=ma.map _
  have size : s.card=P.natDegree+1 := by rw [ma.natDegree_map];exact sample_size ..
  obtain ⟨u,sub,non,one,nv⟩:=unit_interpolation mono ((point_injective j).injOn (s:=s)) size
  let v:=fun i=>if i∈u then value A i else 1
  have matchv (i) (hi : i∈u) : v i=P.eval (point i) := by simp [v,hi,value,P,eval_map,aeval_def]
  refine ⟨u,sub,non,v,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    dsimp only [v];rw [if_pos hi]
    exact factor_unit hj odd (node_eq_int i) fac
  · intro i hi;simp [v,hi]
  · exact (sum_congr rfl fun i hi=>congrArg (weight s point i * ·) (matchv i hi)).trans one
  · intro a au ne
    rw [sum_congr rfl (fun i (hi : i∈a)=>congrArg (weight s point i * ·) (matchv i (au hi)))]
    exact nv a au ne
  · intro i hi;simp [v,hi]

theorem evaluation_determines_factor {j : ℕ} (hj : 0<j) {A B : ℤ[X]} (da : A.natDegree<j)
    (db : B.natDegree<j) (i : Node j) (e : value A i=value B i) : A=B := by
  let f:=algebraMap ℤ ℚ
  apply Polynomial.map_injective f (Int.cast_injective (α:=ℚ))
  apply recover_factor hj (node_eq i)
  · exact (natDegree_map_le ..).trans_lt da
  · exact (natDegree_map_le ..).trans_lt db
  · simpa only [f,value,point,aeval_map_algebraMap] using e

#print axioms extract_tuple
#print axioms evaluation_determines_factor
end
end CunninghamChain.JonesUnitEquations
