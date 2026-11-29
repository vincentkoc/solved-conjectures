import Green51SlopeSecondMoment

/-! # Distribution of quotient pair counts under a field-slope lift -/

open Finset
open scoped Classical
namespace Green51FibreLaws
open Green51SlopeFibres
local notation "F" => ZMod 2

/-- Total of an arbitrary nonnegative integer test on the unordered pair counts. -/
def weighted {I G : Type*} [Fintype I] [DecidableEq I] [Add G] [Fintype G] [DecidableEq G]
    (f : I → G) (test : ℕ → ℕ) : ℕ := ∑ w, test (mass f w / 2)

variable {I G K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Module F G] [DecidableEq G]
  [Fintype G] [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem weighted_lift (f : I → G) (s : I ↪ K) (origin : mass f 0=2) (test : ℕ → ℕ) :
    let q := Fintype.card K
    let b := Fintype.card I*(q-1)
    weighted (lineLabel f s) test+b*test 1=q^2*weighted f test+b*test (1+q/2) := by
  let q := Fintype.card K
  let spots := spikes (G:=G) s
  have point (z : G×K×K) : test (mass (lineLabel f s) z/2)+(if z∈spots then test 1 else 0) =
      test (mass f z.1/2)+(if z∈spots then test (1+q/2) else 0) := by
    rcases z with ⟨w,u,v⟩
    simp only [mass_lift,spots,spike_mem]
    by_cases active : w=0 ∧ u≠0 ∧ ∃ i,s i*u=v
    · rw [if_pos active,if_pos active,if_pos active,active.1,origin]
      rw [show (2+Fintype.card K)/2=1+q/2 by dsimp [q];omega]
      simp [add_comm]
    · simp [active]
  have rep : (∑ z:G×K×K,test (mass f z.1/2)) = q^2*weighted f test := by
    simp [Fintype.sum_prod_type,weighted,q,pow_two,mul_sum,Nat.mul_assoc]
  have sp (v : ℕ) : (∑ z:G×K×K,if z∈spots then v else 0)=Fintype.card I*(q-1)*v := by
    rw [←sum_filter];simp [spots,spike_count,q]
  have eq := Finset.sum_congr (s₁:= (univ:Finset (G×K×K))) rfl (fun z _ => point z)
  simpa only [sum_add_distrib,sp,rep,weighted,q] using eq

variable {J H : Type*} [Fintype J] [DecidableEq J] [AddCommGroup H] [Fintype H] [DecidableEq H]

omit [Module F G] in
theorem weighted_transport (e : J ≃ I) (E : G ≃+ H) (f : I → G) (test : ℕ → ℕ) :
    weighted (fun j => E (f (e j))) test=weighted f test := by
  rw [weighted,←E.toEquiv.sum_comp]
  simp [weighted,mass_transport]

end Green51FibreLaws
#print axioms Green51FibreLaws.weighted_lift
#print axioms Green51FibreLaws.weighted_transport
