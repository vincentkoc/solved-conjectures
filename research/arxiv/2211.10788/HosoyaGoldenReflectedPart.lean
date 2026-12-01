import HosoyaGoldenTraceLattice

/-! Reflect the polynomial terms above the middle degree by golden conjugation.
The normalized reflected polynomial is a fixed real translate of a rational lattice. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open HosoyaRadicalClasses Polynomial Filter
noncomputable section

def orbit (n : ℕ) : Golden := phi^(2*n)

theorem orbit_pos (n : ℕ) : 0 < realPlace (orbit n) := by
  simp only [orbit,map_pow,real_phi]
  positivity [Real.goldenRatio_pos]

theorem orbit_ne (n : ℕ) : orbit n≠0 := by
  intro z
  simpa [z] using orbit_pos n

theorem orbit_grows : Tendsto (fun n => realPlace (orbit n)) atTop atTop := by
  simp only [orbit,pow_mul,map_pow,real_phi]
  exact tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ Real.one_lt_goldenRatio (by decide : 2≠0))

theorem star_orbit (n : ℕ) : star (orbit n)=(orbit n)⁻¹ := by
  apply (inv_eq_of_mul_eq_one_right ?_).symm
  have prod : phi*star phi = -1 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    norm_num [QuadraticAlgebra.norm_def,phi]
  simp only [orbit,star_pow,←mul_pow,prod,pow_mul]
  norm_num

def normalized (r : ℕ) (p : Golden[X]) (n : ℕ) : ℝ :=
  realPlace (p.eval (orbit n)/(orbit n)^r)

def Reflects (r : ℕ) (q : Golden[X]) : Prop :=
  ∃ B : Golden[X], ∃ f : ℕ → ℝ, ∃ c : ℝ, inLattice f ∧
    (∀ n, normalized r B n=f n+c) ∧ ∀ i, r ≤ i → (q-B).coeff i=0

theorem reflect_zero (r : ℕ) : Reflects r 0 :=
  ⟨0,fun _ => 0,0,⟨1,by decide,fun _ => ⟨0,by simp⟩⟩,by simp [normalized],by simp⟩

theorem reflect_add {r : ℕ} {p q : Golden[X]} (hp : Reflects r p) (hq : Reflects r q) :
    Reflects r (p+q) := by
  obtain ⟨B,f,c,lat,ev,low⟩ := hp
  obtain ⟨C,g,d,lg,eg,lo⟩ := hq
  refine ⟨B+C,fun n => f n+g n,c+d,lattice_add lat lg,?_,?_⟩
  · intro n
    rw [show normalized r (B+C) n=normalized r B n+normalized r C n by
      simp [normalized,add_div],ev,eg]
    ring
  · intro i hi
    rw [show p+q-(B+C)=(p-B)+(q-C) by ring,coeff_add,low i hi,lo i hi,add_zero]

theorem reflect_monomial {r k : ℕ} (hk : k≤2*r) (a : Golden) :
    Reflects r (monomial k a) := by
  rcases lt_trichotomy k r with less|eq|more
  · refine ⟨0,fun _ => 0,0,⟨1,by decide,fun _ => ⟨0,by simp⟩⟩,by simp [normalized],?_⟩
    intro i hi
    simp [coeff_monomial,show k≠i by omega]
  · subst k
    refine ⟨monomial r a,fun _ => 0,realPlace a,⟨1,by decide,fun _ => ⟨0,by simp⟩⟩,?_,by simp⟩
    intro n
    simp [normalized,eval_monomial,orbit_ne]
  · let B := monomial k a + monomial (2*r-k) (star a)
    let f := fun n => traceReal (a*(orbit n)^(k-r))
    have lat : inLattice f := by
      simpa only [f,orbit,←pow_mul] using lattice_comp (trace_lattice a) (fun n => (2*n)*(k-r))
    refine ⟨B,f,0,lat,?_,?_⟩
    · intro n
      let T := orbit n
      have tn : T≠0 := orbit_ne n
      have a₁ : T^k/T^r=T^(k-r) := by
        rw [div_eq_iff (pow_ne_zero _ tn),←pow_add,show k-r+r=k by omega]
      have a₂ : T^(2*r-k)/T^r=(T^(k-r))⁻¹ := by
        field_simp [tn]
        rw [←pow_add,show 2*r-k+(k-r)=r by omega]
      have st : star T = T⁻¹ := star_orbit n
      change realPlace (B.eval T/T^r)=traceReal (a*T^(k-r))+0
      simp only [B,eval_add,eval_monomial,add_div,mul_div_assoc,a₁,a₂,add_zero,traceReal,
        star_mul,star_pow,st,inv_pow,map_add]
      rw [mul_comm (T^(k-r))⁻¹]
    · intro i hi
      have h : 2*r-k≠i := by omega
      simp [B,coeff_monomial,h]

theorem reflect_polynomial {r : ℕ} (q : Golden[X]) (deg : q.natDegree ≤ 2*r) :
    Reflects r q := by
  suffices all : ∀ A : Finset ℕ, (∀ i∈A, i≤2*r) → Reflects r (∑ i ∈ A,monomial i (q.coeff i)) by
    rw [q.as_sum_range]
    exact all _ (fun i hi => le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) deg)
  intro A
  induction A using Finset.induction_on with
  | empty => intro _;simpa using reflect_zero r
  | @insert i A hi ih =>
    intro bound
    rw [Finset.sum_insert hi]
    exact reflect_add (reflect_monomial (bound i (Finset.mem_insert_self _ _)) _)
      (ih (fun j hj => bound j (Finset.mem_insert_of_mem hj)))

#print axioms reflect_polynomial
end
end Arxiv.«2211.10788».HosoyaMixedRank
