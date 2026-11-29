import Green33TilingBalancedLayers
import Green33TilingQuotientAgreement

/-! A numerical obstruction to equality at twice a square, with
arbitrarily many prime divisors. -/
namespace Green33TilingObstruction
open Finset
open scoped Classical Pointwise

noncomputable def primeMass (m:ℕ):ℝ:=∑ p∈m.primeFactors,1/Real.sqrt (2*(p:ℝ))

theorem no_unit_mass (m:ℕ) [NeZero m] (A:Finset (ZMod (m^2))) (size:A.card=m) (unit:noUnitDiff A) :
    ((A+A).card:ℝ)≤ m+(m:ℝ)^2*primeMass m := by
  let I:=(m.primeFactors:Type)
  let K (p:I):=ZMod p.val
  let inst (p:I):NeZero p.val:=⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let div (p:I):p.val∣m^2:=(Nat.dvd_of_mem_primeFactors p.property).trans (dvd_pow_self _ (by decide : 2≠0))
  let π (p:I):ZMod (m^2)→+K p:=residue (div p)
  have surj (p:I):Function.Surjective (π p):=ZMod.castHom_surjective (div p)
  have agree (a:ZMod (m^2)) (ha:a∈A) (b:ZMod (m^2)) (hb:b∈A) (_:a≠b) : ∃ p:I,π p a=π p b:=by
    obtain ⟨p,hp,hd,eq⟩:=common_prime a b (unit a ha b hb)
    exact ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow hd,NeZero.ne m⟩⟩,eq⟩
  have bound:=agreeing_sumset (K:=K) A π surj agree
  have eval (p:I): Real.sqrt ((Fintype.card (ZMod (m^2)):ℝ)/(2*Fintype.card (K p)))=
      (m:ℝ)*(1/Real.sqrt (2*(p.val:ℝ))) := by
    change Real.sqrt ((Fintype.card (ZMod (m^2)):ℝ)/(2*Fintype.card (ZMod p.val)))=_
    rw [ZMod.card,ZMod.card,Nat.cast_pow,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    ring
  have sums:(∑ p:I,Real.sqrt ((Fintype.card (ZMod (m^2)):ℝ)/(2*Fintype.card (K p))))=(m:ℝ)*primeMass m:=by
    simp_rw [eval];rw [←mul_sum]
    exact congrArg ((m:ℝ)*·) (m.primeFactors.sum_coe_sort (fun p:ℕ=>1/Real.sqrt (2*(p:ℝ))))
  rw [size,sums] at bound
  rw [sq (m:ℝ),mul_assoc]
  convert bound; rfl'

private theorem layer_order {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A B:Finset G) (s t:G)
    (cover:layerCover A B s t) : Fintype.card G≤(A+A).card+(B+B).card := by
  have all:univ⊆({s}+(A+A))∪({t}+(B+B)):=by
    intro g _
    rcases cover g with ⟨a,ha,b,hb,rfl⟩|⟨a,ha,b,hb,rfl⟩
    · exact mem_union_left _ (add_mem_add (mem_singleton_self _) (add_mem_add ha hb))
    exact mem_union_right _ (add_mem_add (mem_singleton_self _) (add_mem_add ha hb))
  simpa only [card_univ,card_singleton_add] using (card_le_card all).trans (card_union_le ..)

/-- A full basis at budget 2m forces mass in the small prime divisors of m. -/
theorem prime_mass_necessary (m:ℕ) [NeZero m] (large:1< m) (D:Finset (ZMod (2*m^2)))
    (full:D+D=univ) (budget:D.card≤2*m) : (m:ℝ)≤3+2*m*primeMass m := by
  obtain ⟨A,B,ac,bc,tile,cover⟩:=balanced_layers m (by omega) D full budget
  have order:=layer_order A B 0 1 cover
  rw [ZMod.card] at order
  have total:(m:ℝ)^2≤((A+A).card:ℝ)+(B+B).card:=by exact_mod_cast order
  have caps (X:Finset (ZMod (m^2))) (sz:X.card=m):2*((X+X).card:ℝ)≤(m:ℝ)^2+m:=by
    have hn:2*(X+X).card≤X.card^2+X.card:=by convert self_cap X; rfl'
    rw [sz] at hn;exact_mod_cast hn
  have pos:(0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
  apply le_of_mul_le_mul_left (a:=(m:ℝ)) _ pos
  rcases unit_exclusion (N:=m^2) (by nlinarith only [large]) A B tile with ua|ub
  · nlinarith only [no_unit_mass m A ac ua,caps B bc,total]
  nlinarith only [no_unit_mass m B bc ub,caps A ac,total]

theorem prime_mass_minimum (m:ℕ) [NeZero m] (large:1< m) (small:3+2*m*primeMass m<(m:ℝ))
    (D:Finset (ZMod (2*m^2))) (full:D+D=univ) : 2*m+1≤D.card := by
  by_contra! fail
  exact small.not_ge (prime_mass_necessary m large D full (by omega))

#print axioms no_unit_mass
#print axioms prime_mass_necessary
#print axioms prime_mass_minimum
end Green33TilingObstruction
