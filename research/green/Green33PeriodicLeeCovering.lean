import Green33PeriodicCayleyReduction
import Green33LeeLatticeCover

/-! Bounded-deficit budgets and the dimensions of imperfect radius-two Lee coverings. -/
namespace Green33PeriodicDeficit
open Finset Green33AbelianDefect Green33PerfectCayley Green33ReflectionRigidity
open scoped Classical Pointwise

theorem PeriodicNull.odd_preimage {E:ℕ→Prop} (null:PeriodicNull E) : PeriodicNull (fun n=>E (2*n+1)) := by
  intro ε ep
  obtain ⟨P,pp,B,bc,inside⟩:=null (ε/2) (by positivity)
  let T:=(range P).filter (fun n=>(2*n+1)%P∈B)
  refine ⟨P,pp,T,?_,?_⟩
  · have sub:T.card ≤ ((range 2) ×ˢ B).card := by
      apply card_le_card_of_injOn (fun i:ℕ=>((2*i+1)/P,(2*i+1)%P))
      · intro i hi
        obtain ⟨mem,rem⟩:=mem_filter.mp hi
        have small:=mem_range.mp mem
        exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul pp).mpr (by omega)),rem⟩
      · intro i _ j _ eq
        have d:(2*i+1)/P=(2*j+1)/P:=congrArg Prod.fst eq
        have r:(2*i+1)%P=(2*j+1)%P:=congrArg Prod.snd eq
        have e:=Nat.mod_add_div (2*i+1) P
        rw [d,r,Nat.mod_add_div] at e;omega
    rw [card_product,card_range] at sub
    have b:(T.card:ℝ) ≤ 2*B.card:=by exact_mod_cast sub
    linarith
  · intro n h
    have same:Nat.ModEq P (2*(n%P)+1) (2*n+1):=((Nat.mod_modEq n P).mul_left 2).add_right 1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pp),same.symm ▸ inside _ h⟩

/-- A fixed deficit budget also forces the same modulus at exact size,
once the budget exceeds the finite initial range. -/
private theorem fill_budget {H a k q:ℕ} (w:witness H a q) (le:a≤k) (cap:k^2≤2*q+H)
    (high:H+2<k) : a=k := by
  obtain ⟨G,g,f,d,A,full,sz,order,_⟩:=w
  have ord:=order_bound A full
  rw [sz,order] at ord
  by_contra ne
  have small:a+1≤k:=lt_of_le_of_ne le ne
  have diff:=(Nat.mul_le_mul_right k small)
  have ak:=Nat.mul_le_mul_left a le
  nlinarith only [diff,ak,ord,cap,high]

theorem nonperfect_budget_periodic (H:ℕ) : PeriodicNull (fun k=>
    ∃ a≤k,∃ q,witness H a q ∧ k^2≤2*q+H ∧ k^2+1≠2*q) := by
  apply ((periodic_initial (H+3)).union (nonperfect_periodic H)).mono
  rintro k ⟨a,le,q,w,cap,exception⟩
  by_cases hi:H+2<k
  · exact Or.inr ⟨q,fill_budget w le cap hi ▸ w,exception⟩
  · exact Or.inl (by omega)

theorem even_budget_periodic (H:ℕ) : PeriodicNull (fun k=>Even k ∧ budgetOccurs H k) := by
  apply (nonperfect_budget_periodic H).mono
  rintro k ⟨⟨l,eq⟩,a,le,q,w,cap⟩
  refine ⟨a,le,q,w,cap,?_⟩
  rw [eq,show (l+l)^2=2*(2*l^2) by ring];omega

theorem budget_periodic_iff_perfect (H:ℕ) : PeriodicNull (budgetOccurs H) ↔ PeriodicNull equalitySize := by
  rw [←periodic_iff_perfect H]
  constructor
  · intro h
    apply h.mono
    rintro k ⟨q,w⟩
    refine ⟨k,le_rfl,q,w,?_⟩
    obtain ⟨G,g,f,d,A,full,sz,ord,cap⟩:=w
    exact cap
  · intro h
    apply ((periodic_initial (H+3)).union h).mono
    intro k ex
    by_cases high:H+2<k
    · exact Or.inr ((budget_iff high).mp ex)
    · exact Or.inl (by omega)

def imperfectLattice (t n:ℕ):Prop:=
  ∃ L:AddSubgroup (Fin n→ℤ),Finite ((Fin n→ℤ) ⧸ L) ∧
    (∀ x:Fin n→ℤ,∃ y∈L,leeWeight (x-y)≤2) ∧
    L.index<2*n^2+2*n+1 ∧ 2*n^2+2*n+1≤L.index+t

/-- Dimensions admitting a finite-index radius-two lattice cover with
strictly positive surplus at most t have upper Buck density zero. -/
theorem imperfect_lattice_periodic (t:ℕ) : PeriodicNull (imperfectLattice t) := by
  classical
  apply (nonperfect_budget_periodic (2*t)).odd_preimage.mono
  rintro n ⟨L,fin,cover,strict,lim⟩
  let G:=(Fin n→ℤ) ⧸ L
  letI:Fintype G:=Fintype.ofFinite _
  let φ:(Fin n→ℤ)→+G:=QuotientAddGroup.mk' L
  let g (i:Fin n):G:=φ (Pi.single i 1)
  have full:leeOne g+leeOne g=univ:=eq_univ_of_forall (fun x=>by
    obtain ⟨v,rfl⟩:=QuotientAddGroup.mk'_surjective L x
    obtain ⟨y,hy,small⟩:=cover v
    have m:=radius_two_image φ small
    have z:φ y=0:=(QuotientAddGroup.eq_zero_iff y).mpr hy
    rw [map_sub,z,sub_zero] at m
    exact m)
  have ord:Fintype.card G=L.index:=by rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card]
  have cap:(2*n+1)^2≤2*Fintype.card G+2*t:=by rw [ord];nlinarith only [lim]
  have le:=leeOne_size g
  exact ⟨_,le,_,⟨G,inferInstance,inferInstance,inferInstance,leeOne g,full,rfl,rfl,(Nat.pow_le_pow_left le 2).trans cap⟩,
    cap,by rw [ord];nlinarith only [strict]⟩
#print axioms nonperfect_budget_periodic
#print axioms even_budget_periodic
#print axioms budget_periodic_iff_perfect
#print axioms imperfect_lattice_periodic
end Green33PeriodicDeficit
