import Mathlib

/-! The unit-dilation case of Tijdeman's theorem for factorizations.
A rational mask vanishing at a finite character also vanishes at every
coprime power of that character. -/
namespace Green33TilingObstruction
open Finset Polynomial
open scoped Classical

theorem coprime_vanishing {G:Type*} [AddCommGroup G] [Fintype G] (B:Finset G) (χ:AddChar G ℂ)
    (u:ℕ) (unit:u.Coprime (Fintype.card G)) (zero:∑ b∈B,χ b=0) : ∑ b∈B,χ (u • b)=0 := by
  let N:=Fintype.card G
  have np:0<N:=Fintype.card_pos
  let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/N)
  have root:IsPrimitiveRoot ζ N:=Complex.isPrimitiveRoot_exp N np.ne'
  have each (x:G):∃ i:ℕ,ζ^i=χ x:=by
    have ord:(χ x)^N=1:=by rw [←χ.map_nsmul_eq_pow,show N • x=0 from card_nsmul_eq_zero,χ.map_zero_eq_one]
    obtain ⟨i,_,rep⟩:=root.eq_pow_of_pow_eq_one ord
    exact ⟨i,rep⟩
  choose i rep using each
  let P:ℤ[X]:=∑ b∈B,X^(i b)
  have eval:aeval ζ P=0:=by simpa only [P,map_sum,aeval_X_pow,rep] using zero
  obtain ⟨Q,fac⟩:=minpoly.isIntegrallyClosed_dvd (root.isIntegral np) eval
  rw [←cyclotomic_eq_minpoly root np] at fac
  have prim:=root.pow_of_coprime u unit
  have high:aeval (ζ^u) P=0:=by rw [fac,aeval_mul,cyclotomic_eq_minpoly prim np,minpoly.aeval,zero_mul]
  have term (b:G):(ζ^u)^(i b)=χ (u • b):=by rw [←pow_mul,Nat.mul_comm,pow_mul,rep,χ.map_nsmul_eq_pow]
  simpa only [P,map_sum,aeval_X_pow,term] using high

private theorem onto_of_vanishing {G X:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype X]
    [Nonempty X] (f:X→G) (flat:∀ χ:AddChar G ℂ,χ≠0 → ∑ x,χ (f x)=0) : Function.Surjective f := by
  intro z
  by_contra! missing
  let mass (χ:AddChar G ℂ):ℂ:=∑ x,χ (f x-z)
  have all:(∑ χ:AddChar G ℂ,mass χ)=mass 0:=by
    apply sum_eq_single (0:AddChar G ℂ)
    · intro χ _ non
      simp only [mass,sub_eq_add_neg,AddChar.map_add_eq_mul,←sum_mul,flat χ non,zero_mul]
    simp
  have empty:(∑ χ:AddChar G ℂ,mass χ)=0:=by
    dsimp [mass];rw [sum_comm]
    exact sum_eq_zero (fun x _=>by rw [AddChar.sum_apply_eq_ite,if_neg (sub_ne_zero.mpr (missing x))])
  rw [all] at empty
  simp [mass] at empty

def direct {G:Type*} [AddCommGroup G] (B C:Finset G):Prop:=
  Function.Bijective (fun v:B×C=>(v.1:G)+(v.2:G))

theorem dilation_injective {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (B C:Finset G)
    (tile:direct B C) (u:ℕ) (unit:u.Coprime (Fintype.card G)) :
    Function.Injective (fun v:B×C=>u • (v.1:G)+(v.2:G)) := by
  let f (v:B×C):G:=(v.1:G)+(v.2:G)
  let e:B×C≃G:=Equiv.ofBijective f tile
  let : Nonempty (B×C):=⟨e.symm 0⟩
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,Fintype.card_congr e⟩).1
  apply onto_of_vanishing
  intro χ non
  have vanish:(∑ b∈B,χ b)*(∑ c∈C,χ c)=0:=calc
    _ = ∑ v:B×C,χ (f v) := by
      rw [Fintype.sum_prod_type];simp only [f,AddChar.map_add_eq_mul,←mul_sum,←sum_mul,sum_coe_sort]
    _ = ∑ x:G,χ x := e.sum_comp _
    _ = 0 := by rw [AddChar.sum_eq_ite,if_neg non]
  rw [Fintype.sum_prod_type]
  simp only [AddChar.map_add_eq_mul,←mul_sum,←sum_mul,sum_coe_sort]
  rcases mul_eq_zero.mp vanish with z|z
  · rw [B.sum_coe_sort (fun x=>χ (u • x)),coprime_vanishing B χ u unit z,zero_mul]
  rw [z,mul_zero]

#print axioms dilation_injective
end Green33TilingObstruction
