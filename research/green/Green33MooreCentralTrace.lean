import Green33MooreQuarterSymmetry
/-! The integral trace of the nontrivial prime-quotient Fourier coefficients. -/
namespace Green33MooreOrbit
open Finset
variable {p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G]

theorem central_trace (T : Finset G) (π : G→+ZMod p) :
    ∃ t:ℤ, (∑ i:(ZMod p)ˣ, (traceAt T π i).re) = t := by
  classical
  let w (i:ZMod p):ℂ:=traceAt T π i
  have all (t:ZMod p) : (∑ i:ZMod p,ZMod.stdAddChar (t*i))=if t=0 then (p:ℂ) else 0 := by
    split_ifs with eq
    · simp [eq]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p eq)
  have total : (∑ i:ZMod p,w i)=(p:ℂ)*(T.filter (fun a=>π a=0)).card := by
    simp only [w,traceAt]
    rw [sum_comm]
    simp_rw [mul_comm _ (π _),all]
    rw [←sum_filter];simp [mul_comm]
  have rest := sum_erase_add univ w (mem_univ (0:ZMod p))
  have sub : (∑ i:(ZMod p)ˣ,w i) = ∑ i∈univ.erase (0:ZMod p),w i := calc
    _ = ∑ i:{a:ZMod p // a≠0},w i.val := (unitsEquivNeZero (G₀:=ZMod p)).sum_comp (fun i=>w i.val)
    _ = _ := (sum_subtype (p:=fun a:ZMod p=>a≠0) (univ.erase 0) (by simp) w).symm
  have wz : w 0=T.card := by simp [w,traceAt]
  rw [←sub,wz,total] at rest
  refine ⟨(p:ℤ)*(T.filter (fun a=>π a=0)).card - T.card,?_⟩
  have eq:=congrArg Complex.re (eq_sub_of_add_eq rest)
  simpa [w,Complex.re_sum] using eq
#print axioms central_trace
end Green33MooreOrbit
