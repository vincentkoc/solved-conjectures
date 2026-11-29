import Green33LocalizedDilationEnergy
import Green33OppositeSurplusPair

/-! A near-Sidon difference profile controls the energy of every
automorphic dilation on both sides. -/
namespace Green33TopOrders
open Finset Green33TailEnergy Green33EvenOrderDefect Green33ReflectionRigidity Green33Multiplicity
open Green33DilatedProfile Green33CrossDilation Green33OddResidual
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem automorphic_moments (D:Finset G) (φ:G→+G) (bij:Function.Bijective φ)
    (st:reflectedPart D 0=D) (off:∀ z:G,z≠0 → reps D z≤2):
    let g:=labeled D D φ
    let k:ℝ:=D.card
    (k-2)^2≤∑ z:G,((g z:ℝ)-2)^2 ∧
      (∑ z:G,(g z:ℝ)^2)≤k^2+4*(Fintype.card G:ℝ) := by
  let h (z:G):ℝ:=diffReps D z
  let g (z:G):ℝ:=labeled D D φ z
  let k:ℝ:=D.card
  have hz:h 0=k:=by dsimp only [h,k];rw [shifted_diff D 0 st,zero_add,←card_reflectedPart,st]
  have hb (z:G) (ne:z≠0):h z≤2:=by
    dsimp only [h];exact_mod_cast (show diffReps D z≤2 by rw [shifted_diff D 0 st,zero_add];exact off z ne)
  have nz (z:G) (ne:z≠0):φ z≠0:=fun e=>ne (bij.1 (e.trans φ.map_zero.symm))
  have hn (z:G):0≤h z:=Nat.cast_nonneg _
  have hm:(∑ z:G,h z)=k^2:=by
    dsimp only [h,k];exact_mod_cast slope_mass D id id
  have perm:(∑ z:G,h (φ z))=k^2:=by
    rw [←hm];exact Fintype.sum_equiv (Equiv.ofBijective φ bij) _ _ (fun _=>rfl)
  have gm:(∑ z:G,g z)=k^2:=by dsimp only [g,k];rw [pow_two];exact_mod_cast labeled_mass D D φ
  have en:(∑ z:G,(g z)^2)=∑ z:G,h z*h (φ z):=by dsimp only [g,h];exact_mod_cast labeled_energy D D φ
  have center:(∑ z:G,(g z-2)^2)=∑ z:G,(h z-2)*(h (φ z)-2):=by
    calc _=∑ z:G,((g z)^2-4*g z+4):=sum_congr rfl (fun z _=>by ring)
         _=(∑ z:G,h z*h (φ z))-2*(∑ z:G,h z)-2*(∑ z:G,h (φ z))+∑ _z:G,(4:ℝ):=by
           simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,en,hm,gm,perm];ring
         _=∑ z:G,(h z-2)*(h (φ z)-2):=by
           simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
           exact sum_congr rfl (fun z _=>by ring)
  change (k-2)^2≤∑ z:G,(g z-2)^2 ∧ (∑ z:G,(g z)^2)≤_
  rw [center,en]
  constructor
  · have bd:=single_le_sum (s:=univ) (f:=fun z=>(h z-2)*(h (φ z)-2)) (fun z _=>by
      by_cases e:z=0
      · subst z;rw [map_zero];exact mul_self_nonneg _
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hb z e)) (sub_nonpos.mpr (hb _ (nz z e)))) (mem_univ (0:G))
    simpa only [map_zero,hz,←sq] using bd
  · have bd:=sum_le_sum (s:=univ) (f:=fun z=>h z*h (φ z)) (g:=fun z=>(if z=0 then k^2 else 0)+4) (fun z _=>by
      by_cases e:z=0
      · subst z;simp [hz,pow_two]
      · simp only [if_neg e,zero_add]
        nlinarith only [mul_le_mul (hb z e) (hb _ (nz z e)) (hn _) (by norm_num:0≤(2:ℝ))])
    simpa [sum_add_distrib,mul_comm] using bd

#print axioms automorphic_moments
end Green33TopOrders
