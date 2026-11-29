import Green33CosetBudget

/-! A fixed additive window just beyond one label forces a reflected core
after deleting at most one label at every sufficiently large cyclic order. -/
namespace Green33Coset
open Finset Green33OddResidual Green33LongShift Green33AsymmetricGap Green33Multiplicity
open Green33ReflectionRigidity Green33SidonProfile Green33TailEnergy
open scoped Pointwise Classical

/-- A full cyclic basis in this finite surplus window has a reflection
with at most one unmatched label. -/
theorem gap_rigidity {q : ℕ+} (A : Finset (ZMod q)) (full:A+A=univ)
    (large:(10:ℝ)^216≤A.card) (gcap:gap A≤(2+margin)*A.card) :
    ∃ c,unpaired A c≤1 := by
  by_contra! no
  have nn c : 2≤unpaired A c := by have := no c;omega
  obtain ⟨c,b,H,_,hb,apart,many,fiber,_,_,ul,_,_,hu⟩ := subgroup_obstruction A full large gcap nn
  let C := reflectedPart A c
  let U := A\C
  let B := good U (target A c)
  let K := coset H (b+b)
  let J := K∩target A c
  let u := (U.card:ℝ)
  let r := Real.sqrt A.card
  let W := ∑ v∈outside K c,(waste A v:ℝ)
  have rn : 0≤r := Real.sqrt_nonneg _
  have sq : r^2=A.card := Real.sq_sqrt (Nat.cast_nonneg _)
  have rs : 10^7≤r := by
    by_contra! lo
    have h:=sq_lt_sq' (show -(10:ℝ)^7<r by linarith only [rn]) lo
    nlinarith only [sq,large,h]
  change 0.999998*r≤u at ul
  have huge : 10^6≤u := by linarith only [rs,ul]
  have j := good_targets U (target A c) b H hb many fiber
  change 7*U.card≤8*J.card at j
  have sizeJ : (7:ℝ)*u≤8*J.card := by dsimp only [u];exact_mod_cast j
  have sizeB : (15:ℝ)*u≤16*B.card := by dsimp only [u];exact_mod_cast many
  have g : gap A≤(2+margin)*r^2 := sq ▸ gcap
  have paid := charge_bound A full c b H apart fiber
  obtain ⟨low,hcap⟩ := outside_budget rn huge ul hu g sizeJ sizeB paid
  change W≤0.3*u^2 at low
  have short := short_card (G:=ZMod q) c 256
  have jl : 256^2<J.card := by
    have p : (256:ℝ)^2<J.card := by linarith only [huge,sizeJ]
    exact_mod_cast p
  obtain ⟨s,hs,ns⟩ := exists_mem_notMem_of_card_lt_card (short.trans_lt jl)
  let t := s-c
  have long : 256<addOrderOf t := by
    by_contra! small
    exact ns (mem_filter.mpr ⟨mem_univ _,small⟩)
  have dense : 63*u≤64*(diffReps C t:ℝ) := by
    have cmp : 63*U.card≤64*reps C s := (mem_filter.mp (mem_inter.mp hs).2).2
    rw [translated_core] at cmp
    dsimp only [u];exact_mod_cast cmp
  have away : c∉K := by
    intro mem
    apply apart
    simpa only [neg_sub] using H.neg_mem (mem_coset.mp mem)
  have pair := long_local A K c t away long
  have rows := sum_rows C K t (0.6*u) (fun a _ => section_limit huge hcap low (row_cost A c t (b+b) H apart a))
  exact impossible huge dense low rows pair

#print axioms gap_rigidity
end Green33Coset
