import Green33BinaryResidueBits
import Green33BinaryCertificateSum
import Green33EvenOrderRegularLevels

/-! A failed bit residue comes from one of three exceptional images or
an off-level input at one of the two required translates. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation Green33DilatedProfile Green33ReflectionRigidity
open Green33Multiplicity Green33TorsionDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem bad_site_bound (D:Finset G) (s:G) (u:Fin 2) (tag:G→Fin 2)
    (tc:(twoTorsion G).card=quotientCard u) (tors:s+s=0) (size:D.card^2=2*Fintype.card G+1)
    (prof:∀ z,reps D z+diagonalReps D z=(if z=0 then D.card+fixedCount u else 2)+
      (if z=s then 3-fixedCount u else 0)) :
    let k:=D.card
    let j:Fin 60:=⟨k%60,Nat.mod_lt _ (by decide)⟩
    let f:=dilated D
    let g:=slopeCount D fourfold
    let r:=level j
    (∀ z,(quotientCard u:ℤ)*(cell D (projection G) (projection G z)).card-k=bias u j (tag z)) →
    (univ.filter (fun z=>(g z:ℤ)%5≠predicted u j (tag z) (upperBit f r z) (upperBit f r (z-s)))).card ≤
    3*k+2*(univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card := by
  let k:=D.card
  let j:Fin 60:=⟨k%60,Nat.mod_lt _ (by decide)⟩
  let r:=level j
  let f:=dilated D
  let g:=slopeCount D fourfold
  let O:=univ.filter (fun z=>f z≠r ∧ f z≠r+3)
  let P:=O.image (fun z=>z+s)
  dsimp only
  intro balance
  obtain ⟨U,cap,out⟩:=exceptional_sites D s
  have ok (z:G) (h:z∉O):f z=r+3*(upperBit f r z).val:=by
    by_cases eq:f z=r+3
    · simp [eq,upperBit]
    · have h0:f z=r:=by simpa [O,eq] using h
      simp [upperBit,eq,h0]
  have extra:fixedCount u+(3-fixedCount u)=3:=by fin_cases u <;> decide
  have inc:(univ.filter (fun z=>(g z:ℤ)%5≠predicted u j (tag z) (upperBit f r z) (upperBit f r (z-s))))⊆U∪O∪P:=by
    intro z hz
    by_contra none
    simp only [mem_union,not_or] at none
    obtain ⟨d0,ds,five⟩:=out z none.1.1
    have shifted:z-s∉O:=fun h=>none.2 (mem_image.mpr ⟨_,h,sub_add_cancel ..⟩)
    have val:=residue_outside D s z (fixedCount u) (3-fixedCount u) extra tors size prof d0 ds five
    rw [tc] at val
    exact (mem_filter.mp hz).2 (residue_bits k _ (f z) (f (z-s)) (g z) u (tag z) _ _
      (balance z) (ok z none.1.2) (ok (z-s) shifted) val)
  have bc:=card_le_card inc
  have c₁:=card_union_le U O
  have c₂:=card_union_le (U∪O) P
  have pc:P.card≤O.card:=card_image_le
  change (univ.filter (fun z=>(g z:ℤ)%5≠predicted u j (tag z) (upperBit f r z) (upperBit f r (z-s)))).card≤3*k+2*O.card
  change U.card≤3*k at cap
  omega

#print axioms bad_site_bound
end Green33EvenOrderDefect
