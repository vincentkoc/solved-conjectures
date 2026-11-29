import Green33BipartiteMoments
import Green33BipartiteTailCharge

/-! Difference stability of a cyclic almost-basis that splits into two sets
with bounded ordered internal sum counts. The finite estimate holds in every
finite abelian group. -/
namespace Green33BipartiteEnergy
open Finset Green33Multiplicity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Twice the ordinary unordered-pair excess, including the diagonal. -/
def twiceExcess (A : Finset G) := A.card^2+A.card-2*(A+A).card

theorem excess_balance (A : Finset G) : twiceExcess A+2*(A+A).card=A.card^2+A.card :=
  Nat.sub_add_cancel ((Nat.le_add_left ..).trans (tail_charge A))

private theorem tail_bound (A : Finset G) : tail A≤twiceExcess A := by
  have := excess_balance A
  have := tail_charge A
  omega

theorem imbalance_sq (I J : Finset G) (dis : Disjoint I J) :
    ((I.card:ℝ)-J.card)^2≤discrepancy I J+(I∪J).card := by
  let r := (I.card:ℝ)
  let s := (J.card:ℝ)
  have dr : |r-s|≤r+s := by
    rw [abs_le]
    dsimp only [r,s]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) I.card,Nat.cast_nonneg (α:=ℝ) J.card]
  have b := mul_le_mul_of_nonneg_left dr (abs_nonneg (r-s))
  have im := imbalance I J
  change |r-s| *(r+s-1)≤discrepancy I J at im
  rw [card_union_of_disjoint dis,Nat.cast_add]
  change (r-s)^2≤discrepancy I J+(r+s)
  nlinarith only [im,b,sq_abs (r-s),dr]

/-- Local charge gives an unrestricted bound for every partition and every size. -/
theorem weighted_certificate (I J : Finset G) (dis : Disjoint I J) :
    let A := I∪J
    variance A+discrepancy I J ≤
      7*(A.card:ℝ)+4*((univ\(A+A)).card:ℝ)+4*(charge I J:ℝ) := by
  dsimp only
  let A := I∪J
  let r := (I.card:ℝ)
  let s := (J.card:ℝ)
  let k := (A.card:ℝ)
  let h := ((univ\(A+A)).card:ℝ)
  let D := (twiceExcess A:ℝ)
  let e (B : Finset G) := ∑ t,(reps B t:ℝ)^2
  let z := ∑ t,(mixed I J t:ℝ)^2
  have sz : k=r+s := by dsimp only [k,r,s,A];exact_mod_cast card_union_of_disjoint dis
  have cap : e A+2*(e I+e J)≤6*(r^2+s^2)+4*z+4*(charge I J:ℝ) := by
    dsimp only [e,A,r,s,z];exact_mod_cast energy_upper I J dis
  have pol := polarized I J
  change 2*z+discrepancy I J=2*r*s+e I-r^2+e J-s^2 at pol
  have v := variance_eq A
  change e A=5*k^2-4*k-4*(Fintype.card G:ℝ)+4+variance A at v
  have waste : D+2*((A+A).card:ℝ)=k^2+k := by
    dsimp only [D,k];exact_mod_cast excess_balance A
  have grp : h+((A+A).card:ℝ)=Fintype.card G := by
    dsimp only [h];exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (A+A)) |>.trans card_univ)
  have pay : (r-s)^2≤discrepancy I J+k := imbalance_sq I J dis
  change variance A+discrepancy I J≤7*k+4*h+4*(charge I J:ℝ)
  have ks : k^2=(r+s)^2 := congrArg (·^2) sz
  nlinarith only [cap,pol,v,waste,grp,pay,ks,sz,Nat.cast_nonneg (α:=ℝ) (twiceExcess A)]

/-- A common cap M on the two internal ordered representation functions gives
the simpler cost 4M times twice the ordinary unordered-pair excess. -/
theorem certificate (I J : Finset G) (dis : Disjoint I J) (M : ℕ)
    (ci : ∀ t,reps I t≤M) (cj : ∀ t,reps J t≤M) :
    let A := I∪J
    variance A+discrepancy I J ≤
      7*(A.card:ℝ)+4*((univ\(A+A)).card:ℝ)+4*(M:ℝ)*(twiceExcess A:ℝ) := by
  dsimp only
  have localBound := (charge_le I J M ci cj).trans (Nat.mul_le_mul_left M (tail_bound _))
  have cast : (charge I J:ℝ)≤(M:ℝ)*(twiceExcess (I∪J):ℝ) := by exact_mod_cast localBound
  have old := weighted_certificate I J dis
  dsimp only at old
  linarith only [cast,old]

#print axioms excess_balance
#print axioms imbalance_sq
#print axioms weighted_certificate
#print axioms certificate
end Green33BipartiteEnergy
