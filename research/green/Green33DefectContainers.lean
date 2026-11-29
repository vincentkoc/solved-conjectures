import Green33CoverCountingAnchors
import Green33CoverCountingGeometry
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Cast

/-!
# Anchor containers for near-covering seeds
-/

/-! Vary the relative weight of ambient coverage and residual loss. -/
open Finset Green33CoverCounting
namespace Green33AbsoluteCounting
variable {G V : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
variable [Fintype V] [Nonempty V] [DecidableEq V]

/-- Make M interchangeable copies of each anchor. Projecting the chosen word
preserves its container and gives the residual cost a factor of 1/M. -/
theorem weighted_anchors (H : G → Finset V) (R E : Finset G) (θ : ℝ) (hu : θ≤1)
    (freq : ∀ x∉E,θ≤(H x).card/(Fintype.card V:ℝ)) (M t : ℕ) (mp : 0<M) :
    ∃ p : Fin t→V, ((untouched t H p).card:ℝ)/Fintype.card G +
      ((R\untouched t H p).card:ℝ)/(M*(Fintype.card V:ℝ)) ≤
      (E.card:ℝ)/Fintype.card G + (1-θ)^t +
        t*(∑ x∈R,((H x).card:ℝ))/(M*(Fintype.card V:ℝ)^2) := by
  classical
  let : NeZero M := ⟨mp.ne'⟩
  let P (x : G) := H x ×ˢ (univ : Finset (Fin M))
  have mpos : (0:ℝ)<M := by exact_mod_cast mp
  have kpos : (0:ℝ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
  have ok (x : G) (hx : x∉E) : θ≤(P x).card/(Fintype.card (V×Fin M):ℝ) := by
    simpa [P,Fintype.card_prod,mul_div_mul_right _ _ mpos.ne'] using freq x hx
  obtain ⟨p,bd⟩ := anchor_selection P R E θ hu ok t
  let q (i : Fin t) := (p i).1
  have eq : untouched t P p=untouched t H q := by ext x; simp [untouched,P,q]
  rw [eq] at bd
  simp only [P,card_product,card_univ,Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,←sum_mul] at bd
  refine ⟨q,?_⟩
  convert bd using 1 <;> field_simp

#print axioms weighted_anchors
end Green33AbsoluteCounting

/-! Prefix-dependent density and absolute residual loss. -/
open Finset Green33CoverCounting Green33TranslateOverlap
open scoped Pointwise
namespace Green33AbsoluteCounting
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private noncomputable def rare (A B : Finset G) (θ : ℝ) :=
  univ.filter fun x => ((neighbors A B x).card:ℝ) < θ*A.card

private theorem rare_fraction (A B : Finset G) (θ : ℝ) (tp : 0<θ) (ap : 0<A.card)
    (dense : 2*θ≤(B.card:ℝ)/Fintype.card G) :
    ((rare A B θ).card:ℝ)/(Fintype.card G:ℝ) ≤ deviationBudget A/(θ*A.card)^2 := by
  let k : ℝ := A.card
  let μ : ℝ := k*((B.card:ℝ)/Fintype.card G)
  let v (x : G) := (((neighbors A B x).card:ℝ)-μ)^2
  have kp : 0<k := by dsimp [k]; exact_mod_cast ap
  have low (x : G) (hx : x∈rare A B θ) : (θ*k)^2≤v x := by
    have bad : ((neighbors A B x).card:ℝ)<θ*k := (mem_filter.mp hx).2
    have lead := mul_le_mul_of_nonneg_left dense kp.le
    have d : θ*k≤μ-(neighbors A B x).card := by dsimp only [μ]; nlinarith
    simpa only [v,sub_sq_comm μ] using pow_le_pow_left₀ (by positivity) d 2
  have bd := ((sum_le_sum low).trans (sum_le_univ_sum_of_nonneg fun x => sq_nonneg _)).trans (neighbor_variance A B)
  simp only [sum_const,nsmul_eq_mul] at bd
  have np : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_div_iff₀ np (sq_pos_of_pos (mul_pos tp kp))).mpr
  simpa only [mul_comm (deviationBudget A)] using bd

omit [Fintype G] in
private theorem loss {S A : Finset G} (sub : S⊆A) :
    ∑ x∈A\S,(neighbors A (S+S) x).card ≤ 2*sumExcess A := by
  have cnt (x : G) : (neighbors A (S+S) x).card=(A.filter fun a => x+a∈S+S).card := by
    simp only [neighbors,card_filter,univ_eq_attach]
    exact sum_attach A (fun a : G => if x+a∈S+S then (1:ℕ) else 0)
  have eq : ∑ x∈A\S,(neighbors A (S+S) x).card = (((A\S)×ˢA).filter (fun p => p.1+p.2∈S+S)).card := by
    simp only [cnt,card_filter,sum_product]
  exact eq.le.trans (contaminated_cross_pairs sub)

/-- Replication keeps the two error scales separate when the revealed prefix
is a small fraction of the set. The threshold may vary with the prefix. -/
theorem absolute_container {A S : Finset G} (sub : S⊆A) (ap : 0<A.card)
    (θ : ℝ) (tp : 0<θ) (dense : 2*θ≤((S+S).card:ℝ)/Fintype.card G)
    (t : ℕ) (tpos : 0<t) :
    ∃ p : Fin t→G,
      ((unseen (S+S) p).card:ℝ)/Fintype.card G + (((A\S)\unseen (S+S) p).card:ℝ)/(t*(A.card:ℝ)) ≤
      deviationBudget A/(θ*A.card)^2 + (1-θ)^t + 2*sumExcess A/(A.card:ℝ)^2 := by
  classical
  let : Nonempty A := (card_pos.mp ap).to_subtype
  let B := S+S
  let H := neighbors A B
  let E := rare A B θ
  have kp : (0:ℝ)<A.card := by exact_mod_cast ap
  have np : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have tj : (0:ℝ)<t := by exact_mod_cast tpos
  have θu : θ≤1 := by
    have p : ((S+S).card:ℝ)/(Fintype.card G:ℝ)≤1 := (div_le_one np).mpr (by exact_mod_cast card_le_univ (S+S))
    linarith
  have freq (x : G) (hx : x∉E) : θ≤(H x).card/(Fintype.card A:ℝ) := by
    rw [Fintype.card_coe,le_div_iff₀ kp]
    exact le_of_not_gt fun b => hx (mem_filter.mpr ⟨mem_univ _,b⟩)
  obtain ⟨p,bd⟩ := weighted_anchors H (A\S) E θ θu freq t t tpos
  let q (i : Fin t) : G := p i
  have eq : untouched t H p=unseen B q := by ext x; simp [untouched,H,B,q,neighbors,unseen]
  rw [eq,Fintype.card_coe] at bd
  have cross : ∑ x∈A\S,((H x).card:ℝ) ≤ 2*sumExcess A := by exact_mod_cast loss sub
  refine ⟨q,bd.trans (add_le_add (add_le_add (rare_fraction A B θ tp ap dense) (le_refl _)) ?_)⟩
  rw [mul_div_mul_left _ _ tj.ne']
  exact div_le_div_of_nonneg_right cross (sq_nonneg _)

#print axioms absolute_container
end Green33AbsoluteCounting

/-! Absolute bounds for a container and its excluded labels at any prefix size. -/
open Finset Green33CoverCounting Green33TranslateOverlap
open scoped Pointwise
namespace Green33AbsoluteCounting
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The estimates hold for every subset S of the prescribed size, hence for
every ordering of A with that prefix length. -/
theorem prefix_container {A S : Finset G} {k s : ℕ} (sz : A.card=k) (ss : S.card=s) (sub : S⊆A)
    (sp : 0<s) (Nle : Fintype.card G≤k^2) (B t : ℕ) (tp : 0<t)
    (budget : deviationBudget A ≤ B*(k:ℝ)) (exc : sumExcess A ≤ B*k)
    (room : 4*sumExcess A≤s^2)
    (sample : (1-(s:ℝ)^2/(8*(k:ℝ)^2))^t*k≤B) :
    ∃ p : Fin t→G, let X := unseen (S+S) p
      X.card*s^4 ≤ (67*B)*k^5 ∧ (((A\S)\X).card)*s^4 ≤ (67*B)*t*k^4 := by
  have sk : s≤k := ss ▸ sz ▸ card_le_card sub
  have sj : (0:ℝ)<s := by exact_mod_cast sp
  have kj : (0:ℝ)<k := by exact_mod_cast sp.trans_le sk
  have tj : (0:ℝ)<t := by exact_mod_cast tp
  have nj : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have nr : (Fintype.card G:ℝ)≤(k:ℝ)^2 := by exact_mod_cast Nle
  have s4 : (s:ℝ)^4≤(k:ℝ)^4 := by exact_mod_cast Nat.pow_le_pow_left sk 4
  let θ := (s:ℝ)^2/(8*(k:ℝ)^2)
  have θp : 0<θ := by dsimp [θ]; positivity
  have pairs : (s:ℝ)^2 ≤ 4*(S+S).card := by
    have cut := subsum_loss sub
    rw [ss] at cut
    have b : (((s+1).choose 2:ℕ):ℝ) ≤ (S+S).card+(sumExcess A:ℝ) := by exact_mod_cast cut
    rw [Nat.cast_choose_two,Nat.cast_add_one] at b
    have ex : 4*(sumExcess A:ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast room
    nlinarith
  have dense : 2*θ ≤ ((S+S).card:ℝ)/(Fintype.card G:ℝ) := by
    change 2*((s:ℝ)^2/(8*(k:ℝ)^2))≤_
    rw [←mul_div_assoc]
    have den : 0<8*(k:ℝ)^2 := by positivity
    apply (div_le_div_iff₀ den nj).mpr
    nlinarith [mul_le_mul pairs nr nj.le (by positivity)]
  obtain ⟨p,h⟩ := absolute_container sub (sz ▸ sp.trans_le sk) θ θp dense t tp
  let X := unseen (S+S) p
  let D : ℝ := 67*B
  have subcost : (1-θ)^t ≤ (B:ℝ)/(k:ℝ) := (le_div_iff₀ kj).mpr sample
  have density : deviationBudget A/(θ*k)^2 ≤ 64*B*(k:ℝ)^3/(s:ℝ)^4 := by
    calc
      _ ≤ (B*(k:ℝ))/(θ*k)^2 := div_le_div_of_nonneg_right budget (sq_nonneg _)
      _ = _ := by dsimp [θ]; field_simp; ring
  have exr : (sumExcess A:ℝ) ≤ B*(k:ℝ) := by exact_mod_cast exc
  have last : 2*sumExcess A/(k:ℝ)^2 ≤ 2*B/(k:ℝ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos kj) kj).mpr
    nlinarith [mul_le_mul_of_nonneg_right exr kj.le]
  have ratio : 1/(k:ℝ) ≤ (k:ℝ)^3/(s:ℝ)^4 := by
    apply (div_le_div_iff₀ kj (by positivity)).mpr
    nlinarith only [s4]
  have combine : deviationBudget A/(θ*k)^2+(1-θ)^t+2*sumExcess A/(k:ℝ)^2 ≤ D*(k:ℝ)^3/(s:ℝ)^4 := by
    calc
      _ ≤ 64*B*(k:ℝ)^3/(s:ℝ)^4+B/(k:ℝ)+2*B/(k:ℝ) := add_le_add (add_le_add density subcost) last
      _ = 64*B*((k:ℝ)^3/(s:ℝ)^4)+(3*B)*(1/(k:ℝ)) := by ring
      _ ≤ 64*B*((k:ℝ)^3/(s:ℝ)^4)+(3*B)*((k:ℝ)^3/(s:ℝ)^4) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ratio (by positivity : 0≤3*(B:ℝ)))
      _ = _ := by dsimp [D];ring
  rw [sz] at h
  have H := h.trans combine
  have first : (X.card:ℝ)/Fintype.card G ≤ D*(k:ℝ)^3/(s:ℝ)^4 := (le_add_of_nonneg_right (by positivity)).trans H
  have second : (((A\S)\X).card:ℝ)/(t*k:ℝ) ≤ D*(k:ℝ)^3/(s:ℝ)^4 := (le_add_of_nonneg_left (by positivity)).trans H
  have x := (div_le_div_iff₀ nj (pow_pos sj 4)).mp first
  have y := (div_le_div_iff₀ (mul_pos tj kj) (pow_pos sj 4)).mp second
  refine ⟨p,?_,?_⟩
  · have bd : (X.card:ℝ)*(s:ℝ)^4 ≤ D*(k:ℝ)^5 := by
      nlinarith only [x,mul_le_mul_of_nonneg_left nr (show 0≤D*(k:ℝ)^3 by dsimp [D];positivity)]
    dsimp [D] at bd
    exact_mod_cast bd
  · have bd : (((A\S)\X).card:ℝ)*(s:ℝ)^4 ≤ D*t*(k:ℝ)^4 := by nlinarith only [y]
    dsimp [D] at bd
    exact_mod_cast bd

#print axioms prefix_container
end Green33AbsoluteCounting
