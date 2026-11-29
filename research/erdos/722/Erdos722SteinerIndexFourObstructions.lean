import Erdos722LabelledPlaneCensus
import Erdos722IndexFourFractionBounds

/-! # The attainable index-four fraction for maximal fixed-path Steiner quadruple systems -/
namespace Erdos722.IndexFourMotions
open Equiv Finset Filter Topology QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport
  MaximalMotions EditSpectrum IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

/-- The sets consist of actual subgroups of the full labelled point group. W consists of different
one-edit groups, and F consists of the independent-four-row obstructions. -/
theorem maximal_plane_census (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    let A := planeSet hd a
    let R := reached hd a
    let N := 2^(d+1)
    (design d hd a).IsBlockDesign 3 4 ∧
    ∃ F W : Finset (Subgroup (Perm (Fin (4*2^d)))),
      F⊆A \ R ∧ W⊆R ∧ R.card+F.card≤A.card ∧
      6*A.card=(N^2-1)*(N^2-2) ∧ 6*F.card=(N-1)*(N-2)*(N-4)*(N-8) ∧
      24*W.card=2^d*(2^d-1)*(2^d-2) ∧ A.card≤64*N*R.card ∧ N*R.card<15*A.card ∧
      ∀ K∈W,∃ b : AllFillings d,(changed a b).card=1 ∧
        (design d hd b).IsBlockDesign 3 4 ∧ automorphisms (design d hd b)=K := by
  obtain ⟨g,_,pres⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,rfl⟩ := filling_from_gauge (pathArray d hd) a g fun t => (pres t).mpr
  let a := cosets g u
  let A := planeSet hd a
  let R := reached hd a
  let F := forbiddenFamily g
  let W := blockCuts g
  let N := 2^(d+1)
  obtain ⟨exclude,build,cap,edits⟩ := concrete_census hd g u
  have total : 6*A.card=(N^2-1)*(N^2-2) := by
    have e : N^2=4^(d+1) := by dsimp [N];rw [←pow_mul,Nat.mul_comm (d+1) 2,pow_mul];rfl
    rw [e]
    exact (congrArg (fun S : Finset _ => 6*S.card) (planes_as_parameters hd g u)).trans (all_planes_card g)
  have absent := forbidden_exact hd g
  have count : 24*W.card=2^d*(2^d-1)*(2^d-2) := by
    calc 24*W.card=6*(4*W.card) := by ring
         _=6*(2^d).choose 3 := by rw [block_cuts_triples hd g]
         _=_ := triples_product _
  have n : N=2*2^d := by dsimp only [N];rw [pow_succ,mul_comm]
  have fn : 6*F.card=(N-1)*(N-2)*(N-4)*(N-8) := absent
  obtain ⟨low,high⟩ := fraction_bounds (n:=2^d) (A:=A.card) (F:=F.card) (W:=W.card) (R:=R.card)
    (by simpa using Nat.pow_le_pow_right (by decide : 0<2) hd) (n ▸ total) (n ▸ fn) count (card_le_card build) cap
  rw [←n] at low high
  refine ⟨(design_rank d hd _).1,F,W,exclude,build,cap,total,fn,count,low,high,?_⟩
  intro K hk
  obtain ⟨b,dist,eq⟩ := edits K hk
  exact ⟨b,dist,(design_rank d hd b).1,eq⟩

theorem plane_share (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    let A := (planeSet hd a).card
    let R := (reached hd a).card
    1/(64*(2:ℝ)^(d+1))≤(R:ℝ)/A ∧ (R:ℝ)/A<15/(2:ℝ)^(d+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,low,high,_⟩ := maximal_plane_census hd a maximal
  dsimp only at low high ⊢
  let A := (planeSet hd a).card
  let R := (reached hd a).card
  have pos : 0<A := by by_contra! no;change _<15*A at high;rw [Nat.eq_zero_of_le_zero no] at high;omega
  have apos : (0:ℝ)<A := by exact_mod_cast pos
  constructor
  · apply (div_le_div_iff₀ (by positivity) apos).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast low
  · apply (div_lt_div_iff₀ apos (by positivity)).mpr
    rw [mul_comm (R:ℝ)]
    exact_mod_cast high

/-- Uniform vanishing permits an independently chosen maximal centre in every dimension. -/
theorem attainable_share_tends_zero (a : ∀ d : ℕ,AllFillings (d+3))
    (maximal : ∀ d,Nat.card (automorphisms (design (d+3) (by omega) (a d)))=4^(d+3+1)) :
    Tendsto (fun d => ((reached (by omega) (a d)).card:ℝ)/(planeSet (by omega) (a d)).card) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) (fun d => (plane_share (by omega) (a d) (maximal d)).2.le)
  exact reciprocal_decay.comp (tendsto_add_atTop_nat 3)

theorem census_at_32 (a : AllFillings 3) (maximal : Nat.card (automorphisms (design 3 (by decide) a))=256) :
    (planeSet (by decide) a).card=10795 ∧ 14≤(reached (by decide) a).card ∧
      (reached (by decide) a).card≤7435 ∧
      ∃ F W : Finset (Subgroup (Perm (Fin 32))),F.card=3360 ∧ W.card=14 ∧
        F⊆planeSet (by decide) a \ reached (by decide) a ∧ W⊆reached (by decide) a := by
  obtain ⟨_,F,W,excluded,build,cap,total,absent,present,_,_,_⟩ := maximal_plane_census (by decide) a maximal
  norm_num at total absent present
  have lower := card_le_card build
  exact ⟨by omega,by omega,by omega,F,W,by omega,by omega,excluded,build⟩

#print axioms maximal_plane_census
#print axioms plane_share
#print axioms attainable_share_tends_zero
#print axioms census_at_32
end
end Erdos722.IndexFourMotions
