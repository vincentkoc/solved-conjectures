import HosoyaIrreducibleRootActions

/-! Lower bounds for the limiting prime proportion at which an irreducible
factor, or a pair of irreducible quadratics, has no residue root. -/
namespace Arxiv.«2211.10788».RootObstruction
open Polynomial Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments Erdos478.CollisionLaw Filter
open scoped Classical Topology
noncomputable section

def absence (f : ℤ[X]) (p : ℕ) : ℝ := if primeRoots f p=0 then 1 else 0

theorem primeRoots_zero {p : ℕ} (pr : p.Prime) (f : ℤ[X]) :
    primeRoots f p=0 ↔ ∀ x : ZMod p, f.eval₂ (Int.castRingHom _) x≠0 := by
  let : Fact p.Prime := ⟨pr⟩
  constructor
  · intro z x hx
    let : Nonempty (RootPairs.solutions f (ZMod p)) := ⟨⟨x,hx⟩⟩
    exact (Nat.ne_of_gt Nat.card_pos) z
  · intro h
    let : IsEmpty (RootPairs.solutions f (ZMod p)) := ⟨fun x => h x.val x.prop⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem absence_mul {p : ℕ} (pr : p.Prime) (f g : ℤ[X]) :
    absence (f*g) p = if primeRoots f p=0 ∧ primeRoots g p=0 then 1 else 0 := by
  let : Fact p.Prime := ⟨pr⟩
  unfold absence
  simp only [primeRoots_zero pr,eval₂_mul,mul_ne_zero_iff,forall_and]

theorem irreducible_absence_limit (A : PrimeAverage) {f : ℤ[X]} (hm : f.Monic)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (deg : 2≤f.natDegree) :
    ∃ δ : ℝ, 1≤f.natDegree*δ ∧ Tendsto (fun X => A.avg X (absence f)) atTop (𝓝 δ) := by
  let K := SplittingDensity.SplitField f
  let : Normal ℚ K := SplittingField.instNormal (f.map (Int.castRingHom ℚ))
  let Y := rootType K f
  have hs := single_normal_split f
  have size : Fintype.card Y=f.natDegree := root_action_size K hm hi hs
  let : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (size.symm ▸ deg)
  let w (v : Unit → ℕ) : ℝ := if v ()=0 then 1 else 0
  let δ := uniform (Aut K) (fun g => if fixedCount Y g=0 then (1:ℝ) else 0)
  have bound := transitive_derangement_bound Y (root_action_transitive K hm hi)
  refine ⟨δ,by simpa only [size] using bound,?_⟩
  exact observable_mean A (fun _ : Unit => f) K (fun _ => ⟨⟨hm,by omega,hi.separable⟩, hs⟩) w

theorem quadratic_pair_absence_limit (A : PrimeAverage) {f g : ℤ[X]}
    (hm : f.Monic) (gm : g.Monic)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (gi : Irreducible (g.map (Int.castRingHom ℚ)))
    (hd : f.natDegree=2) (gd : g.natDegree=2) :
    ∃ δ : ℝ, 1≤4*δ ∧ Tendsto (fun X => A.avg X (absence (f*g))) atTop (𝓝 δ) := by
  let K := SplittingDensity.SplitField (f*g)
  let : Normal ℚ K := SplittingField.instNormal ((f*g).map (Int.castRingHom ℚ))
  let Y := rootType K f
  let Z := rootType K g
  obtain ⟨hs,gs⟩ := common_normal_split hm gm
  have dy : Fintype.card Y=2 := (root_action_size K hm hi hs).trans hd
  have dz : Fintype.card Z=2 := (root_action_size K gm gi gs).trans gd
  let : Nonempty Y := Fintype.card_pos_iff.mp (dy.symm ▸ (by decide : 0<2))
  let : Nonempty Z := Fintype.card_pos_iff.mp (dz.symm ▸ (by decide : 0<2))
  let fs : Bool → ℤ[X] := fun b => if b then g else f
  let w (v : Bool → ℕ) : ℝ := if v false=0 ∧ v true=0 then 1 else 0
  let δ := uniform (Aut K) (fun h => w (fun i => fixed K (fs i) h))
  have bound := two_quadratic_derangement_bound Y Z dy dz
    (root_action_transitive K hm hi) (root_action_transitive K gm gi)
  have hyp : ∀ i, Good (fs i) ∧ ((fs i).map (Int.castRingHom K)).Splits := by
    intro i
    cases i
    · exact ⟨⟨hm,by change 0<f.natDegree;omega,hi.separable⟩,hs⟩
    · exact ⟨⟨gm,by change 0<g.natDegree;omega,gi.separable⟩,gs⟩
  have lim := observable_mean A fs K hyp w
  refine ⟨δ,bound,?_⟩
  apply mean_of_change A (b:=fun p => w (fun i => primeRoots (fs i) p)) 0
  · intro p _ pp
    exact absence_mul pp f g
  · exact lim

#print axioms irreducible_absence_limit
#print axioms quadratic_pair_absence_limit
end
end Arxiv.«2211.10788».RootObstruction
