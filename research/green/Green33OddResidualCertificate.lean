import Green33OddResidualTarget

/-! A finite certificate at any center of an ordinary full cyclic basis. -/
namespace Green33OddResidual
open Finset Green33LongShift Green33AsymmetricGap Green33Multiplicity Green33TranslateOverlap
open Green33BipartiteEnergy Green33ReflectionRigidity Green33TailEnergy
open scoped Pointwise

/-- h counts high core fibers, D is the largest core difference at a long shift,
V is residual mass at high fibers, P is the trimmed common-sum mass,
F counts missed residual pairs and Y is the size of the symmetric target. -/
structure Data (k g u M L h D V P F Y : ℝ) : Prop where
  hn : 0≤h
  dn : 0≤D
  dm : D≤M
  vn : 0≤V
  vc : V≤u^2
  fn : 0≤F
  fc : F≤u^2
  yn : 0≤Y
  high : (L-2)*h≤g+u+2
  joint : D*(D-2)+V≤g+u+2+2*h
  lower : 2*k*u≤g+5*u^2+2+2*(L*u^2+L^2*M*u+P)
  product : P≤D*V
  envelope : P≤D*(u^2-F)+(63/64)*u*F
  target : ((63/64)*u-2)*Y+u^2-F≤g+u+2

theorem finite_data {q : ℕ+} (A : Finset (ZMod q)) (full : A+A=univ)
    (c:ZMod q) {L:ℕ} (one : 1≤L) (short : L<q.val) :
    let U := A\reflectedPart A c
    let T := target A c
    ∃ h D V P : ℝ, Data A.card (gap A) U.card (maxDifference A) L h D V P
      (∑ b∈U,(misses U T b:ℝ)) T.card := by
  let G := ZMod q
  let C := reflectedPart A c
  let U := A\C
  let S := active C c L
  let Y := target A c
  let X := high C c L
  let T := univ.filter fun t:G => L<addOrderOf t
  let D := T.sup (diffReps C)
  have ne : T.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,by simpa [G,ZMod.addOrderOf_one] using short⟩⟩
  obtain ⟨t,mt,eq⟩ := exists_mem_eq_sup T ne (diffReps C)
  change D=diffReps C t at eq
  have long : L<addOrderOf t := (mem_filter.mp mt).2
  have nz : t≠0 := by rintro rfl;simp at long;omega
  have cs : C⊆A := filter_subset ..
  have dm : D≤maxDifference A := by
    rw [eq]
    apply LE.le.trans (b:=diffReps A t) (card_le_card (filter_subset_filter _ (product_subset_product cs cs)))
    exact le_sup (mem_erase.mpr ⟨nz,mem_univ _⟩)
  have bound (s:G) (hs:s∈S) : reps C s≤D := by
    rw [translated_core]
    have nb := (mem_sdiff.mp hs).2
    have ord : L<addOrderOf (s-c) := lt_of_not_ge fun h => nb (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact le_sup (mem_filter.mpr ⟨mem_univ _,ord⟩)
  let P := ∑ s∈S,(reps U s:ℝ)*reps C s
  let V := ∑ s∈X,(reps U s:ℝ)
  let F := ∑ b∈U,(misses U Y b:ℝ)
  have parts : (∑ s∈Y,(reps U s:ℝ))+F=(U.card:ℝ)^2 := by dsimp only [F];exact_mod_cast count_split U Y
  have hitpos : 0≤∑ s∈Y,(reps U s:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have vc : V≤(U.card:ℝ)^2 := by
    dsimp only [V]
    exact_mod_cast (sum_le_univ_sum_of_nonneg (s:=X) (f:=reps U) (fun _ => Nat.zero_le _)).trans (sum_counts U).le
  have joint := joint_budget A full c t L long
  change (diffReps C t:ℝ)*(diffReps C t-2)+V≤gap A+U.card+2+2*X.card at joint
  rw [←eq] at joint
  refine ⟨X.card,D,V,P,Nat.cast_nonneg _,Nat.cast_nonneg _,by exact_mod_cast dm,
    sum_nonneg fun _ _ => Nat.cast_nonneg _,vc,sum_nonneg fun _ _ => Nat.cast_nonneg _,
    by change F≤(U.card:ℝ)^2;linarith,Nat.cast_nonneg _,high_cost A full c L,joint,?_,?_,?_,target_cost A full c⟩
  · have z := trimmed_mass A c L
    change (∑ s:G,reps U s*reps C s)≤L*U.card^2+L^2*maxDifference A*U.card+∑ s∈S,reps U s*reps C s at z
    have zr : (∑ s:G,(reps U s:ℝ)*reps C s)≤(L:ℝ)*U.card^2+(L:ℝ)^2*maxDifference A*U.card+P := by
      dsimp only [P];exact_mod_cast z
    exact (weighted_order A full c).trans (by linarith only [zr])
  · have pp := sum_le_sum (s:=S) (fun s hs => Nat.mul_le_mul_left (reps U s) (bound s hs))
    rw [←sum_mul] at pp
    have vv : (∑ s∈S,reps U s)≤∑ s∈X,reps U s := sum_le_sum_of_subset sdiff_subset
    have p := pp.trans (Nat.mul_le_mul_right D vv)
    rw [Nat.mul_comm _ D] at p
    change P≤(D:ℝ)*V
    dsimp only [P,V];exact_mod_cast p
  · have env := target_envelope U C S Y (D:=(D:ℝ)) (θ:=(63/64:ℝ)*U.card)
      (Nat.cast_nonneg _) (by positivity) (fun s hs => by exact_mod_cast bound s hs) (by
        intro s hs ns
        have off : s∈univ.erase c := (mem_filter.mp (mem_sdiff.mp hs).1).1
        have no : ¬63*U.card≤64*reps C s := fun z => ns (mem_filter.mpr ⟨off,z⟩)
        have realLt : 64*(reps C s:ℝ)<63*U.card := by exact_mod_cast lt_of_not_ge no
        linarith)
    change P≤(D:ℝ)*((U.card:ℝ)^2-F)+(63/64:ℝ)*U.card*F
    rw [show (U.card:ℝ)^2-F=∑ s∈Y,(reps U s:ℝ) by linarith only [parts]]
    exact env

#print axioms finite_data
end Green33OddResidual
