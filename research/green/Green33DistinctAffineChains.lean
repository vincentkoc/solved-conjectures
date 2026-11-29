import Green33WeightedIncidenceMatrix
import Green33ProperTriplingPeak
import Green33FifthMaskTransport

/-! Counting distinct doubled inputs removes any factor depending on
the size of the doubling kernel from the two-step affine chain bound. -/
namespace Green33QuadraticDeficit
open Finset Green33DilatedProfile Green33CoreSpectrum Green33ReflectionRigidity Green33Multiplicity
open Green33FifthDeficit Green33TernaryDeficit
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem distinct_chain (D:Finset G) (c z:G) (st:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H):
    2*distinctInputs D (doubled D) z≤D.card+(D.filter (fun y=>triple y=z)).card+H+5:=by
  let f (y:G):=z-(y+y)
  let B:=D.filter (fun y=>f y∈D)
  let A:=D.filter (fun y:G=>triple y=z)
  let E:=univ.filter (fun s=>signedError D c s≠0)
  let U:=B.image (fun y=>y+y)
  let V:=(D \ B).image (fun w=>z-w)
  let W:=A.image (fun y=>y+y)
  have e:E.card≤H+4:=error_support D c full st H (by simpa using bd)
  have card:distinctInputs D (doubled D) z=U.card:=by
    unfold distinctInputs;congr 1;ext x
    constructor
    · intro h
      obtain ⟨hx,good⟩:=mem_filter.mp h
      obtain ⟨y,hy,eq⟩:=mem_image.mp hx
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by simpa only [f,eq] using good⟩,eq⟩
    · intro h
      obtain ⟨y,hy,eq⟩:=mem_image.mp h
      obtain ⟨d,b⟩:=mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image.mpr ⟨y,d,eq⟩,by simpa only [f,eq] using b⟩
  have inc:U⊆V∪W∪insert c E:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    obtain ⟨yy,gy⟩:=mem_filter.mp hy
    by_cases step:f y∈B
    · by_cases same:f y=y
      · apply mem_union_left;apply mem_union_right
        apply mem_image.mpr;refine ⟨y,mem_filter.mpr ⟨yy,?_⟩,rfl⟩
        dsimp only [triple]
        have h:=sub_eq_iff_eq_add.mp same
        rw [h];abel
      apply mem_union_right
      by_cases cent:y+y=c
      · rw [cent];exact mem_insert_self _ _
      apply mem_insert_of_mem;apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
      have second:f (f y)∈D:=(mem_filter.mp step).2
      have d:1≤diagonalReps D (y+y):=card_pos.mpr ⟨y,mem_filter.mpr ⟨yy,rfl⟩⟩
      have alt:f y+f (f y)=y+y:=by dsimp [f];abel
      have two:1<reps D (y+y):=one_lt_card.mpr
        ⟨(f y,f (f y)),mem_filter.mpr ⟨mem_product.mpr ⟨gy,second⟩,alt⟩,
         (y,y),mem_filter.mpr ⟨mem_product.mpr ⟨yy,yy⟩,rfl⟩,fun eq=>same (congrArg Prod.fst eq)⟩
      have dr:(1:ℝ)≤diagonalReps D (y+y):=by exact_mod_cast d
      have rr:(2:ℝ)≤reps D (y+y):=by exact_mod_cast two
      dsimp only [signedError];rw [if_neg cent];linarith
    · apply mem_union_left;apply mem_union_left
      exact mem_image.mpr ⟨f y,mem_sdiff.mpr ⟨gy,step⟩,by dsimp [f];abel⟩
  have l:=card_le_card inc
  have a:=card_union_le V W
  have b:=card_union_le (V∪W) (insert c E)
  have p:=card_insert_le c E
  have v:V.card≤(D\B).card:=card_image_le
  have w:W.card≤A.card:=card_image_le
  have u:U.card≤B.card:=card_image_le
  have sub:B⊆D:=filter_subset _ _
  have tot:=card_sdiff_add_card_eq_card sub
  change 2*distinctInputs D (doubled D) z≤D.card+A.card+H+5
  omega

theorem unique_peak_gap (D:Finset G) (c z u:G) (nonzero:triple u≠0)
    (st:reflectedPart D c=D) (full:D+D=univ) (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H)
    (big:64*(H+6)≤D.card) :32*(distinctInputs D (doubled D) z:ℝ)≤31*(D.card:ℝ) := by
  let k:ℝ:=D.card
  let b:ℝ:=(D.filter (fun y=>triple y=z)).card
  have K:64*((H:ℝ)+6)≤k:=by dsimp only [k];exact_mod_cast big
  have geom:Fintype.card G≤2*k*(k-b):=by
    have bb:(D.filter (fun y=>triple y=z)).card≤D.card:=card_filter_le ..
    dsimp only [k,b];rw [←Nat.cast_sub bb];exact_mod_cast proper_fiber_labels D full z u nonzero
  have volume:k^2≤2*(Fintype.card G:ℝ)+H:=by dsimp only [k];exact_mod_cast bd
  have kp:0<k:=by linarith only [K,Nat.cast_nonneg (α:=ℝ) H]
  have hs:(H:ℝ)≤k^2/2:=by nlinarith only [K,Nat.cast_nonneg (α:=ℝ) H,sq_nonneg (k-1)]
  have gap:k≤8*(k-b):=by apply le_of_mul_le_mul_left (a:=k) _ kp;nlinarith only [geom,volume,hs]
  have ch:2*(distinctInputs D (doubled D) z:ℝ)≤k+b+H+5:=by
    dsimp only [k,b];exact_mod_cast distinct_chain D c z st full H bd
  change 32*(distinctInputs D (doubled D) z:ℝ)≤31*k
  linarith only [ch,gap,K,Nat.cast_nonneg (α:=ℝ) H]

#print axioms distinct_chain
#print axioms unique_peak_gap
end Green33QuadraticDeficit
