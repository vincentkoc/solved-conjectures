import Green33WindowOutputEquality

/-! Two distant missing sites can isolate both labels of a unique output. -/
namespace Green33WindowTiles.Separated
open Finset Green33IntervalBlocks Green33ExactInterval Green33TranslateOverlap
open scoped Pointwise

private def high (d x : ℕ) : Prop := x=20*d ∨ x=22*d
private def low (d x : ℕ) : Prop := (x<2*d ∧ x≠d) ∨ (4*d≤x ∧ x<6*d ∧ x≠5*d) ∨ x=3*d
private def span (d t : ℕ) : Prop := 20*d≤t ∧ t<28*d ∧ t≠21*d ∧ t≠27*d

private theorem int_cover {d t : ℕ} (dp : 0<d) :
    (∃ x,high d x ∧ ∃ y,low d y ∧ x+y=t) ↔ span d t := by
  unfold high low span
  constructor
  · rintro ⟨x,hx,y,hy,sum⟩
    omega
  · rintro ⟨lo,hi,first,last⟩
    by_cases ok : low d (t-20*d)
    · exact ⟨20*d,Or.inl rfl,t-20*d,ok,by omega⟩
    · unfold low at ok
      exact ⟨22*d,Or.inr rfl,t-22*d,by omega,by omega⟩

private theorem int_unique {d x y a b : ℕ} (hx : high d x) (hy : low d y)
    (ha : high d a) (hb : low d b) (eq : x+y=a+b) : x=a ∧ y=b := by
  unfold high low at *
  omega

variable {N d : ℕ} [NeZero N]

/-- Two labels of the sparse summand. -/
noncomputable def sparsePart (N d : ℕ) [NeZero N] : Finset (ZMod N) := by
  classical
  exact univ.filter fun x => high d x.val

/-- Two almost complete integer blocks and one isolated label in between. -/
noncomputable def blockPart (N d : ℕ) [NeZero N] : Finset (ZMod N) := by
  classical
  exact univ.filter fun y => low d y.val

omit [NeZero N] in
private theorem val_small (room : 50*d≤N) (dp : 0<d) {x y : ZMod N}
    (hx : high d x.val ∨ low d x.val) (hy : high d y.val ∨ low d y.val) :
    (x+y).val=x.val+y.val := by
  apply ZMod.val_add_of_lt
  unfold high low at *
  omega

/-- The rectangle covers [20d,28d) except the sites 21d and 27d. -/
theorem exact_support (dp : 0<d) (room : 50*d≤N) (t : ZMod N) :
    t∈rect (sparsePart N d) (blockPart N d) ↔
      20*d≤t.val ∧ t.val<28*d ∧ t.val≠21*d ∧ t.val≠27*d := by
  classical
  constructor
  · intro ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    have hx : high d x.val := (mem_filter.mp (mem_product.mp h).1).2
    have hy : low d y.val := (mem_filter.mp (mem_product.mp h).2).2
    exact (int_cover dp).mp ⟨x.val,hx,y.val,hy,(val_small room dp (Or.inl hx) (Or.inr hy)).symm⟩
  · intro good
    obtain ⟨x,hx,y,hy,eq⟩ := (int_cover dp).mpr good
    have xn : x<N := by unfold high at hx;omega
    have yn : y<N := by unfold low at hy;omega
    refine mem_image.mpr ⟨((x:ZMod N),(y:ZMod N)),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by simpa [ZMod.val_natCast_of_lt xn] using hx⟩,
       mem_filter.mpr ⟨mem_univ _,by simpa [ZMod.val_natCast_of_lt yn] using hy⟩⟩,?_⟩
    change (x:ZMod N)+y=t
    rw [←Nat.cast_add,eq,ZMod.natCast_zmod_val]

/-- The support description comes from unique ordered inputs. -/
theorem injective_inputs (dp : 0<d) (room : 50*d≤N) :
    Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2)
      ((sparsePart N d ×ˢ blockPart N d : Finset _):Set _) := by
  classical
  rintro ⟨x,y⟩ hin ⟨a,b⟩ hab eq
  have hx : high d x.val := (mem_filter.mp (mem_product.mp hin).1).2
  have hy : low d y.val := (mem_filter.mp (mem_product.mp hin).2).2
  have ha : high d a.val := (mem_filter.mp (mem_product.mp hab).1).2
  have hb : low d b.val := (mem_filter.mp (mem_product.mp hab).2).2
  have sum := congrArg ZMod.val eq
  change (x+y).val=(a+b).val at sum
  rw [val_small room dp (Or.inl hx) (Or.inr hy),val_small room dp (Or.inl ha) (Or.inr hb)] at sum
  have same := int_unique hx hy ha hb sum
  exact Prod.ext (ZMod.val_injective _ same.1) (ZMod.val_injective _ same.2)

private theorem seed_mem (x : ZMod N) :
    x∈sparsePart N d∪blockPart N d ↔ high d x.val ∨ low d x.val := by
  classical
  simp [sparsePart,blockPart]

/-- The particular attained residue 23d has no representation using a
label incident to any nonzero difference smaller than d in the full seed. -/
theorem isolated_output (dp : 2≤d) (room : 50*d≤N) :
    let S := sparsePart N d∪blockPart N d
    let t : ZMod N := ↑(23*d)
    t∈rect (sparsePart N d) (blockPart N d) ∧ t∉nearEnds S (d-2)+S := by
  classical
  intro S t
  have positive : 0<d := by omega
  have tv : t.val=23*d := ZMod.val_natCast_of_lt (by omega)
  refine ⟨(exact_support positive room t).mpr (by rw [tv];omega),?_⟩
  intro hit
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
  obtain ⟨j,hj,marked⟩ := mem_biUnion.mp ha
  obtain ⟨jp,jl⟩ := mem_Icc.mp hj
  have js := jl.trans (min_le_left ..)
  have jn : j<N := by omega
  have bmem := (seed_mem b).mp hb
  have aS : a∈S := by
    rcases mem_union.mp marked with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hu).2
  have amem := (seed_mem a).mp aS
  have sum : a.val+b.val=23*d := by rw [←val_small room positive amem bmem,eq,tv]
  have special : a.val=20*d ∨ a.val=3*d := by unfold high low at amem bmem;omega
  have shift (u : ZMod N) (hu : u∈S) : (u+(j:ZMod N)).val=u.val+j := by
    have mem := (seed_mem u).mp hu
    rw [ZMod.val_add_of_lt, ZMod.val_natCast_of_lt jn]
    rw [ZMod.val_natCast_of_lt jn];unfold low high at mem;omega
  rcases mem_union.mp marked with h|h
  · have next := (seed_mem _).mp (mem_filter.mp h).2
    rw [shift a aS] at next
    unfold high low at next
    omega
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have us := (mem_filter.mp hu).1
    rw [shift u us] at special
    have prev := (seed_mem u).mp us
    unfold high low at prev
    omega

#print axioms sparsePart
#print axioms blockPart
#print axioms exact_support
#print axioms injective_inputs
#print axioms isolated_output
end Green33WindowTiles.Separated
