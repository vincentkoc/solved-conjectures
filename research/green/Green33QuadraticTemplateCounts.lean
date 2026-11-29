import Green33QuadraticWindowWidths

/-! Count the distinct positive size indices read from a real quadratic annulus, uniformly in its location. -/
namespace Green33UniformSizeWindows
open scoped Classical
private def positiveSide (U:ℂ) (pos:Bool) (z:ℤ):Prop:=
  if pos then 0 ≤ (z:ℝ)-U.re else (z:ℝ)-U.re < 0

def widthAt (T U:ℂ) (e:ℤ) (b V K:ℕ):Prop := ∀ z y:ℤ,∀ i j:ℕ, i<V → j<V → 0<b+i → 0<b+j →
  (⌊center T U z⌋+e).toNat=b+i → (⌊center T U y⌋+e).toNat=b+j →
  0≤((z:ℝ)-U.re)*((y:ℝ)-U.re) → |z-y|≤(K:ℤ)

private theorem branch_count {T U:ℂ} (e:ℤ) (pos:Bool) (b V K:ℕ) (width:widthAt T U e b V K) :
    ((Finset.range V).filter (fun i=>0 < b+i ∧ ∃ z:ℤ,positiveSide U pos z ∧
      (⌊center T U z⌋+e).toNat=b+i)).card ≤ 2*K+1 := by
  classical
  let hit:=(Finset.range V).filter (fun i=>0 < b+i ∧ ∃ z:ℤ,positiveSide U pos z ∧ (⌊center T U z⌋+e).toNat=b+i)
  change hit.card ≤ 2*K+1
  by_cases some:hit.Nonempty
  · obtain ⟨j,hj⟩:=some
    obtain ⟨idxj,jp,y,ys,readj⟩:=Finset.mem_filter.mp hj
    let Z:=Finset.Icc (y-(K:ℤ)) (y+(K:ℤ))
    let code (z:ℤ):=(⌊center T U z⌋+e).toNat-b
    have sub:hit⊆Z.image code:=by
      intro i hi
      obtain ⟨idxi,ip,z,zs,readi⟩:=Finset.mem_filter.mp hi
      have side:0 ≤ ((z:ℝ)-U.re)*((y:ℝ)-U.re):=by
        cases pos <;> simp [positiveSide] at zs ys
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr zs.le) (sub_nonpos.mpr ys.le)
        · exact mul_nonneg (sub_nonneg.mpr zs) (sub_nonneg.mpr ys)
      have delta:=width z y i j (Finset.mem_range.mp idxi) (Finset.mem_range.mp idxj)
        ip jp readi readj side
      change |z-y| ≤ (K:ℤ) at delta
      exact Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr (by obtain ⟨a,d⟩:=abs_le.mp delta;omega),by dsimp [code];rw [readi];omega⟩
    have size:Z.card=2*K+1:=by dsimp only [Z];rw [Int.card_Icc];omega
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq size)
  · rw [Finset.not_nonempty_iff_eq_empty.mp some,Finset.card_empty];omega

theorem template_count_of_width (T U:ℂ) (e:ℤ) (b V K:ℕ) (width:T≠0 → widthAt T U e b V K) :
    ((Finset.range V).filter (fun i=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=b+i)).card ≤
      1+2*(2*K+1) := by
  classical
  by_cases zero:T=0
  · subst T
    have sub:((Finset.range V).filter (fun i=>∃ z:ℤ,(⌊center 0 U z⌋+e).toNat=b+i))⊆{e.toNat-b}:=by
      intro i hi;obtain ⟨z,eq⟩:=(Finset.mem_filter.mp hi).2
      simp [center] at eq
      exact Finset.mem_singleton.mpr (by omega)
    have c:=Finset.card_le_card sub;rw [Finset.card_singleton] at c;omega
  let part (s:Bool):=(Finset.range V).filter (fun i=>0 < b+i ∧ ∃ z:ℤ,positiveSide U s z ∧ (⌊center T U z⌋+e).toNat=b+i)
  have sub:((Finset.range V).filter (fun i=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=b+i))⊆({0}∪part true)∪part false := by
    intro i hi;obtain ⟨idx,z,read⟩:=Finset.mem_filter.mp hi
    by_cases ip:0<b+i
    · rcases le_or_gt 0 ((z:ℝ)-U.re) with pos|neg
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨idx,ip,z,by simpa [positiveSide] using pos,read⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨idx,ip,z,by simpa [positiveSide] using neg,read⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr (by omega)))
  have cap:=(Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have nom:({0}∪part true).card ≤ 1+(part true).card:=by simpa using Finset.card_union_le ({0}:Finset ℕ) (part true)
  have l:(part true).card ≤ _:=branch_count e true b V K (width zero)
  have r:(part false).card ≤ _:=branch_count e false b V K (width zero)
  omega

theorem template_count (T U:ℂ) (e:ℤ) (b V:ℕ) :
    ((Finset.range V).filter (fun i=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=b+i)).card ≤
      1+2*(2*⌈‖T‖*Real.sqrt ((V:ℝ)+1)⌉₊+1) := by
  apply template_count_of_width
  intro nz z y i j
  exact translated_pair nz z y e b V i j

#print axioms template_count
end Green33UniformSizeWindows
