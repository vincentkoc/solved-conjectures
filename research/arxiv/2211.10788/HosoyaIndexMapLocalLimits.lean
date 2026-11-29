import LucasFibonacciAlmostPrimeClosure

/-! Congruence tests for an upper Hosoya value along a restricted index map. -/
namespace Arxiv.«2211.10788».QuadraticIndex
open CongruenceClosure ProgressionClosure AlmostPrimeClosure

/-- Parameter values with no upper bound in each prescribed residue test. -/
def LocalLimit (f : ℕ → ℕ) (W : ℕ → Prop) (w : ℤ) : Prop :=
  ∀ T : ℕ, 0<T → ∀ B : ℕ, ∃ n : ℕ, B<n ∧ W n ∧ (f n:ℤ) ≡ w [ZMOD T]

/-- A signed index in the congruence closure of the parameters is sufficient
and necessary. The finite fibre bound permits one modulus to test all indices. -/
theorem cofinal_index_map_iff (f : ℕ → ℕ) (hf : ∀ n, n≤f n) (W : ℕ → Prop)
    {r d E : ℕ} (hd : 0<d) (he : 0<E) (y : ℤ) :
    (∀ M : ℕ, 0<M → M.Coprime E → ∀ B : ℕ, ∃ n : ℕ, B<n ∧ W n ∧ Hit d r M y (f n)) ↔
      ∃ w : ℤ, signed (r+d*w)=y ∧ LocalLimit f W w := by
  classical
  constructor
  · intro all
    by_contra! fail
    let bd : ℕ := y.natAbs+r+2
    let S := (Finset.Icc (-(bd:ℤ)) (bd:ℤ)).filter (fun w => signed (r+d*w)=y)
    have bad (w : S) : ∃ T : ℕ, 0<T ∧ ∃ B : ℕ, ∀ n : ℕ, B<n → W n →
        ¬ (f n:ℤ) ≡ w.val [ZMOD T] := by
      have val := (Finset.mem_filter.mp w.property).2
      have nh := fail w.val val
      simp only [LocalLimit, not_forall, not_exists, not_and] at nh
      obtain ⟨T,tp,B,h⟩ := nh
      exact ⟨T,tp,B,h⟩
    choose T tp B badHit using bad
    let D := ∏ w : S, T w
    have dp : 0<D := Finset.prod_pos (fun w _ => tp w)
    obtain ⟨e,_,unit⟩ := exists_coprime_detector (d*D) y he
    have mp : 0<detector (d*D) y e := Nat.mul_pos
      (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd dp) y _))
      (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd dp) y _))
    obtain ⟨n,big,wn,hit⟩ := all _ mp unit (∑ i : S, B i)
    obtain ⟨w,cl,val,small⟩ := recover_parameter hd dp r (f n) e y hit
    have mem : w∈S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ?_,val⟩
      change w.natAbs≤bd at small
      omega
    let i : S := ⟨w,mem⟩
    have le : B i ≤ ∑ j : S, B j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have dv : T i ∣ D := Finset.dvd_prod_of_mem T (Finset.mem_univ i)
    exact badHit i n (le.trans_lt big) wn (cl.of_dvd (by exact_mod_cast dv))
  · rintro ⟨w,val,localHits⟩ M mp _ B
    let : NeZero M := ⟨mp.ne'⟩
    obtain ⟨T,tp,per⟩ := signed_forward_period M ((r:ℤ)+d*w)
    obtain ⟨n,big,wn,cl⟩ := localHits T tp (max B w.natAbs)
    have upper := hf n
    have wt : w≤(f n:ℤ) := by omega
    have mod := per ((r:ℤ)+d*(f n)) (by gcongr) ((cl.mul_left (d:ℤ)).add_left (r:ℤ))
    rw [val,show (r:ℤ)+d*(f n)=((r+d*f n:ℕ):ℤ) by push_cast; rfl,signed_nat] at mod
    exact ⟨n,by omega,wn,(ZMod.intCast_eq_intCast_iff ..).mp (by simpa only [Int.cast_natCast] using mod)⟩

#print axioms cofinal_index_map_iff
end Arxiv.«2211.10788».QuadraticIndex
