import HosoyaBoundedParameterRecovery

/-! Recover a bounded signed fibre from a bilateral modular hit while keeping
the parameter's prescribed residue class. -/
namespace Arxiv.«2211.10788».RootObstruction
open CongruenceClosure ProgressionClosure AlmostPrimeClosure

private theorem nonnegative_lift (z : ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ t : ℕ, z≤t ∧ (t:ℤ) ≡ z [ZMOD m] := by
  let u : ℤ := z+(m:ℤ)*((z.natAbs:ℤ)+1)
  have one : (1:ℤ)≤ m := by exact_mod_cast hm
  have step : ((z.natAbs:ℤ)+1) ≤ (m:ℤ)*((z.natAbs:ℤ)+1) := by
    simpa using mul_le_mul_of_nonneg_right one (show 0≤(z.natAbs:ℤ)+1 by positivity)
  have non : 0≤u := by dsimp [u];omega
  refine ⟨u.toNat,?_,?_⟩ <;> rw [Int.toNat_of_nonneg non]
  · dsimp [u];omega
  · exact Int.modEq_iff_dvd.mpr ⟨-((z.natAbs:ℤ)+1),by dsimp [u];ring⟩

theorem recover_signed_parameter {d D : ℕ} (hd : 0<d) (hD : 0<D) (r e : ℕ) (y z : ℤ)
    (hit : signed (r+d*z) ≡ y [ZMOD detector (d*D) y e]) :
    ∃ w : ℤ, z ≡ w [ZMOD D] ∧ signed (r+d*w)=y ∧ w.natAbs≤y.natAbs+r+2 := by
  let M := detector (d*D) y e
  have mp : 0<M := Nat.mul_pos
    (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd hD) y _))
    (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd hD) y _))
  let : NeZero M := ⟨mp.ne'⟩
  obtain ⟨T,tp,per⟩ := signed_forward_period M ((r:ℤ)+d*z)
  obtain ⟨t,large,cl⟩ := nonnegative_lift z (Nat.mul_pos hD tp)
  have cd : (t:ℤ) ≡ z [ZMOD D] := cl.of_dvd (by exact_mod_cast Nat.dvd_mul_right D T)
  have ct : (t:ℤ) ≡ z [ZMOD T] := cl.of_dvd (by exact_mod_cast Nat.dvd_mul_left T D)
  have eq := per ((r:ℤ)+d*t) (by gcongr) ((ct.mul_left (d:ℤ)).add_left r)
  rw [show (r:ℤ)+d*t=((r+d*t:ℕ):ℤ) by push_cast;rfl,signed_nat] at eq
  have mid : ((lucasFibonacciSum (r+d*t):ℕ):ℤ) ≡ signed (r+d*z) [ZMOD M] :=
    (ZMod.intCast_eq_intCast_iff ..).mp (by simpa only [Int.cast_natCast] using eq)
  have h : Hit d r M y t := mid.trans hit
  obtain ⟨w,tw,val,bd⟩ := recover_parameter hd hD r t e y h
  exact ⟨w,cd.symm.trans tw,val,bd⟩

#print axioms recover_signed_parameter
end Arxiv.«2211.10788».RootObstruction
