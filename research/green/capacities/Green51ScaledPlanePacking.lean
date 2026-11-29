import Green51FourDimensionalPacking

/-! # Packing repeated plane columns at every integral capacity -/

namespace Green51AffineRows
open Finset

theorem mass_scaled (b:ℕ) (w:Cell) (r:Row) : mass (b • w) r=b*mass w r := by
  induction b with
  | zero => simp [mass]
  | succ b ih => rw [succ_nsmul,mass_add,ih,Nat.succ_mul]

theorem split_scaled {R:Cell} {k:ℕ} (c d:Col) (b:ℕ)
    (p:Packed (R+b • atom (join c d)) k) : Packed (R+b • atom c+b • atom d) k := by
  induction b generalizing R with
  | zero => simpa using p
  | succ b ih =>
    have expanded : Packed ((R+b • atom (join c d))+atom c+atom d) k := by
      apply split_atom
      simpa only [succ_nsmul,add_assoc] using p
    have smaller : Packed ((R+atom c+atom d)+b • atom (join c d)) k := by
      simpa only [add_assoc,add_left_comm,add_comm] using expanded
    simpa only [succ_nsmul,add_assoc,add_left_comm,add_comm] using ih smaller

theorem extend_at_parity {w v:Cell} {k:ℕ} (sub:v≤w) (p:Packed v k) (pos:0<k)
    (same:∀ r,mass w r%2=k%2) : Packed w k := by
  have split : v+(w-v)=w := add_tsub_cancel_of_le sub
  have ext := pad p pos (z:=w-v) (fun r => by
    have h := congrArg (fun u => mass u r) split
    change mass (v+(w-v)) r=mass w r at h
    rw [mass_add] at h
    have a := packed_parity p r
    have b := same r
    omega)
  rwa [split] at ext

def ScaledNormal (w:Cell) (b:ℕ) := ∃ a t:ℕ,floorMass w=a+3*t ∧ Packed (b • w) (b*a+tiles (b*t))

theorem terminal_scaled {w:Cell} (stop:stuck w) (odd:∀ r,mass w r%2=1) (b:ℕ) :
    ScaledNormal w b := by
  have basic : Packed ((w 1) • atom 1) (w 1) := by simpa using packed_scale (packed_one one_cover) (w 1)
  by_cases bz:b=0
  · exact ⟨floorMass w,0,by omega,by simpa [bz,tiles] using packed_zero⟩
  have parity (r) : mass (b • w) r%2=b%2 := by rw [mass_scaled,Nat.mul_mod,odd];simp
  obtain single|⟨z,allRows,tight⟩ := rigidity (orientation w) (weight w)
    (fun a h => (live_weight w h).1) (stable_profile stop)
  · obtain ⟨r,missing⟩ := one_empty single
    have eq : mass w r=w 1 := by simp [row_decompose stop,rowMass,missing]
    have low : floorMass w=w 1 := le_antisymm ((inf'_le (mass w) (mem_univ r)).trans_eq eq)
      (le_inf' _ _ (fun s _ => by rw [row_decompose stop];omega))
    have pack := extend_packing (full_cell w) odd basic (eq ▸ odd r)
    exact ⟨w 1,0,by simpa using low,by simpa [tiles] using packed_scale pack b⟩
  · obtain ⟨t,same,rows⟩ := star_balance allRows tight
    obtain ⟨r,ne⟩ := (show ∀ z:Row,∃ r:Row,r≠z by decide +kernel) z
    have eq : mass w r=w 1+3*t := by rw [row_decompose stop,rows r ne]
    have low : floorMass w=mass w r := le_antisymm (inf'_le _ (mem_univ r))
      (le_inf' _ _ (fun s _ => by rw [row_decompose stop r,row_decompose stop s];exact Nat.add_le_add_left (tight r ne s) _))
    have sub : b • ((w 1) • atom 1+t • star z)≤b • w := by
      intro c
      exact Nat.mul_le_mul_left b (star_sub stop allRows same c)
    have p := packed_add (packed_scale basic b) (star_pack z (b*t))
    have base : Packed (b • ((w 1) • atom 1+t • star z)) (b*w 1+tiles (b*t)) := by
      simpa only [nsmul_add,smul_smul] using p
    have po := odd r
    rw [eq] at po
    have ev := (tiles_spec (b*t)).2
    have len : b*w 1+tiles (b*t)+2*((b*t+2)/3)=b*mass w r := by
      rw [eq,Nat.mul_add,show b*(3*t)=3*(b*t) by ring];omega
    have pos : 0<b*w 1+tiles (b*t) := by
      by_contra! fail
      have h₁ : b*w 1=0 := by omega
      have h₂ : b*t=0 := by omega
      have z₁ := (Nat.mul_eq_zero.mp h₁).resolve_left bz
      have z₂ := (Nat.mul_eq_zero.mp h₂).resolve_left bz
      omega
    refine ⟨w 1,t,low.trans eq,extend_at_parity sub base pos (fun s => ?_)⟩
    rw [←mass_scaled] at len
    have pr := parity r
    have ps := parity s
    omega

theorem normalize_scaled (w:Cell) (odd:∀ r,mass w r%2=1) (b:ℕ) : ScaledNormal w b := by
  generalize size:(∑ c,w c)=n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases stop:stuck w
    · exact terminal_scaled stop odd b
    · unfold stuck at stop
      push_neg at stop
      obtain ⟨c,d,_,_,ne,hc,hd,sep⟩ := stop
      obtain ⟨R,eq⟩ := split_two ne hc hd
      subst w
      obtain ⟨same,od⟩ := compress_min odd (fun r h ⟨x,y⟩ => sep r h x y)
      have lt : (∑ i,(R+atom (join c d)) i)<n := by
        rw [cell_size,cell_size] at size
        rw [cell_size];omega
      obtain ⟨a,t,lo,pack⟩ := ih _ lt _ od rfl
      rw [nsmul_add] at pack
      exact ⟨a,t,same ▸ lo,by simpa only [nsmul_add] using split_scaled c d b pack⟩

theorem multiple_width (w:Cell) (odd:∀ r,mass w r%2=1) (b:ℕ) :
    ∃ k,Packed (b • w) k ∧ b*floorMass w≤k+2*((b*(floorMass w/3)+2)/3) := by
  obtain ⟨a,t,lo,p⟩ := normalize_scaled w odd b
  have eq := (tiles_spec (b*t)).2
  have le : t≤floorMass w/3 := by omega
  have scaled := Nat.mul_le_mul_left b le
  refine ⟨_,p,?_⟩
  rw [lo,Nat.mul_add,show b*(3*t)=3*(b*t) by ring] at *
  omega
end Green51AffineRows

#print axioms Green51AffineRows.mass_scaled
#print axioms Green51AffineRows.split_scaled
#print axioms Green51AffineRows.extend_at_parity
#print axioms Green51AffineRows.ScaledNormal
#print axioms Green51AffineRows.terminal_scaled
#print axioms Green51AffineRows.normalize_scaled
#print axioms Green51AffineRows.multiple_width
