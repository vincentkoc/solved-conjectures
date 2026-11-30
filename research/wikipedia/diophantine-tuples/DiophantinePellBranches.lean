import DiophantineDistinctBranches

/-! # The affine recurrence for each full branch of a fixed pair -/

namespace DiophantineTuple.RegularDescent

theorem second_extension {a b c : ℕ} (hab : IsSquare (a*b+1)) (hc : Compatible a b c) :
    regularExtension a b (regularExtension a b c) + c =
      (4*a*b+2)*regularExtension a b c + 2*(a+b) := by
  obtain ⟨r,hr'⟩ := hab
  obtain ⟨⟨s,hs'⟩,⟨t,ht'⟩⟩ := hc
  have hr : r^2=a*b+1 := by simpa [pow_two] using hr'.symm
  have hs : s^2=a*c+1 := by simpa [pow_two] using hs'.symm
  have ht : t^2=b*c+1 := by simpa [pow_two] using ht'.symm
  have h1 := regular_value hr hs ht
  have hu : (r*s+a*t)^2=a*regularExtension a b c+1 := calc
    _ = r^2*s^2+a^2*t^2+2*r*s*a*t := by ring
    _ = _ := by rw [hr,hs,ht,h1]; ring
  have hv : (r*t+b*s)^2=b*regularExtension a b c+1 := calc
    _ = r^2*t^2+b^2*s^2+2*r*t*b*s := by ring
    _ = _ := by rw [hr,hs,ht,h1]; ring
  have hterm : 2*r*(r*s+a*t)*(r*t+b*s) =
      2*r*s*t*(r^2+a*b)+2*r^2*(b*s^2+a*t^2) := by ring
  rw [regular_value hr hu hv,h1,hterm,hr,hs,ht]
  ring

theorem branch_recurrence {a b e : ℕ} (hab : IsSquare (a*b+1)) (he : Compatible a b e)
    (k : ℕ) :
    let x := fun i : ℕ => (regularExtension a b)^[i] e
    x (k+2)+x k = (4*a*b+2)*x (k+1)+2*(a+b) := by
  have h : Compatible a b ((regularExtension a b)^[k] e) := by
    induction k with
    | zero => exact he
    | succ k ih => rw [Function.iterate_succ_apply']; exact compatible_regular hab ih
  simpa only [Function.iterate_succ_apply'] using second_extension hab h

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.second_extension
#print axioms DiophantineTuple.RegularDescent.branch_recurrence
