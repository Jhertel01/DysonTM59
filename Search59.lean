import DYR2
import DYR5
import DBLX
namespace TM59.Modules
open TM59.DYCP
theorem reversedPositive (m a : Nat) (hm : 0<m) : 0<revAcc m a := by
  rw [revAcc]; split
  · omega
  · apply reversedPositive; omega
termination_by m
decreasing_by apply Nat.div_lt_self <;> omega
theorem revBound (m a : Nat) : revAcc m a < (a+1)*10^(m+1) := by
  rw [revAcc]; split <;> rename_i h
  · have hp : 0<10^m := Nat.pow_pos (by decide)
    have H := Nat.mul_le_mul_left (a+1) hp
    rw [Nat.mul_one] at H
    rw [Nat.pow_succ,← Nat.mul_assoc]; omega
  · have H := revBound (m/10) (10*a+m%10)
    have u : 10*a+m%10+1≤(a+1)*10 := by omega
    have v := Nat.mul_le_mul_right (10^(m/10+1)) u
    have t : m/10+2 ≤ m+1 := by omega
    have w := Nat.mul_le_mul_left (a+1) (Nat.pow_le_pow_of_le (a:=10) (by decide) t)
    have eq : (a+1)*10*10^(m/10+1)=(a+1)*10^(m/10+2) := by
      rw [Nat.pow_succ 10 (m/10+1)]; ac_rfl
    rw [eq] at v; exact Nat.lt_of_lt_of_le H (Nat.le_trans v w)
termination_by m
decreasing_by apply Nat.div_lt_self <;> omega
theorem enoughSpace (m : Nat) : rev10 m < 5^(extra m+2) := by
  unfold rev10; rw [revAcc, extra]; split <;> rename_i h
  · change 0+m<25; omega
  · let q := m/10
    have hq : 0<q := by dsimp [q]; omega
    have u := revBound q (m%10)
    have T := Nat.mul_le_mul_right (10^(q+1)) (show m%10+1≤10 by omega)
    rw [Nat.mul_comm 10,← Nat.pow_succ] at T
    have W := Nat.pow_le_pow_of_le_left (show 10≤5^2 by decide) (q+2)
    rw [← Nat.pow_mul] at W
    have V := Nat.pow_le_pow_of_le (a:=5) (by decide) (show 2*(q+2)≤9*q+1+extra q+2 by omega)
    simpa only [Nat.mul_zero,Nat.zero_add] using Nat.lt_of_lt_of_le u (Nat.le_trans T (Nat.le_trans W V))
theorem copiedWord (m : Nat) : I m (Z 3 (U m))=(2^m-1)*(2^(m+3)+1) := by
  have hz : Z 3 (U m)=8*(U m) := by change 2*(2*(2*U m+0)+0)+0=8*U m; omega
  have H := valI m (Z 3 (U m))
  rw [Nat.mul_add,Nat.mul_one] at H
  rw [Nat.pow_add,Nat.mul_add,Nat.mul_one,← unary]
  change I m (Z 3 (U m))=U m*(2^m*8)+U m
  have he : 2^m*(Z 3 (U m)) = U m*(2^m*8) := by rw [hz]; ac_rfl
  rw [he] at H; have h := unary m; have := Nat.pow_pos (n:=m) (by decide : 0<2); omega

abbrev entry (n : Nat) := B 12 0 (U (2^n))
abbrev blank := B 1 0 0
abbrev hit (n : Nat) := Power5 (rev10 (2^n))
theorem round59 (n : Nat) : (hit n ∧ Halts (entry n)) ∨
    (¬hit n ∧ ∃ t, 0<t ∧ Runs t (entry n) (entry (n+1))) := by
  let m := 2^n
  have hm : 0<m := Nat.pow_pos (by decide)
  have C := dycp m hm
  rw [← copiedWord,← unary] at C
  have R := dyr2 m (U m) hm
  have eq : J (U (m-1))=U m := by
    change U (m-1+1)=U m; rw [show m-1+1=m by omega]
  have V := dyr5 (rev10 m) (extra m+1) (U (m-1)) (reversedPositive m 0 hm) (enoughSpace m)
  rw [eq,show extra m+1+3=4+extra m by omega] at V
  rcases V with ⟨p,h⟩|⟨p,h⟩
  · exact Or.inl ⟨p,haltTrans (transE ⟨_,C⟩ R) h⟩
  · have D := dblx m hm
    rw [eq] at h
    have z := transE R (transE h D)
    obtain ⟨t,z⟩ := z
    have H := join C z
    refine Or.inr ⟨p,2*m^2+5*m+5+t,by omega,?_⟩
    change Runs _ _ (B 12 0 (U (2^(n+1))))
    rw [show 2^(n+1)=2*m by rw [Nat.pow_succ 2 n]; exact Nat.mul_comm _ _]; exact H

theorem zeroStop (c : Cfg) (hc : c.1=0) : step c=none := by
  obtain ⟨q,l,r⟩ := c; change q=0 at hc; subst q; rfl
-- Determinism: every certified segment before HALT is a prefix of a halting run.
theorem prefixStop (seg : Runs k a b) (run : Runs t a c) (hc : step c=none) :
    ∃ u, k+u=t ∧ Runs u b c := by
  induction seg generalizing t with
  | refl => exact ⟨_,Nat.zero_add _,run⟩
  | cons st _ ih =>
    cases run with
    | refl => rw [hc] at st; contradiction
    | cons st' rest =>
      rw [st] at st'; cases st'
      obtain ⟨u,hu,v⟩ := ih rest; exact ⟨u,by omega,v⟩
theorem soundBudget (t n l r : Nat) (H : Runs t (entry n) (B 0 l r)) :
    ∃ i, hit i := by
  induction t using Nat.strongInductionOn generalizing n with
  | ind t ih =>
    rcases round59 n with ⟨p,_⟩|⟨_,k,hk,seg⟩
    · exact ⟨n,p⟩
    · obtain ⟨u,hu,rest⟩ := prefixStop seg H (zeroStop _ rfl)
      exact ih u (by omega) (n+1) rest
theorem roundAccess (n : Nat) : Halts blank ∨ E blank (entry n) := by
  induction n with
  | zero => exact Or.inr ⟨_,blankInit⟩
  | succ n ih =>
    rcases ih with h|h
    · exact Or.inl h
    · rcases round59 n with ⟨_,v⟩|⟨_,t,_,v⟩
      · exact Or.inl (haltTrans h v)
      · exact Or.inr (transE h ⟨t,v⟩)
theorem halts_iff_witness : Halts blank ↔ ∃ n, hit n := by
  constructor
  · rintro ⟨l,r,t,H⟩
    obtain ⟨u,_,v⟩ := prefixStop blankInit H (zeroStop _ rfl)
    exact soundBudget u 0 l r v
  · rintro ⟨n,p⟩
    rcases roundAccess n with h|h
    · exact h
    · rcases round59 n with ⟨_,v⟩|⟨no,_⟩
      · exact haltTrans h v
      · exact False.elim (no p)
/-- Independent digit-list view: take units first, then tens, etc. -/
def unitsFirst (m : Nat) : List Nat :=
  if m<10 then [m] else m%10 :: unitsFirst (m/10)
termination_by m
decreasing_by apply Nat.div_lt_self <;> omega
/-- Read the units-first list as a most-significant-first decimal numeral. -/
theorem reversalDigits (m a : Nat) :
    revAcc m a = (unitsFirst m).foldl (fun acc d => 10*acc+d) a := by
  rw [revAcc,unitsFirst]; split
  · rfl
  · exact reversalDigits (m/10) (10*a+m%10)
termination_by m
decreasing_by apply Nat.div_lt_self <;> omega
theorem halts_iff_positive_power :
    Halts blank ↔ ∃ n k : Nat, 1≤k ∧ rev10 (2^n)=5^k := by
  rw [halts_iff_witness]; constructor
  · rintro ⟨n,k,p⟩; exact ⟨n,k+1,by omega,p⟩
  · rintro ⟨n,k,h,p⟩; refine ⟨n,k-1,?_⟩
    rw [show k-1+1=k by omega]; exact p
def DysonStatement := ∀ n k : Nat, 1≤k → rev10 (2^n) ≠ 5^k
theorem halts_iff_not_Dyson : Halts blank ↔ ¬ DysonStatement := by
  rw [halts_iff_witness]
  constructor
  · rintro ⟨n,k,h⟩ S; exact S n (k+1) (by omega) h
  · intro h
    apply Classical.byContradiction; intro no
    apply h; intro n k hk eq
    apply no; refine ⟨n,k-1,?_⟩
    rw [show k-1+1=k by omega]; exact eq

theorem stuckRun (h : Runs t a b) (s : step a=none) : a=b := by
  cases h with
  | refl => rfl
  | cons st _ => rw [s] at st; contradiction
theorem stuckBudget (t n : Nat) (H : Runs t (entry n) c) (s : step c=none) : c.1=0 := by
  induction t using Nat.strongInductionOn generalizing n with
  | ind t ih =>
    rcases round59 n with ⟨_,l,r,k,seg⟩|⟨_,k,hk,seg⟩
    · obtain ⟨_,_,v⟩ := prefixStop seg H s
      rw [← stuckRun v (zeroStop _ rfl)]; rfl
    · obtain ⟨u,hu,v⟩ := prefixStop seg H s
      exact ih u (by omega) (n+1) v
/-- On the blank-tape orbit a missing transition is possible only at state zero. -/
theorem reachable_no_unused (H : E blank c) (s : step c=none) : c.1=0 := by
  obtain ⟨_,h⟩ := H
  obtain ⟨u,_,v⟩ := prefixStop blankInit h s
  exact stuckBudget u 0 v s
end TM59.Modules
