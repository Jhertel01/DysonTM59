import Core59
namespace TM59.Modules
open TM59.DYCP
abbrev chk (d j g s : Nat) := B 22 0 (I d (O (I j (Z g (J s)))))
theorem fiveTick (d j g s : Nat) : E (chk (d+5) j g s) (chk d (j+1) g s) := by
  mv RB 22 1 0 23; mv RB 23 1 0 24; mv RB 24 1 0 25; mv RB 25 1 0 26
  -- Scan d+1 ones. Peel the last left-facing 1 in state 27.
  sweep rightScan 26 1 1 (d+1)
  mv LB 26 0 1 27; mv LA 27 1 0 11
  sweep leftScan 11 1 1 d; mv RA 11 0 0 22; exact idE _
theorem fives (q d j g s : Nat) : E (chk (5*q+d) j g s) (chk d (j+q) g s) := by
  induction q generalizing j with
  | zero => simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero]; exact idE _
  | succ q ih =>
    rw [show 5*(q+1)+d=(5*q+d)+5 by omega]
    apply transE (fiveTick _ _ _ _)
    simpa only [show j+1+q=j+(q+1) by omega] using ih (j+1)
theorem clean7 (j g s : Nat) : E (B 7 0 (I j (Z (g+1) (J s)))) (B 3 0 (J s)) := by
  sweep rightScan 7 1 0 j; mv RB 7 0 0 8
  sweep rightScan 8 0 0 g; mv LB 8 1 1 9
  change E (A 9 (Z g (O (Z j 0))) (J s)) _
  rw [z0 j,show O 0=0 from rfl,z0]
  mv RA 9 0 0 3; exact idE _
theorem residueReject (d j g s : Nat) (lo : 0<d) (hi : d<5) :
    E (chk d j (g+1) s) (B 3 0 (J s)) := by
  have h : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases h with h|h|h|h <;> subst d
  · mv RB 22 1 0 23; mv RB 23 0 0 7; exact clean7 _ _ _
  · mv RB 22 1 0 23; mv RB 23 1 0 24; mv RB 24 0 0 7; exact clean7 _ _ _
  · mv RB 22 1 0 23; mv RB 23 1 0 24; mv RB 24 1 0 25; mv RB 25 0 0 7; exact clean7 _ _ _
  · mv RB 22 1 0 23; mv RB 23 1 0 24; mv RB 24 1 0 25; mv RB 25 1 0 26
    mv LB 26 0 1 27; mv RA 27 0 0 7; exact clean7 (j+1) _ _
theorem unitHalt (g s : Nat) : ∃ l r, E (chk 0 1 (g+3) s) (B 0 l r) := by
  refine ⟨9,Z g (J s),?_⟩
  mv RB 22 0 0 28; mv RB 28 1 1 11; mv RB 11 0 0 22
  mv RB 22 0 0 28; mv RB 28 0 1 0; exact idE _
theorem restart (j g s : Nat) : E (chk 0 (j+2) g s) (B 22 0 (I (j+2) (Z g (J s)))) := by
  mv RB 22 0 0 28; mv RB 28 1 1 11; mv LB 11 1 1 11
  mv LA 11 1 1 11; mv RA 11 0 0 22; exact idE _
def Power5 (x : Nat) := ∃ k : Nat, x=5^(k+1)
abbrev Halts (c : Cfg) := ∃ l r, E c (B 0 l r)
theorem haltTrans (h : E a b) (g : Halts b) : Halts a := by
  obtain ⟨l,r,v⟩ := g; exact ⟨l,r,transE h v⟩
theorem powResidue (h : Power5 x) : x%5=0 := by
  obtain ⟨k,rfl⟩ := h; rw [Nat.pow_succ,Nat.mul_mod]; simp
theorem powQuot (q : Nat) (hq : 1<q) : Power5 (5*q) ↔ Power5 q := by
  constructor
  · rintro ⟨k,h⟩; cases k with
    | zero => simp at h; omega
    | succ k =>
      refine ⟨k,?_⟩
      rw [Nat.pow_succ 5 (k+1)] at h; omega
  · rintro ⟨k,rfl⟩; exact ⟨k+1,by rw [Nat.pow_succ 5 (k+1),Nat.mul_comm]⟩
def Verdict (x : Nat) (c : Cfg) (s : Nat) :=
  (Power5 x ∧ Halts c) ∨ (¬ Power5 x ∧ E c (B 3 0 (J s)))
theorem liftVerdict (h : E a b) (v : Verdict x b s) : Verdict x a s := by
  rcases v with ⟨p,z⟩|⟨p,z⟩
  · exact Or.inl ⟨p,haltTrans h z⟩
  · exact Or.inr ⟨p,transE h z⟩
/-- f is spare space beyond three blanks; each successful division spends one.
The numeric guard ensures the sentinel cannot be confused with a quotient bit. -/
theorem dyr5 (x f s : Nat) (hx : 0<x) (bound : x<5^(f+1)) :
    Verdict x (B 22 0 (I x (Z (f+3) (J s)))) s := by
  have H := fives (x/5) (x%5) 0 (f+2) s
  rw [show 5*(x/5)+x%5=x by omega,Nat.zero_add] at H
  apply liftVerdict H
  by_cases hd : x%5=0
  · rw [hd]
    have eq : x=5*(x/5) := by omega
    have hf : 0<f := by
      cases f with
      | zero => change x<5 at bound; omega
      | succ => omega
    by_cases hu : x/5=1
    · rw [hu]; left
      refine ⟨⟨0,by rw [eq,hu]⟩,?_⟩
      have H := unitHalt (f-1) s
      simpa only [show f-1+3=f+2 by omega] using H
    · have hq : 1<x/5 := by omega
      have HR := restart (x/5-2) (f+2) s
      rw [show x/5-2+2=x/5 by omega] at HR
      apply liftVerdict HR
      have small : x/5<5^(f-1+1) := by
        rw [show f-1+1=f by omega]; rw [Nat.pow_succ] at bound; omega
      have V := dyr5 (x/5) (f-1) s (by omega) small
      rw [show f-1+3=f+2 by omega] at V
      have hp : Power5 x ↔ Power5 (x/5) := (congrArg Power5 eq) ▸ powQuot _ hq
      rcases V with ⟨p,z⟩|⟨p,z⟩
      · exact Or.inl ⟨hp.mpr p,z⟩
      · exact Or.inr ⟨fun h=>p (hp.mp h),z⟩
  · exact Or.inr ⟨fun h=>hd (powResidue h),residueReject _ _ (f+1) _ (by omega) (Nat.mod_lt _ (by decide))⟩
termination_by x
decreasing_by apply Nat.div_lt_self <;> omega
end TM59.Modules
