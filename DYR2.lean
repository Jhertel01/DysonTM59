import Core59
namespace TM59.Modules
open TM59.DYCP
def marks : Nat → Nat → Nat
  | 0,y => y
  | n+1,y => J (Z 9 (marks n y))
theorem markTrail (k y : Nat) : marks k (J (Z 9 y))=marks (k+1) y := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun t=>J (Z 9 t)) ih
abbrev sent (s : Nat) := J (J s)
abbrev work (m a : Nat) := I m (O (U a))
-- Decimal entry: an unprocessed unary number, an accumulator, and a protected tail.
abbrev decCfg (m a g s : Nat) := A 32 (work m a) (Z g (sent s))
-- State 58 and state 32 have identical action on 1; join only after this move.
theorem resume (m a g s : Nat) (target : Cfg)
    (h : E (A 33 (work m a) (O (Z g (sent s)))) target) :
    E (A 58 (Z g (work (m+1) a)) (sent s)) target := by
  sweep leftScan 58 0 0 g
  mv LA 58 1 0 33; exact h
theorem copyEntry (m s : Nat) : E (B 29 0 (I m (Z 3 s))) (A 58 (O (U m)) (sent s)) := by
  sweep rightScan 29 1 1 m
  mv RB 29 0 0 30
  mv RB 30 0 1 31
  mv LB 31 0 1 53
  mv LA 53 1 1 58
  exact idE _
theorem ten (x y : Nat) : E (A 32 (I 10 x) y) (A 32 x (marks 1 y)) := by
  mv LA 32 1 0 33; mv LA 33 1 0 34; mv LA 34 1 0 35; mv LA 35 1 0 36
  mv LA 36 1 0 37; mv LA 37 1 0 38; mv LA 38 1 0 39; mv LA 39 1 0 40
  mv LA 40 1 0 41; mv LA 41 1 1 32; exact idE _
theorem tens (q x y : Nat) : E (A 32 (I (10*q) x) y) (A 32 x (marks q y)) := by
  induction q generalizing y with
  | zero => exact idE _
  | succ q ih =>
    rw [show 10*(q+1)=10*q+10 by omega,← iis 10 (10*q) x]
    apply transE (ten _ _)
    simpa only [markTrail] using ih (J (Z 9 y))

-- Only the remainder 0..9 is dispatched finitely. The quotient and tail are arbitrary.
macro "readDigit" : tactic =>
  `(tactic| repeat first | mv LA 32 1 0 33 | mv LA 33 1 0 34 | mv LA 34 1 0 35
                         | mv LA 35 1 0 36 | mv LA 36 1 0 37 | mv LA 37 1 0 38
                         | mv LA 38 1 0 39 | mv LA 39 1 0 40 | mv LA 40 1 0 41)
macro "turnDigit" : tactic =>
  `(tactic| first | mv RA 32 0 0 42 | mv RA 33 0 1 32 | mv RA 34 0 1 33
                  | mv RA 35 0 1 34 | mv RA 36 0 1 35 | mv RA 37 0 1 36
                  | mv RA 38 0 1 37 | mv RA 39 0 1 38 | mv RA 40 0 1 39 | mv RA 41 0 1 40)
macro "writeDigit" : tactic =>
  `(tactic| repeat first | mv RB 32 0 0 42 | mv RB 33 0 1 32 | mv RB 34 0 1 33
                         | mv RB 35 0 1 34 | mv RB 36 0 1 35 | mv RB 37 0 1 36
                         | mv RB 38 0 1 37 | mv RB 39 0 1 38 | mv RB 40 0 1 39)
set_option maxHeartbeats 2000000 in
theorem digit (d a y : Nat) (hd : d<10) :
    E (A 32 (work d a) y) (B 42 (O (U (a+d))) y) := by
  have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h <;> subst d <;> readDigit <;> turnDigit <;> writeDigit <;> exact idE _
theorem splitDecimal (m a y : Nat) :
    E (A 32 (work m a) y) (B 42 (O (U (a+m%10))) (marks (m/10) y)) := by
  have split : work m a = I (10*(m/10)) (work (m%10) a) := by
    unfold work; rw [iis]; congr 1; omega
  rw [split]; exact transE (tens _ _ _) (digit _ _ _ (Nat.mod_lt _ (by decide)))

theorem rewind44 (a tail : Nat) : E (B 42 (O (U a)) (J tail))
    (B 30 0 (I a (O (J tail)))) := by
  mv LB 42 1 1 43; mv LA 43 0 0 44
  sweep leftScan 44 1 1 a; mv RA 44 0 0 30; exact idE _
theorem timesTenTick (z r : Nat) :
    E (B 30 (O (U z)) (J r)) (B 30 (O (U (z+10))) r) := by
  mv LB 30 1 0 45; mv LA 45 0 1 46
  sweep leftScan 46 1 1 z
  mv LA 46 0 1 47; mv LA 47 0 1 48; mv LA 48 0 1 49
  mv LA 49 0 1 50; mv LA 50 0 1 51; mv LA 51 0 1 52
  mv LA 52 0 1 31; mv LA 31 0 1 53; mv RA 53 0 1 29
  sweep rightScan 29 1 1 8
  sweep rightScan 29 1 1 z
  mv RB 29 1 1 29; mv RB 29 0 0 30
  change E (B 30 (O (J (I z (U 9)))) r) _
  rw [ui]; rw [show 9+z=z+9 by omega]; exact idE _
theorem timesTen (a z tail : Nat) :
    E (B 30 (O (U z)) (I a tail)) (B 30 (O (U (z+10*a))) tail) := by
  induction a generalizing z with
  | zero => exact idE _
  | succ a ih =>
    apply transE (timesTenTick _ _)
    simpa only [show z+10*(a+1)=z+10+10*a by omega] using ih (z+10)

theorem gather (k h a g e v s : Nat) :
    E (B 54 (Z e (work (h+1) a)) (Z g (marks k (Z v (sent s)))))
      (A 58 (Z (g+e+9*k+v) (work (h+1+k) a)) (sent s)) := by
  induction k generalizing h g e with
  | zero =>
    sweep rightScan 54 0 0 g
    sweep rightScan 54 0 0 v
    mv RB 54 1 1 55; mv LB 55 1 1 53; mv LA 53 1 1 58
    change E (A 58 (Z v (Z g (Z e _))) _) _
    rw [zzs,zzs,show e+(g+v)=g+e+9*0+v by omega]; exact idE _
  | succ k ih =>
    sweep rightScan 54 0 0 g
    mv RB 54 1 1 55; mv LB 55 0 0 1; mv LA 1 1 0 56
    sweep leftScan 56 0 0 g
    sweep leftScan 56 0 0 e
    mv RA 56 1 1 57
    change E (B 57 (work (h+1) a) (Z e (Z g (Z 10 (marks k (Z v (sent s))))))) _
    rw [zzs,zzs,show 10+(g+e)=(9+g+e)+1 by omega]
    mv RB 57 0 1 54
    have H := ih (h+1) (9+g+e) 0
    simpa only [Nat.add_zero,show 9+g+e+9*k+v=g+e+9*(k+1)+v by omega,
      show h+1+1+k=h+1+(k+1) by omega] using H

theorem advance (q a g s : Nat) :
    E (B 42 (O (U a)) (marks (q+1) (Z g (sent s))))
      (A 58 (Z (g+9*(q+1)+1) (work (q+1) (10*a))) (sent s)) := by
  apply transE (rewind44 a _)
  apply transE (timesTen a 0 _)
  mv RB 30 0 1 31
  mv RB 31 1 0 54
  have H := gather q 0 (10*a) 9 1 g s
  simpa only [show 9+1+9*q+g=g+9*(q+1)+1 by omega,
    show 0+1+q=q+1 by omega,Nat.zero_add] using H

theorem finish (v g s : Nat) :
    E (B 42 (O (U (v+1))) (Z (g+1) (sent s)))
      (B 22 0 (I (v+1) (Z (g+4) s))) := by
  mv RB 42 0 0 59; sweep rightScan 59 0 0 g
  mv RB 59 1 0 48; mv LB 48 1 0 10
  mv LA 10 0 0 10; sweep leftScan 10 0 0 g
  mv LA 10 0 0 10; mv LA 10 0 0 10
  mv LA 10 1 1 11; sweep leftScan 11 1 1 v; mv RA 11 0 0 22
  change E (B 22 0 (I v (J (Z 2 (Z g (Z 2 s)))))) _
  rw [zzs,zzs,show 2+(g+2)=g+4 by omega]
  exact (show I v (J (Z (g+4) s)) = I (v+1) (Z (g+4) s) from trail ..) ▸ idE _

/-- Decimal reversal by repeated division, with an ordinary base-ten accumulator. -/
def revAcc (m a : Nat) : Nat :=
  if m<10 then 10*a+m else revAcc (m/10) (10*a+m%10)
termination_by m
decreasing_by apply Nat.div_lt_self <;> omega
abbrev rev10 (m : Nat) := revAcc m 0
def extra (m : Nat) : Nat :=
  if m<10 then 0 else 9*(m/10)+1+extra (m/10)
termination_by m
decreasing_by apply Nat.div_lt_self <;> omega

-- Transfer a completed nonempty continuation across the identical on-1 rows.
theorem resume22 (m a g s r : Nat)
    (H : E (decCfg (m+1) a g s) (B 22 0 r)) :
    E (A 58 (Z g (work (m+1) a)) (sent s)) (B 22 0 r) := by
  apply resume
  obtain ⟨t,h⟩ := H
  generalize hi : decCfg (m+1) a g s = ini at h
  generalize hf : B 22 0 r = fin at h
  cases h with
  | refl => have hh : (32:Nat)=22 := congrArg Prod.fst (hi.trans hf.symm); contradiction
  | cons st rest =>
    subst ini; subst fin
    have hh : step (decCfg (m+1) a g s) = some (A 33 (work m a) (O (Z g (sent s)))) := by
      change step (A 32 (bit 1 _) _) = _
      rw [chart59 (by decide : 1≤1)]
      simp [step,B,A,(tape 1 0 _ (by decide) (by decide)).1,
        (tape 1 0 _ (by decide) (by decide)).2,TuringMachine59.tm59_transition,
        TapeNumber.moveLeft,Nat.mul_comm]
    rw [hh] at st; cases st; exact ⟨_,rest⟩

theorem decimalRun (m a g s : Nat) (hm : 0<m) (hg : 0<g) :
    E (decCfg m (10*a) g s) (B 22 0 (I (revAcc m a) (Z (g+extra m+3) s))) := by
  apply transE (splitDecimal m (10*a) _)
  rw [revAcc,extra]
  split <;> rename_i hd
  · have q : m/10=0 := by omega
    rw [q,Nat.mod_eq_of_lt hd]; simp only [if_pos hd,Nat.add_zero]
    have H := finish (10*a+m-1) (g-1) s
    simpa only [show 10*a+m-1+1=10*a+m by omega,show g-1+1=g by omega,
      show g-1+4=g+3 by omega] using H
  · let q := m/10
    have hq : 0<q := by dsimp [q]; omega
    have H := advance (q-1) (10*a+m%10) g s
    rw [show q-1+1=q by omega] at H
    apply transE H
    have K := decimalRun q (10*a+m%10) (g+9*q+1) s hq (by omega)
    have ee : g+9*q+1+extra q+3=g+(9*q+1+extra q)+3 := by omega
    rw [ee] at K
    have PosResume {u b v t : Nat} (hu : 0<u)
        (h : E (decCfg u b v s) (B 22 0 t)) :
        E (A 58 (Z v (work u b)) (sent s)) (B 22 0 t) := by
      cases u with
      | zero => omega
      | succ j => exact resume22 _ _ _ _ _ h
    exact PosResume hq K
termination_by m
decreasing_by apply Nat.div_lt_self <;> omega

theorem dyr2 (m s : Nat) (hm : 0<m) :
    E (B 29 0 (I m (Z 3 s))) (B 22 0 (I (rev10 m) (Z (4+extra m) s))) := by
  apply transE (copyEntry _ _)
  cases m with
  | zero => omega
  | succ m =>
    have H := decimalRun (m+1) 0 1 s hm (by decide)
    rw [show 1+extra (m+1)+3=4+extra (m+1) by omega] at H
    exact resume22 m 0 1 s _ H
end TM59.Modules
