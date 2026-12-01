import TuringMachine.TM59
import TuringMachine.TapeNumber
import Lean

/- TM59 DYCP, Lean 4.8.0, core only. Configuration = (state, LTN, RTN).
`Runs` counts successful primitive moves, not calls to an accelerated routine.
The two coordinate charts A and B below denote actual tape-number triples. -/
namespace TM59.DYCP
open TuringMachine59
abbrev Cfg := Nat × Nat × Nat
def step (c : Cfg) : Option Cfg := do
  let (q,l,r) := c
  let (w,d,p) ← tm59_transition q (TapeNumber.readSymbol r)
  let t := TapeNumber.writeSymbol r w
  let (l',r') := match d with
    | .L => TapeNumber.moveLeft l t
    | .R => TapeNumber.moveRight l t
  return (p,l',r')

inductive Runs : Nat → Cfg → Cfg → Prop
  | refl (c) : Runs 0 c c
  | cons : step a = some b → Runs k b c → Runs (k+1) a c

theorem join (h : Runs i a b) (g : Runs j b c) : Runs (i+j) a c := by
  induction h with
  | refl => simpa using g
  | cons s _ ih => simpa [Nat.succ_add] using Runs.cons s (ih g)

theorem single (h : step a = some b) : Runs 1 a b := .cons h (.refl _)
def B (q l r : Nat) : Cfg := (q,l,r)
private theorem Runs.castB (h : Runs t (B q a b) (B p c d))
    (ha : a=a') (hb : b=b') (hc : c=c') (hd : d=d') :
    Runs t (B q a' b') (B p c' d') := ha ▸ hb ▸ hc ▸ hd ▸ h
def A (q x y : Nat) : Cfg := (q,x/2,2*y+x%2)
def bit (b x : Nat) := 2*x+b
def ones : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => bit 1 (ones k x)

theorem snoc (k x : Nat) : ones k (bit 1 x) = ones (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (bit 1) ih

private theorem tape (b w r : Nat) (hb : b ≤ 1) (hw : w ≤ 1) :
    TapeNumber.readSymbol (bit b r) = b ∧
    TapeNumber.writeSymbol (bit b r) w = bit w r := by
  have h₁ : b = 0 ∨ b = 1 := by omega
  have h₂ : w = 0 ∨ w = 1 := by omega
  rcases h₁ with h|h <;> rcases h₂ with g|g <;> subst b <;> subst w <;>
    simp [TapeNumber.readSymbol, TapeNumber.writeSymbol, bit, Nat.add_mod]

private theorem leftB (h : tm59_transition q b = some (w,Dir.L,p))
    (hb : b ≤ 1) (hw : w ≤ 1) :
    step (B q l (bit b r)) = some (A p l (bit w r)) := by
  simp [step,B,A,(tape b w r hb hw).1,h,(tape b w r hb hw).2,
    TapeNumber.moveLeft,Nat.mul_comm]

private theorem rightB (h : tm59_transition q b = some (w,Dir.R,p))
    (hb : b ≤ 1) (hw : w ≤ 1) :
    step (B q l (bit b r)) = some (B p (bit w l) r) := by
  simp [step,B,(tape b w r hb hw).1,h,(tape b w r hb hw).2,TapeNumber.moveRight]
  unfold bit; constructor <;> omega

private theorem chart (hb : b ≤ 1) : A q (bit b x) y = B q x (bit b y) := by
  simp [A,B,bit]; omega

private theorem leftA (h : tm59_transition q b = some (w,Dir.L,p))
    (hb : b ≤ 1) (hw : w ≤ 1) :
    step (A q (bit b x) y) = some (A p x (bit w y)) := by
  rw [chart hb]; exact leftB h hb hw
private theorem rightA (h : tm59_transition q b = some (w,Dir.R,p))
    (hb : b ≤ 1) (hw : w ≤ 1) :
    step (A q (bit b x) y) = some (B p (bit w x) y) := by
  rw [chart hb]; exact rightB h hb hw

private theorem scanL (h : tm59_transition q 1 = some (1,Dir.L,q)) (k x y : Nat) :
    Runs k (A q (ones k x) y) (A q x (ones k y)) := by
  induction k generalizing y with
  | zero => exact .refl _
  | succ k ih =>
    rw [← snoc k y]
    exact .cons (leftA h (by decide) (by decide)) (ih _)

private theorem scanR (h : tm59_transition q 1 = some (1,Dir.R,q)) (k x y : Nat) :
    Runs k (B q x (ones k y)) (B q (ones k x) y) := by
  induction k generalizing x with
  | zero => exact .refl _
  | succ k ih =>
    rw [← snoc k x]
    exact .cons (rightB h (by decide) (by decide)) (ih _)

private def block (k : Nat) := ones k (bit 0 (ones k 0))
private theorem round (k r : Nat) :
    Runs (4*k+5) (B 12 (block k) (bit 1 r)) (B 12 (block (k+1)) r) := by
  unfold block
  have a := @leftB 12 1 0 13 (ones k (bit 0 (ones k 0))) r rfl (by decide) (by decide)
  have b := scanL (q:=13) rfl k (bit 0 (ones k 0)) (bit 0 r)
  have c := @leftA 13 0 0 14 (ones k 0) (ones k (bit 0 r)) rfl (by decide) (by decide)
  have d := scanL (q:=14) rfl k 0 (bit 0 (ones k (bit 0 r)))
  have e := @rightA 14 0 1 15 0 (ones k (bit 0 (ones k (bit 0 r)))) rfl (by decide) (by decide)
  have f := scanR (q:=15) rfl k 1 (bit 0 (ones k (bit 0 r)))
  have g := rightB (q:=15) (b:=0) (w:=0) (p:=16) (l:=ones k 1)
    (r:=ones k (bit 0 r)) rfl (by decide) (by decide)
  have h := scanR (q:=16) rfl k (bit 0 (ones k 1)) (bit 0 r)
  have i := rightB (q:=16) (b:=0) (w:=1) (p:=12)
    (l:=ones k (bit 0 (ones k 1))) (r:=r) rfl (by decide) (by decide)
  have H := Runs.cons a (join b (Runs.cons c (join d (Runs.cons e
    (join f (Runs.cons g (join h (single i))))))))
  have z : ones k 1 = ones (k+1) 0 := snoc k 0
  rw [z] at H
  exact (show k+(k+(k+(k+1)+1)+1)+1+1 = 4*k+5 by omega) ▸ H

private theorem prefixRun (k r : Nat) :
    Runs (2*k*k+3*k) (B 12 0 (ones k r)) (B 12 (block k) r) := by
  induction k generalizing r with
  | zero => exact .refl _
  | succ k ih =>
    rw [← snoc]
    have h := join (ih (bit 1 r)) (round k r)
    have e : 2*k*k+3*k+(4*k+5) = 2*(k+1)*(k+1)+3*(k+1) := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    exact e ▸ h

private theorem valOnes (k x : Nat) : ones k x + 1 = 2^k*(x+1) := by
  induction k with
  | zero => simp [ones]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, ← ih]
    simp [ones, bit]; omega

private theorem powPos (k : Nat) : 0 < 2^k := Nat.pow_pos (by decide)

/-- Lemma 1: complete all n copying rounds; the 12-to-17 move is not counted. -/
theorem lemma1 (n : Nat) (_hn : 1 ≤ n) :
    Runs (2*n^2+3*n) (B 12 0 (2^n-1))
      (B 12 (2^(2*n+1)-(2^n+1)) 0) := by
  have a := valOnes n 0
  simp only [Nat.zero_add,Nat.mul_one] at a
  have b := valOnes n (bit 0 (ones n 0))
  have c := congrArg (fun t => 2^n*t) a
  simp only [bit,Nat.add_zero,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at b
  simp only [Nat.mul_add,Nat.mul_one] at c
  have e : 2^(2*n+1) = 2^n*2^n*2 := by
    rw [show 2*n=n+n by omega, Nat.pow_succ,Nat.pow_add]
  have h₁ : ones n 0 = 2^n-1 := by omega
  have h₂ : block n = 2^(2*n+1)-(2^n+1) := by
    simp only [block,bit,Nat.add_zero,e]; omega
  have h := prefixRun n 0
  rw [h₁,h₂] at h
  simpa [Nat.pow_succ,Nat.mul_assoc] using h

private theorem scanB (h : tm59_transition q 1 = some (1,Dir.L,q)) (k l r : Nat) :
    Runs k (B q (ones k l) (bit 1 r)) (B q l (bit 1 (ones k r))) := by
  have H := scanL h k (bit 1 l) r
  rw [snoc] at H
  change Runs k (A q (bit 1 (ones k l)) r) (A q (bit 1 l) (ones k r)) at H
  simpa only [chart (by decide : 1 ≤ 1)] using H

/-- Lemma 2: scan the first n-1 ones in state 17, including the empty scan. -/
theorem lemma2 (n : Nat) (hn : 1 ≤ n) :
    Runs (n-1) (B 17 (2^(2*n)-(2^(n-1)+1)) 1)
      (B 17 (2^(n+1)-2) (2^n-1)) := by
  let k := n-1
  have hn' : n=k+1 := by dsimp [k]; omega
  let l := 2^(n+1)-2
  have hl : l+1+1 = 2^(n+1) := by
    dsimp [l]; rw [Nat.pow_succ]; have := powPos n; omega
  have a := valOnes k l
  have b := congrArg (fun t => 2^k*t) hl
  simp only [Nat.mul_add,Nat.mul_one] at b
  have eq : 2^(2*n) = 2^k*2^(n+1) := by rw [← Nat.pow_add]; congr 1; omega
  simp only [Nat.mul_add,Nat.mul_one] at a
  have h₁ : ones k l = 2^(2*n)-(2^k+1) := by rw [eq]; omega
  have z := valOnes k 0
  simp only [Nat.zero_add,Nat.mul_one] at z
  have h₂ : bit 1 (ones k 0) = 2^n-1 := by
    unfold bit; rw [hn',Nat.pow_succ]; omega
  have H := scanB (q:=17) rfl k l 0
  rw [h₁,h₂] at H; exact H

private theorem four17 (l r : Nat) :
    Runs 4 (B 17 (bit 0 (bit 1 (bit 1 (bit 1 l)))) (bit 1 r))
      (B 20 l (bit 1 (bit 0 (bit 0 (bit 0 (bit 1 r)))))) := by
  apply Runs.cons (leftB (q:=17) (b:=1) (w:=1) (p:=17) rfl (by decide) (by decide))
  apply Runs.cons (leftA (q:=17) (b:=0) (w:=0) (p:=18) rfl (by decide) (by decide))
  apply Runs.cons (leftA (q:=18) (b:=1) (w:=0) (p:=19) rfl (by decide) (by decide))
  apply Runs.cons (leftA (q:=19) (b:=1) (w:=0) (p:=20) rfl (by decide) (by decide))
  rw [chart (by decide : 1 ≤ 1)]; exact .refl _

/-- Lemma 3: four primitive moves from state 17 into state 20. -/
theorem lemma3 (n : Nat) (hn : 3 ≤ n) :
    Runs 4 (B 17 (2^(n+1)-2) (2^n-1)) (B 20 (2^(n-3)-1) (2^(n+4)-15)) := by
  let k := n-3
  have e : n=k+3 := by dsimp [k]; omega
  have p := powPos k
  have H := four17 (2^k-1) (4*2^k-1)
  rw [e]; simp only [Nat.pow_succ, Nat.add_sub_cancel] 
  simp only [bit] at H
  apply Runs.castB H <;> omega

private theorem squareForm (k : Nat) :
    2^(2*(k+3)+1) = (2^k*2^k)*128 := by
  rw [show 2*(k+3)+1 = (k+k)+7 by omega, Nat.pow_add,Nat.pow_add]

/-- Lemma 4: the state-20 scan stops at LTN=0. For n=3 it takes zero moves. -/
theorem lemma4 (n : Nat) (hn : 3 ≤ n) :
    Runs (n-3) (B 20 (2^(n-3)-1) (2^(n+4)-15))
      (B 20 0 (2^(2*n+1)-(7*2^(n-2)+1))) := by
  let k := n-3
  let p := 2^k
  have e : n=k+3 := by dsimp [k]; omega
  have pos : 0<p := powPos _
  let r := 64*p-8
  have ar : r+1+7=64*p := by dsimp [r]; omega
  have hmul := congrArg (fun t => p*t) ar
  change p*(r+1+7)=p*(64*p) at hmul
  rw [Nat.mul_add, Nat.mul_left_comm p 64 p] at hmul
  have z := valOnes k 0
  have a : ones k r+1=p*(r+1) := valOnes k r
  change ones k 0+1=p*1 at z
  rw [Nat.mul_one] at z
  have H := scanB (q:=20) rfl k 0 r
  change Runs k _ _
  apply Runs.castB H
  · change ones k 0=p-1; omega
  · rw [e]; simp only [Nat.pow_succ,bit]; dsimp [r,p] at *; omega
  · rfl
  · rw [e,squareForm,show k+3-2=k+1 by omega,Nat.pow_succ]
    change 2*ones k r+1=p*p*128-(7*(p*2)+1)
    omega

private theorem four20 (r : Nat) :
    Runs 4 (B 20 0 (bit 1 r)) (B 29 0 (bit 1 (bit 1 (bit 1 r)))) := by
  apply Runs.cons (leftB (q:=20) (b:=1) (w:=1) (p:=20) rfl (by decide) (by decide))
  apply Runs.cons (leftA (q:=20) (x:=0) (b:=0) (w:=1) (p:=21) rfl (by decide) (by decide))
  apply Runs.cons (leftA (q:=21) (x:=0) (b:=0) (w:=1) (p:=18) rfl (by decide) (by decide))
  apply single (rightA (q:=18) (x:=0) (b:=0) (w:=0) (p:=29) rfl (by decide) (by decide))

/-- Lemma 5: four moves into state 29, ending with the two encoded copies. -/
theorem lemma5 (n : Nat) (hn : 3 ≤ n) :
    Runs 4 (B 20 0 (2^(2*n+1)-(7*2^(n-2)+1)))
      (B 29 0 ((2^n-1)*(2^(n+3)+1))) := by
  let k := n-3
  let p := 2^k
  have pos : 1 ≤ p := powPos _
  have sq := Nat.mul_le_mul_left p pos
  simp only [Nat.mul_one] at sq
  have e : n=k+3 := by dsimp [k]; omega
  rw [e,squareForm,show k+3-2=k+1 by omega]
  simp only [Nat.pow_succ]
  change Runs 4 (B 20 0 (p*p*128-(7*(p*2)+1)))
    (B 29 0 ((p*2*2*2-1)*(p*2*2*2*2*2*2+1)))
  have prod : (8*p-1)*(64*p+1) = 512*(p*p)-56*p-1 := by
    rw [Nat.mul_sub_right_distrib,Nat.one_mul,Nat.mul_add,Nat.mul_one,
      Nat.mul_mul_mul_comm 8 p 64 p]
    omega
  apply Runs.castB (four20 (64*(p*p)-7*p-1))
  · rfl
  · unfold bit; omega
  · rfl
  · rw [show p*2*2*2=8*p by omega, show 8*p*2*2*2=64*p by omega,prod]
    unfold bit; omega

/-- The one move between Lemmas 1 and 2. It is not part of either scan. -/
theorem bridge (n : Nat) (hn : 1 ≤ n) :
    Runs 1 (B 12 (2^(2*n+1)-(2^n+1)) 0)
      (B 17 (2^(2*n)-(2^(n-1)+1)) 1) := by
  let l := 2^(2*n)-(2^(n-1)+1)
  have h : step (B 12 (bit 1 l) 0) = some (A 17 (bit 1 l) (bit 0 0)) :=
    leftB (b:=0) (r:=0) rfl (by decide) (by decide)
  rw [chart (by decide : 1 ≤ 1)] at h
  apply Runs.castB (single h)
  · simp only [bit,l]
    have a : 2^n = 2^(n-1)*2 := by
      conv => lhs; rw [show n=n-1+1 by omega, Nat.pow_succ]
    have b : 2^n ≤ 2^(2*n) := by
      rw [show 2*n=n+n by omega, Nat.pow_add]
      simpa using Nat.mul_le_mul_left (2^n) (powPos n)
    rw [Nat.pow_succ]; have := powPos (n-1); omega
  · rfl
  · rfl
  · rfl

private def exec : Nat → Cfg → Option Cfg
  | 0,a => some a
  | t+1,a => (step a).bind (exec t)
private theorem execSound (h : exec t a = some b) : Runs t a b := by
  induction t generalizing a with
  | zero => simp [exec] at h; subst b; exact .refl _
  | succ t ih =>
    cases s : step a with
    | none => simp [exec,s] at h
    | some c => exact .cons s (ih (by simpa [exec,s] using h))

/-- Complete DYCP contract for every positive unary length, including 1 and 2.
The only direct closed reductions in this proof are those two boundary cases. -/
theorem dycp (n : Nat) (hn : 1 ≤ n) :
    Runs (2*n^2+5*n+5) (B 12 0 (2^n-1)) (B 29 0 ((2^n-1)*(2^(n+3)+1))) := by
  by_cases h : 3 ≤ n
  · have H := join (lemma1 n hn) (join (bridge n hn) (join (lemma2 n hn)
      (join (lemma3 n h) (join (lemma4 n h) (lemma5 n h)))))
    have cost : 2*n^2+3*n+(1+(n-1+(4+(n-3+4))))=2*n^2+5*n+5 := by omega
    exact cost ▸ H
  · have cases12 : n=1 ∨ n=2 := by omega
    rcases cases12 with rfl|rfl <;> apply execSound <;> rfl

-- Individual transitive axiom reports (including the internal proof lemmas).
#print axioms step
#print axioms Runs
#print axioms join
#print axioms single
#print axioms Runs.castB
#print axioms snoc
#print axioms tape
#print axioms leftB
#print axioms rightB
#print axioms chart
#print axioms leftA
#print axioms rightA
#print axioms scanL
#print axioms scanR
#print axioms round
#print axioms prefixRun
#print axioms valOnes
#print axioms powPos
#print axioms lemma1
#print axioms scanB
#print axioms lemma2
#print axioms four17
#print axioms lemma3
#print axioms squareForm
#print axioms lemma4
#print axioms four20
#print axioms lemma5
#print axioms bridge
#print axioms execSound
#print axioms dycp
end TM59.DYCP
