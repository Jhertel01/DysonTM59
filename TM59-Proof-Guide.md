# TM59 blank-tape halting and Dyson’s statement

Version 1.0 · Lean 4.8.0 · 27 November 2026

`TM59.Modules.halts_iff_not_Dyson` proves that the supplied 59-state machine reaches state 0 from `(1,0,0)` if and only if Dyson’s statement, as defined here, is false. `halts_iff_positive_power` gives the witness form directly. Neither assertion decides whether the machine halts.

## What the formal statement means

Write \(r(x)\) for numerical decimal digit reversal, \(U(m)=2^m-1\), and \(S\) for
\[
 \forall n,k\in\mathbb N,\quad 1\le k\ \Longrightarrow\ r(2^n)\ne 5^k.
\]
The exponent \(n\) starts at zero. The exponent \(k\) is strictly positive: the shared value \(2^0=5^0=1\) is not a witness. `reversalDigits` identifies the machine-independent arithmetic definition of reversal with reading the ordinary units-first digit list in the opposite positional convention. Decimal leading zeros in the result have no numeric weight.

`Runs t c d`, imported unchanged from `DYCP.lean`, counts successful primitive TM59 transitions. `E c d` means that such a finite `t` exists. `Halts c` means that some such run ends at `(0,l,r)`. It does not mean that a transition lookup returned `none`. The theorem `reachable_no_unused` proves separately that from blank, a reachable configuration with no defined transition has state 0.

## How the modules fit

| Module | Entry and exit | Proof mechanism |
|---|---|---|
| Initialization | `(1,0,0)` to `(12,0,1)` | Two literal instructions, `blankInit`. |
| DYCP | Unary \(m>0\) to two unary copies with three intervening blanks | The unchanged five-lemma proof and bridge. `copiedWord` converts its product formula to the exact input of DYR2. |
| DYR2 | At state 29 with `1^m 0^3 saved`, to state 22 with `1^r(m) 0^G(m) saved`, LTN zero at both ends | Euclidean division by ten, digit transfer and compaction; `dyr2` holds for any natural-number saved tail. |
| DYR5 | At state 22 with a reversed block, a sufficiently long separator, and a saved tail beginning with 1 | `dyr5` supplies a finite run to state 0 if the input is a positive power of five, or to state 3 with exactly the saved tail otherwise. `enoughSpace` discharges its space condition for DYR2. |
| DBLX | `(3,0,U(m))` to `(12,0,U(2m))` for every positive \(m\) | After consuming \(j\) unary ones, the output has gained exactly \(2j\) ones. `doubleExit` repositions the head. |

An affirmative DYR5 verdict is a HALT in this round. A negative verdict means rejection in this round, not that no later round can halt. The new module theorems establish finite completion; unlike DYCP, they do not claim closed-form primitive running times.

## Why reversal and the separator are both correct

In the DYR2 invariant `decCfg m (10*a) g s`, \(m\) is the unprocessed number, \(a\) the mathematical decimal accumulator, \(g\) the current gap, and \(s\) the untouched saved tail. For \(q=\lfloor m/10\rfloor\) and \(d=m\bmod10\), `ten` and `tens` identify each complete group of ten with one mark. `digit` handles the ten possible remainders, independently of the size of the quotient or tail. The resulting unary block has length \(10a+d\).

If \(q>0\), `timesTen` prepares the next accumulator, `gather` compacts the marked quotient, and `advance` returns to a smaller problem with unprocessed number \(q\). The gap increases by \(9q+1\). If \(q=0\), `finish` removes the two temporary sentinel ones, keeps \(s\) intact and puts the head at the first output one. `copyEntry` supplies the initial gap parameter \(g=1\). Consequently the actual output separator is exactly \(G(m)=4+e(m)\), where
\[
 e(m)=
 \begin{cases}
 0,&m<10,\\
 9\lfloor m/10\rfloor+1+e(\lfloor m/10\rfloor),&m\ge10 .
 \end{cases}
\]
For example, the formula gives \(G(8)=4\), \(G(16)=14\), and \(G(32)=32\). These are illustrations of the general theorem, not its premises.

## How DYR5 uses the gap

`fiveTick` consumes five ones of the current input and adds one unary quotient mark. `fives` iterates that action for an arbitrary quotient. Nonzero remainder 1, 2, 3, or 4 triggers `residueReject` and `clean7`, which locate the saved tail and return to state 3. For zero remainder and quotient 1, `unitHalt` follows the state-28 HALT transition. A larger quotient restarts the test with one fewer separator blank. This distinguishes input 1 (rejection) from input 5 (acceptance).

Precisely, `dyr5` needs \(f+3\) blanks and \(0<x<5^{f+1}\) for input length \(x\). Dividing a multiple of five divides the bound by five, so spending one blank is safe whenever a new pass is needed. DYR2 supplies \(f=e(m)+1\) and \(x=r(m)\). `reversedPositive` and `enoughSpace` prove the two inequalities for the actual handoff without any assumptions about the digits of powers of two.

## Why the whole-machine theorem follows

`round59` instantiates the modules at \(m=2^n\). It proves that this round either finds a genuine witness and reaches HALT, or rejects and reaches the next exponent in a positive number of primitive steps. For completeness, `roundAccess` proves by induction that, for any specified exponent, the machine either already halted or reaches its entry. A witness there forces HALT.

For soundness, start with an actual finite run to state 0. The machine step is deterministic, and no step leaves state 0. `prefixStop` therefore identifies every certified rejecting round as a prefix of that run; `soundBudget` removes the strictly positive cost of that prefix. A finite halting run cannot consist entirely of rejecting rounds. The same argument applied to an arbitrary stuck endpoint proves `reachable_no_unused`.

## Reproduce and inspect

Use a fresh clone. Preserve the committed line endings because the manifest checks exact file bytes:

```text
git clone --config core.autocrlf=false https://github.com/Jhertel01/DysonTM59.git
cd DysonTM59
```

With Lean 4.8.0 on `PATH`, run the following from Windows Command Prompt or PowerShell in that folder:

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\Check-TM59.ps1
```

On Linux with Lean 4.8.0 already on `PATH`, run `bash Check-TM59.sh`. Both launchers verify the source manifest, use a fresh `run-…` directory, compile serially from source with `-j 1 -M 2048`, and compare the individual reports against `reference-axioms.log`. They leave the complete build and log intact. No mathlib, prebuilt `.olean` files, Lake changes, or external proof jobs are needed. The `-M` option is Lean’s per-process memory setting in megabytes, not an operating-system resource guarantee.

The audit contains 30 reports from the unchanged DYCP file and 90 reports for the other named definitions, abbreviations and theorems. `Audit.lean` requests the latter individually. The top-level theorem reports only `propext`, `Classical.choice`, and `Quot.sound`. The bundled transition table is the same isolated totalized definition used for DYCP: no supplied state/symbol row changed, and the catch-all returns `none`.
