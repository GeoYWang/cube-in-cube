# f(5,7), f(5,8) and f(6,8): computer-assisted proofs

f(m,n) is the largest edge length of an m-dimensional cube contained in the unit n-cube.

| (m,n) | f(m,n) | |
|---|---|---|
| (5,7) | 1.0121020898801… | root of an explicit equation (Theorem 1 of the note) |
| (5,8) | 9√2 − 2√34 = 1.0660182716672… | f(5,8)² = 298 − 72√17 |
| (6,8) | f(3,4) = 1.0074347568842… | |

These were the last unknown values with n ≤ 8. The mathematical argument is in `note.pdf` (source: `note.tex`); this folder
holds the programs, problem files and logs for the statements marked "by computer" there.

**Status (1 January 2027):** draft, not peer-reviewed, not formalised. The note, the proofs and the programs were written by
Claude (Anthropic) in a dialogue with Yujia Wang.

## Running

Linux or macOS (named pipes), g++ or clang with C++17, Python 3 with numpy and scipy. From the root of the repository:

```
python3 cube78/src/run_all.py                                      # everything; the last line must be ALL PASS
python3 cube78/src/run_all.py D3 E5                                # single steps
python3 cube78/src/run_all.py constants local row58 S2 S3 S4 S5    # only (5,8)
python3 cube78/tests/run_tests.py                                  # the tests, after run_all.py
```

The complete run takes about ten minutes on two cores, most of it for `S5` and `H57`. The programs are compiled without fused
multiply-add and without processor-specific code, so the searches, and the numbers in the logs and in Table 2 of the note, do not
depend on the processor (checked for all searches with g++ and clang on x86-64, also with the checker in 64-bit arithmetic only, as
on Apple silicon).

| step | statement (numbers of the note) | program |
|---|---|---|
| `constants` | rounding of all constants in the problem files, root boxes; inequalities used in the written proofs | `verify_constants.py` (exact rationals) |
| `local` | neighbourhoods of the extremal matrices (Section 6.4) | `local_lemmas.py` (rational intervals) |
| `V46` | (5,7): Lemma 3.1 | `engine.cpp` → `checker.cpp` |
| `H57` | (5,7): Lemma 3.3 | `engine.cpp` → `checker.cpp` |
| `row` | (6,8): Lemma 4.2, except near the critical row | `rowlemma.cpp` |
| `D1`–`D4` | (6,8): Lemma 4.3(a), M = 1–4 | `engine.cpp` → `checker.cpp` |
| `E5` | (6,8): Lemma 4.3(b) | `engine.cpp` → `checker.cpp` |
| `row58` | (5,8): Lemma 5.2 | `rowlemma.cpp` |
| `S2`–`S5` | (5,8): Lemma 5.5, M = 2–5 | `engine.cpp` → `checker.cpp` |

## What has to be trusted

- **Not** `engine.cpp`. It only looks for certificates and writes the search tree with all multipliers to a pipe. The certificate
  streams are not stored; the checker reads them as they are made.
- `checker.cpp` (fewer than 200 lines: rebuilds the tree from the root box and verifies every step), `rowlemma.cpp`, `verify_constants.py`,
  `local_lemmas.py`, `exact.py`, `data.py`.
- `checker.cpp` and `rowlemma.cpp` use double precision. Every inequality is required with a margin that is much larger than the
  rounding errors (Section 6 of the note and the comments at the top of the programs).

## Files

- `src/data.py`: extremal matrices, rational enclosures of λ (unique zeros proved with Krawczyk's method), nodes and values of the two
  potentials P.
- `src/problems.py`: writes `problems/*.prob`.
- `logs/`: output of one complete run; `logs/run_all.log` is the summary.
- `tests/run_tests.py` runs all tests and writes their logs:
  - `recheck.py`: sampled certificates, verified again in exact rational arithmetic (`logs/recheck.log`).
  - `rowrule_test.py`: random points of boxes closed by the row rule; the gains are computed directly from the formulas (`logs/rowrule.log`).
  - `extremal.py`: the known extremal matrices are followed through the search trees; each of them must end in a local box or in a leaf
    that is closed by the row rule (`logs/extremal.log`).
  - `tamper.py`: damaged certificate files must be rejected, unless an exact check shows that they are still valid proofs
    (`logs/tamper_*.log`).
  - `fuzz_checker.cpp`: random tests of the two core routines of the checker (`logs/fuzz.log`).
  - `fuzz_rows.cpp`: numerical searches for counterexamples to Lemmas 4.2 and 5.2, independent of the programs in `src`
    (`logs/fuzz_rows.log`).
  - `checker_dump.cpp`: `checker.cpp` with an export of sampled certificates and of the paths of given points, used only by the first three
    tests.
