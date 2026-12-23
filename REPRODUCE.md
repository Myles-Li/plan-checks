# Reproduction and proof scope

Use a fresh extraction of version 1.1.0. The files at its root are the working directory. Run Python without optimization so assertions remain active. Python 3.13.7 was used. No GPU, service credentials, external execution engine or trained weights are needed.

## Local checks

```bash
python -B check.py integrity
python -B plans.py
python -B check.py offline
```

The integrity command reads SHA256SUMS. Run it before regenerating the paper. All other offline checks use the Python standard library. They print counts and fail on an assertion or child process error. The 1.1.0 release changes the presentation of the preprint and its build tools. The Lean package remains at 1.0.0.

| File | What it independently checks |
|---|---|
| plans.py | Serial simulator, batch cache, safe fallback, distance trials, verification with and without a chain, promise-aware merge and baselines |
| test.py | Graph-search closure and recursive path lengths, all 5,230 distinct orders compatible with a demonstration on 2 through 6 jobs, all partitions and designated chains through 5 jobs, paired graphs, first-failure comparisons, degree-three examples and rectangle obstructions |
| audit.py | Direct final coordinates instead of incremental insertion, including 864 stretch cases, 31,217 height-promise runs, the two-trial optimum for a two-layer candidate on a four-job instance |
| capped.py | Finite word rule, 12,000 interval merges, 512 parity patterns with multiple lanes |
| feedback.py | Earliest-name reconstruction on 33,866 forward DAGs of sizes 2 through 6, latest-name collision tests and closure checks |
| monotone.py | Feasibility rotations and promotions against a greedy oracle, including 119,700 decisions at size four |

The size-one control is additional. Both feedback modes are checked on the small orders, including the case where the second action fails. Lab.ask always yields Booleans. Lab.positions requires failure=True and returns zero-based failure indices or n on success. validate requires the expected number of layers and exactly that many Boolean results. A location such as 1 is never accepted as a success bit. Forward edges use increasing demonstration indices. The failure position implementation stops before any unobservable suffix. test.py checks every permutation of its small core examples through eight vertices and samples 2,000 permutations on its nine-vertex example. Other sample counts are in the scripts. Do not infer a general theorem from the enumerations.

## Lean 4

The exact toolchain is in lean-toolchain. The tested versions are Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. With elan, Git and a network connection, prepare dependencies from lakefile.toml and run the module.

```bash
lake update
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Sum Mathlib.Tactic.Ring Mathlib.Tactic.Linarith
lake build Proof
lake env leanchecker -v Proof
```

Alternatively, with a compiled dependency environment at the pinned revisions and its library directories on LEAN_PATH, use the following POSIX commands. Prepend the pinned Lean toolchain's bin directory to PATH when needed. This is the tested route. It does not need a copy of any other project's source.

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=2
lean --version
lean -j2 -o Proof.olean Proof.lean
leanchecker -v Proof
```

Target Proof explicitly. The module replay uses Lean's own kernel with the imports loaded. This is not a separate proof assistant or an independent check of all Mathlib. The source includes 23 axiom queries. The union reported was propext, Classical.choice and Quot.sound. There are no postulated lemmas or placeholders.

| Paper | Lean statements in namespace Plan | Exact boundary |
|---|---|---|
| Sections 1–2 | closureObs, closureSafe, stableTest, cutStep, reach, recover, discoveryUpper | Prefix and schedule invariance, injective stable time stamps and exact recovery on Fin n from the previous radius and bits. Enumeration cost and translating stamps into permutations are counted in the text. |
| Sections 3–4 | liftRound, forced, guardHard, grow, hardFamily, discoveryLower, budget, mainLower | For arbitrary r,m on exactly 2r+2+(2^r−1)m jobs, a common legal ranking and height cap 2r+2. Every finite uniform tape learner returning only an optimal ranking with probability at least 2/3 needs 3Q ≥ 2^m. Batch sizes may depend on history. All branches are budgeted. Observation is the Boolean function of every deadline, equivalent to first failure on a permutation. |
| Sections 5–7 | approximate, knownHeight, incompatible, peelRounds, residual, lanesCount | Stretched base chains of length t+1, equal-height conflicting worlds, output reduction, peeling equivalence for a positive residual bound, two-level merge, three-lane counting inequality conditional on aggregate counts. The construction and the reduction are separate declarations. |
| Sections 8–9 | critical, verifySharp, quadratic | Critical chain existence for an optimal bounded legal leveling, acceptance equivalence with the given demonstration and the stated comparison specification of each swap. Rectangle test count given that each single hole changes some test. Concrete serialization, adversarial verification budgets and the conversion to holes are paper arguments. |
| Sections 10–14 | pairBound, contact, missingColumns, readPair, latestDirect, namedForce, earliest | Segment pair bounds with an entry cap, columns, local name rules and the earliest-level characterization under monotone readiness. The finite-word optimization, varying chain widths, degree-three construction, named-oracle induction, noise amplification, insertion bound and trial realizations are not fully formalized. |

The main numerical lower bound also uses padding, averaging over general random tapes and elementary arithmetic from the paper. Hard is a bound on the mass of output disagreements. Wins evaluates success per input, and Optimal requires legality plus fitting every attainable layer bound. All graphs are represented by generating edges. The witnesses use a common ranking that may have ties. Sorting by rank with any fixed tie order supplies the demonstration.

## Experiments and PDF

For the optional experiments and paper checks, install requirements.txt in an isolated Python environment. For the paper, also install Tectonic on PATH and see [the build notes](BUILD.md) for the official style and offline use. The version pins name the direct dependencies tested. Wheel availability, numerical libraries and operating system scheduling can affect portability and timing.

```bash
python -m pip install -r requirements.txt
python -B check.py metadata
python -B check.py timing
python -B check.py paper
```

metadata.py streams the three UTF-8 TaskBench files at the commit named in the README. Each row is filtered by the criteria in Section 16. The program prints the SHA-256 of each nonblank line stream with normalized line endings. BPOP uses only the pinned index, standard edges and posterior summaries. No repository code is imported. If a host is unavailable the data-dependent checks fail explicitly. The offline tests remain usable.

The metadata command reruns bench.py, fixed.py and agents.py. It checks selected totals against the paper. In particular compare 1,498 / 1,520 / 1,547 for Middle, greedy and Distance, and 470 unaided exact / 985 unsafe / 403 accepted / 1,271 safe-fallback exact for the certificate selector at seed 17. The two BPOP thresholds accept 4 and 2 of the 5 matched cases. The three seeds repeat training on the same workflows. Counts labelled training charge simulated traces per used training row and fold. Experiment code also computes reference labels and diagnostics. Only the designated reward vector enters each training call. Inference receives names in demonstration order. Running the other target arms does not supply additional features. A graph-defined mixed subset is used, so these are conditional results.

The timing command runs latency.py with eight local worker threads. Only a single deployment is measured after setup. The ten-deployment column extrapolates from those means. bench.py reports separate CPU simulator timings. Timing results are illustrative and intentionally excluded from exact checks.

The paper command builds paper.tex in an automatically removed directory. It fetches the pinned style if it is absent locally. It checks all 20 pages against the packaged PDF, including extracted page text, authorship metadata, citations and link targets, then checks layout and embedded fonts on the rebuild. Link checks use the annotations and named targets in the PDF. They do not test availability of external sites. Inspect the rendered pages as well. The [original text](paper.txt) retains its 1.0.0 pagination for comparisons. Its 20 numbered sections, Section 13.1, nine numbered statements, height table and both experimental tables are preserved in the preprint. The 18 numeric references now use author and year. The two Li papers from 2026 are distinguished by a and b.
