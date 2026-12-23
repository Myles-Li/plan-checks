# Learning shortest parallel plans from batched serial trials

A workflow log says a transcript was produced before the cover was designed. Does the cover actually need the transcript? Suppose a sandbox lets you reorder all the steps and only tells you whether the run worked. How many sandbox runs would buy the shortest safe schedule, and what changes if you have to launch them all at once?

[Paper, 20 pages](paper.pdf) · [LaTeX source](paper.tex) · [Build the PDF](BUILD.md) · [Lean proof](Proof.lean) · [Reproduction and proof coverage](REPRODUCE.md)

[PFAST](https://doi.org/10.1109/TSE.2025.3572388) already parallelizes branches of dependency discovery. [BPOP](https://proceedings.mlr.press/v306/li26x.html) and [RPOS](https://arxiv.org/abs/2612.17451) study what can be inferred from varied traces. We ask how many trials are needed when the learner gets only a few opportunities to react to feedback. The lower bound applies even when the learner only needs a schedule.

**Version 1.1.0** replaces manual page breaks with a searchable LaTeX preprint. The statements, proofs, reported results, experimental code and Lean coverage are unchanged. The [original plain text](paper.txt) preserves the page markers and reference numbers of [version 1.0.0](https://github.com/Myles-Li/plan-checks/releases/tag/v1.0.0). Use the LaTeX file for edits and the current page layout.

## What changes with more feedback?

For **22 steps** and at most four necessary layers, any one-batch strategy with a uniform two-thirds guarantee needs at least **87,382 trials** in the worst case. Five batches suffice with at most 231 trials. A candidate four-layer plan accompanied by a proposed critical chain can be checked in one batch of four trials.

For n steps, r batches and B = 2^r − 1, the base-two logarithm of the minimax cost is n/B up to an additive O(log n). For any fixed factor α ≥ 1 and fixed additive slack, the leading term becomes n/(floor(α) B) at fixed r. The paper also gives sharp exponential rates under a height cap or a known height, and a degree-three obstruction.

One successful serial demonstration is always visible. Hidden prerequisites are fixed and conjunctive. A trial is a complete permutation from a reset state. Deployment has unit durations, shared completion state and unlimited workers. Independent conflicts, writes, alternatives and nondeterminism need additional modeling. A separate monotone extension checks earliest execution.

## Try the four-job example

Python 3.13 with only the standard library is enough. Run the following from this directory.

```bash
python -B plans.py
python -B check.py offline
```

Each tuple entry is a bit mask of predecessors in demonstration coordinates. In (0, 0, 1, 6), jobs 0 and 1 have no prerequisites. Job 2 needs 0. Job 3 needs 1 and 2. The output groups 0 and 1, then runs 2, then 3. The chain 0, 2, 3 proves that two layers are impossible. The last two numbers printed are the discovery trial count and batch count.

To check a proposed plan, serialize it once in layer order with each layer reversing the demonstration. Demand success. At each boundary move the two designated jobs to face each other and swap them. Demand failure. The trial list does not depend on intermediate answers. Rejecting a particular chain can leave an optimal plan.

For example, check the same proposal under either feedback model.

```python
from plans import Lab, checks, validate

rows = ((0, 1), (2,), (3,))
orders = checks(4, rows, (0, 2, 3))
for locations in (False, True):
    box = Lab((0, 0, 1, 6), failure=locations)
    assert validate(box.ask(orders), len(rows))
```

`ask` always returns success bits. Explicitly request `box.positions(orders)` for first-failure indices when enabled. The two interfaces share the same cache.

## Evidence and limits

The offline checks include exhaustive small graphs, bad witnesses, monotone alternatives and distinct rules for naming missing prerequisites. The optional experiments read only pinned public metadata. On 1,547 mixed TaskBench rows, a simple fixed suite found 1,498 shortest plans. With the same total number of trials, adaptive distance expansion found all 1,547. Sequential insertion also found every plan while spending fewer trials and waiting for more replies. The model experiment gave no reliable benefit for unaided planning. These are simulations, with no calls to live tools.

The principal Lean entry points are `Plan.mainLower`, `Plan.discoveryUpper`, `Plan.approximate`, `Plan.knownHeight`, `Plan.critical` and `Plan.verifySharp`. See [scope and remaining paper arguments](REPRODUCE.md). The proof uses Mathlib. The empirical results have separate checks.

## License and credit

The [MIT license](LICENSE) covers the project's original Python code, Proof.lean, build configuration, command examples and dependency list. The preprint starter and the build.py and check_pdf.py helpers carry their own [MIT notice](STYLE-LICENSE). Preserve both applicable notices when redistributing copies or substantial portions.

Original paper text, manuscript content in paper.tex and paper.txt, tables and documentation are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). For attribution use *Learning shortest parallel plans from batched serial trials*, Plan Checks contributors, [version 1.1.0](https://github.com/Myles-Li/plan-checks/tree/v1.1.0). Retain notices and identify changes. SHA256SUMS is a factual integrity manifest.

Third-party dependencies, data, cited material, names and fonts retain their own terms. The [pinned JMLR style](BUILD.md) is fetched separately and retains its upstream notices. See [font sources and notices](FONT-LICENSE) for the embedded subsets. No upstream data files, tool implementations, model weights, external papers or Mathlib sources are bundled. Metadata experiments require separate access to [TaskBench](https://huggingface.co/datasets/microsoft/Taskbench/tree/d12764a8fa650f49f50507a02c3e707c71c67621) and [BPOP](https://github.com/hollyli-dq/po_inference_agent/tree/f87e137dfa9d5ec936413328de3252ab7d4901f4). Observe their respective terms. The implementations are local reimplementations or explicit variants. The paper identifies the original algorithms and the role of OpenAI Codex.
