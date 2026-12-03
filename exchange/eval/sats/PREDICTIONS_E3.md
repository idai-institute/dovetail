# E3 predictions, committed before any E3 run

**Setup.** This is a scaled version (see `eval/pxbench/sats/e3.py`).
- A model author (`gpt-6.1-sol`, effort medium) writes the marketplace's Python mechanism. It starts
  from greedy, inflated, reserve or lowdigits; ties is left out because it passes every check.
- The reviewer's judgement is deterministic:
  - the owner's cases (exact outputs);
  - a misreport search and an IR check on SATS samples gsvm-006 to 009;
  - in the typed arm, the regression set.
- Feedback is either typed (concrete counterexamples and cases, with the regression set enforced) or
  prose (one sentence per kind of failure, no numbers, no regression set).
- At most 6 revision rounds; 3 repetitions per start and arm.

**Verdicts on the starting points.**

| Start | Failures |
|---|---|
| greedy | cases, IR, truthfulness |
| inflated | cases only |
| reserve | cases only |
| lowdigits | cases only |

**Predictions.**
1. Both arms reach acceptance in most episodes: the author knows VCG and will move to it once told the
   mechanism is wrong. Predicted acceptance within 6 rounds: at least 10/12 per arm.
2. Typed feedback needs no more rounds than prose. Mean rounds to acceptance:
   - typed: at most 1.5;
   - prose: higher, especially for reserve and lowdigits, where "outcomes differ from what my owner
     expects" does not say how.
3. Regressions (a failure fixed in one round that fails again later):
   - typed: 0, because the regression set rejects any version that fails an earlier case;
   - prose: 0 to 2 in total.
4. An author that receives exact expected outputs may simply fit to the cases rather than fix the
   mechanism. That would show up as acceptance with code that still differs from VCG on other instances.
   We check the accepted code against VCG on all 20 fixtures and report it. Predicted: rare (at most 1
   episode).
