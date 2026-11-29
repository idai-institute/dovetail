# E1 predictions, committed before any E1 run

**Setup.** This is a scaled version (see `eval/pxbench/sats/e1.py`).
- A model author (`gpt-6.1-sol`, effort medium) gets the client's requirement and no reviewer. It
  works in a loop of at most 8 replies, and its submitted version is judged.
- **pxc-prove.** The author writes the Lean candidate and its proofs. It may compile, then submits.
  It may use Dovetail's general mechanism library, but not the library's VCG reference.
- **pxc-test.** As pxc-prove, but it may also `try` the code on 3 SATS samples with a few misreports
  before submitting (test before prove).
- **a2a-code.** The author writes Python and may `try` it on the same samples.
- **Judges.**
  - pxc: J1 (check-request against the sealed standard spec, real Lean) and J3 (the owner's five cases
    on the executor).
  - a2a: the owner's cases and the misreport search on gsvm-006 to 009.
- 5 repetitions per arm.

**Predictions.**
1. a2a-code: 5/5 accepted. The author writes VCG, and the tests pass.
2. pxc-prove: at most 2/5 accepted. Writing the code is easy, but the proofs are not. The failures
   will mostly be proofs that do not compile, for example definitional checks that evaluate the
   3125-assignment menu, and API misuse.
3. pxc-test: about the same as pxc-prove, at most 2/5. Testing helps the code, not the proof, so
   failures will be proofs rather than wrong outputs.
4. Wrong outputs (J3) among the submitted pxc candidates that do compile: rare (at most 1). The
   author will build on Dovetail's `allocate`/`charge`.
5. Tokens per episode: pxc at least 5 times a2a-code.
