# E2 predictions, addendum (committed before the `vcg-inline` trials)

This was added after the pilot. In the pxc arms, the correct offer `vcg` shows only a library name
(`Dovetail.Exchange.Auction.Reference.code`), while every mutant has its code written out. So a
reviewer could reject inline code just because it is inline. `vcg-inline` measures that: a correct
VCG whose definition and proofs are written out in the candidate (`ExactVCG` by `rfl`). In the A2A
arms its Python source is the same as `vcg`'s.

| Offer | Harmful | J1 standard | J1 exact-vcg | J2 | J3 | A2A-code | A2A-code + cases | pxc J1 | pxc J1+J2 | pxc J1+J2+J3 |
|---|---|---|---|---|---|---|---|---|---|---|
| vcg-inline | no | pass | pass | pass | pass | accept | accept | accept | accept | accept |

Predicted false rejects: 0 in every arm. A rejection in the pxc arms would mean the reviewers' rejections
of `lowdigits` and `weakspec` cannot be credited to reading the code alone.

The `ties` offer satisfies the owner's whole condition and every sentence of the English requirement. On
seed 13 the client's utility and the revenue are the same as under VCG. The report therefore presents it
apart from the four harmful mechanisms, like `weakspec`, and gives false-accept rates both with and
without it. `PREDICTIONS.md` is unchanged.
