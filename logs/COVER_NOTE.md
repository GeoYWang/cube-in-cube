# Note on the last line of the cover logs

`logs/general/cover37_exact.log`, `cover45_exact.log` and `cover46.log` end with a line of the form
`COVER OK  bound: g >= G = ...  f <= 1/G`. For runs with local leaves this summary is too strong:

- LP leaves prove g(U) >= G on their boxes (exact weak-duality bound);
- linear leaves contain no canonical U;
- local leaves prove only g(U) >= g* by the local lemma (radius R).

The verifiers assert G >= g* (60-digit interval arithmetic), so all leaves together give g >= min(G, g*) = g*,
hence f <= 1/g*, the attained value. The printed 1/G (for example 1.0606601717798139 for (4,6)) is slightly below
1/g* = 3*sqrt(2)/4 and is not a valid bound. `code/cover46.py` and `code/cover_check.py` now print this distinction.
The proofs themselves are unchanged. Pointed out by B. Matschke (numberdb/numberdb-data#672, Dec 2026).
