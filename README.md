# The MDS conjecture over finite fields of even order

A Lean 4 proof, using Mathlib, of the linear MDS conjecture for finite fields of
even order:

> Let `K` be a finite field with an even number `q` of elements and let
> `2 ≤ k ≤ q`. The maximum length of a `k`-dimensional linear maximum distance
> separable (MDS) code over `K` is `q + 2` if `k = 3` or `k = q − 1`, and
> `q + 1` otherwise.

The theorem is `EvenOrderMDS.maximum_length_of_MDS_code`, stated in
[`Challenge.lean`](Challenge.lean) and proved in [`Solution.lean`](Solution.lean).
It uses only the axioms `propext`, `Quot.sound` and `Classical.choice`. The
written proof is in [`docs/report.pdf`](docs/report.pdf).

**AI Disclosure:** the autoformalization process was done by Claude.

## Build

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh  # Linux with bubblewrap
```

The repository follows the layout for [Palomar](https://submit.palomar-registry.org/)
submissions.

## Note

This repository was last force-pushed on December 20, 2026 to make the README
cleaner, with small wording edits to `formalization.yaml` and
`supplementary/verification/README.md`. The original commit date was kept because
the change is minimal. The Lean code and the report are identical to the original
from October 14, 2026, which you can view in the copy preserved by Palomar
[here](https://github.com/PalomarArchive/PranavaKCode--EvenOrderMDS--5612d0673af7/tree/1e7d9f0fc719de64230edd473411b23e2a8ed72b).

## License

[Apache 2.0](LICENSE)
