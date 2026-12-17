# WOWII 354: a verified counterexample

A 57-vertex tree has two centers and a 23-vertex total dominating set. The subgraph induced by the open neighborhood of all degree-two vertices has exactly 24 connected components, and the total domination number is exactly 23. Thus the published factor-½ version of WOWII #354 requires 23 to be at least 24.

The original Lean theorem `Wowii354.counterexample` proves the strict failure of the claimed inequality. The new `Wowii354.counterexample_exact`, `Wowii354.totalDominationNumber_eq`, and `Wowii354.components_exact` verify the exact quantities. The minimum is proved by injecting 23 vertices with pairwise disjoint open neighborhoods into any total dominating set and showing an attaining witness; the component count is an equality, with a representative in every component. All finite certificates use kernel reduction, not `native_decide`, and the exact source was independently replayed. The printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

The [official UHD JSON entry](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) explicitly includes the factor ½. Gebendorfer’s [§6](https://doi.org/10.5281/zenodo.21553771) refutes the factor-1 version; its five-vertex example attains equality for the current factor-½ statement, so it is not a counterexample to that statement. We do not claim priority or minimum order.

See [the original catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), [the mathematical proof and infinite family](PROOF.zh.md), and [the optional Python cross-check](verify354.py). The fixed 57-vertex result does not depend on Python. The infinite family is still a paper proof, not covered by these Lean declarations. No minimal-order claim is made.

## Construction for reviewers

Attach five group vertices to a hub. At each group vertex attach two separate paths of length four, each written group–u–a–x–d, and attach a new leaf to every a. Extend exactly one d by a new leaf e. The 57-vertex graph is a tree. A distance-11 path from e to a terminal in another group has as its two middle vertices the hub and the group of e; no pair avoiding e is farther than ten, so these are the two centers. The open neighborhood of the degree-two vertices consists of five group vertices, ten a vertices, ten d vertices, and the extended arm’s x and e. Its only edges form the path a–x–d–e, giving 27−3=24 components. The hub, the group of e, all ten a and all ten x, and the extended d form a 23-vertex total dominating set. Thus the conjectured lower bound is 24 but the total domination number is at most 23.

## Reproduce

Install elan. From this directory:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true WOWII354.lean
python3 verify354.py
```

Only the Lean command is needed to verify the exact finite theorems. The Python command is optional.

Lean is pinned to 4.33.1 and Mathlib to 0df444a360eaa60ab8c11dca51a86af692955474. Code is MIT; the mathematical write-up is CC BY 4.0.
