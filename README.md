# WOWII 354: a verified counterexample

A 57-vertex tree has two centers and a 23-vertex total dominating set. The subgraph induced by the open neighborhood of all degree-two vertices has exactly 24 connected components, and the total domination number is exactly 23. Thus the published factor-½ version of WOWII #354 requires 23 to be at least 24.

The original Lean theorem `Wowii354.counterexample` proves the strict failure of the claimed inequality. The new `Wowii354.counterexample_exact`, `Wowii354.totalDominationNumber_eq`, and `Wowii354.components_exact` verify the exact quantities. The minimum is proved by injecting 23 vertices with pairwise disjoint open neighborhoods into any total dominating set and showing an attaining witness; the component count is an equality, with a representative in every component. All finite certificates use kernel reduction, not `native_decide`, and the exact source was independently replayed. The printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

The [official UHD JSON entry](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) explicitly includes the factor ½. Gebendorfer’s [§6](https://doi.org/10.5281/zenodo.21553771) refutes the factor-1 version; its five-vertex example attains equality for the current factor-½ statement, so it is not a counterexample to that statement. We do not claim priority or minimum order.

See [the original catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), [the mathematical proof and infinite family](PROOF.zh.md), and [the optional Python cross-check](verify354.py). The fixed 57-vertex result does not depend on Python. The separate [family module](WOWII354Family.lean) now also proves the unbounded gap, without depending on the fixed graph or the Python check. No minimal-order claim is made.

## The infinite family is also formalized

For every integer q ≥ 2 there is a tree with 11q + 2 vertices and two centers. Its degree-two open-neighborhood induced subgraph has exactly 5q − 1 components, and its total domination number is exactly 4q + 3. For q ≥ 5 it refutes the factor-½ catalogue inequality; the gap is q − 4 and is unbounded. The Lean index is m = q − 2.

`Wowii354Family.exact_components` and `Wowii354Family.totalDominationNumber_eq` check the two exact invariants; `Wowii354Family.every_large_member`, `Wowii354Family.catalogue354_false`, and `Wowii354Family.unbounded_exact` give the refutation and quantitative consequence. These declarations use actual Mathlib trees, centers, degrees, and connected components. The independent strict replay checked the exact same source; all printed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The q = 5 member has 57 vertices; the repository does not claim smallest order, priority, or a Lean isomorphism between the two modules' vertex models.

## Construction for reviewers

Attach five group vertices to a hub. At each group vertex attach two separate paths of length four, each written group–u–a–x–d, and attach a new leaf to every a. Extend exactly one d by a new leaf e. The 57-vertex graph is a tree. A distance-11 path from e to a terminal in another group has as its two middle vertices the hub and the group of e; no pair avoiding e is farther than ten, so these are the two centers. The open neighborhood of the degree-two vertices consists of five group vertices, ten a vertices, ten d vertices, and the extended arm’s x and e. Its only edges form the path a–x–d–e, giving 27−3=24 components. The hub, the group of e, all ten a and all ten x, and the extended d form a 23-vertex total dominating set. Thus the conjectured lower bound is 24 but the total domination number is at most 23.

## Reproduce

Install elan. From this directory:

```sh
lake update
lake exe cache get
lake env lean -j1 -DElab.async=false -DwarningAsError=true WOWII354.lean
lake env lean -j1 -DElab.async=false -DwarningAsError=true WOWII354Family.lean
python3 verify354.py
```

The two Lean commands verify the finite and parameterized theorems. The Python command is optional.

Lean is pinned to 4.33.1 and Mathlib to 0df444a360eaa60ab8c11dca51a86af692955474. Code is MIT; the mathematical write-up is CC BY 4.0.
