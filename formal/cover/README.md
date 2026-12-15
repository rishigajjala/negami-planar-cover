# From a spherical cover to one peripheral component

[The final theorem](KMapPeripheral.lean) is

```lean
Negami.KMap.peripheral {D : Type} (G : Negami.KMap D) :
  ∃ E : Type, Nonempty (Negami.Peripheral E)
```


## Input and output

The [input](KMap.lean) is a finite [rotation system](../weights/Incidence.lean) on all the darts of a graph. A dart points out of its site. Its label is constant around the site, and the labels at the opposite ends of its incident edges form a permutation of the prescribed neighborhood. The label `none` denotes the apex. Each pair of successive integers starting at an even integer is one opposite pair among the six ordinary labels.

The sole numerical assumption is a positive total Euler characteristic. The number of links is strictly smaller than the sum of the numbers of sites and face circuits. This is weaker than requiring a connected spherical drawing. It allows the proof to change a matching without establishing connectedness of the changed drawing.

The [output](../map/Peripheral.lean) has Euler characteristic two, degree four, and exactly one marked sector at each site. All six labels occur among the marks on the exterior. Each bounded face has a noncrossing partition of its marks into complete stars. Each unmarked bounded face of length at least four contains four cyclically consecutive distinct labels. The theorem does not assume the existence of such a component, an extremal drawing, or simplicity of facial boundaries.

## Permutations and the component calculation

Write `c(p)` for the number of cycles of a permutation on a support of size `n`. Products act on the rightmost argument first.

1. [DartCycles](DartCycles.lean) constructs disjoint cycle decompositions and proves uniqueness of the cycle count. [DartSwap](DartSwap.lean) proves cut and join formulas for composing with a transposition on either side.
2. [DartEuler](DartEuler.lean) proves that the loss
   `n + c(p) − c(q) − c(pq)` is nonnegative and even. Transferring a transposition between two permutations also proves `c(p) + c(q) + c(pq) ≤ n + 2` when the pair is connected. Hence positive Euler characteristic of a connected pair forces equality.
3. [DartCrossing](DartCrossing.lean) charges one defect to each cycle of `p` that is noninvariant under `q` or contains interlacing orbits of `q`. It proves that the loss bounds the number of defects. If a dart leaves its cycle under `q`, transferring a transposition joins two cycles of `p`, splits one orbit of `q`, and lowers the loss by two. Other cycles keep any existing defects. Inside an invariant cycle with alternating orbits, first cut at the two occurrences of one orbit. The other orbit now meets both pieces. The loss stays fixed and at least one piece remains defective. Both operations strictly increase `c(q)`.
4. [DartReturn](DartReturn.lean) proves that retaining selected darts and taking first returns filters each old cycle in order, provided it hits a retained dart. [KMapDelete](KMapDelete.lean) and [KMapLayout](KMapLayout.lean) retain the darts of peripheral edges and mark the position preceding each deleted spoke. Write `ρ` for the new rotation, `τ` for edge reversal, and `β` for the apex rotation transported to the marks, extended by the identity elsewhere. The peripheral face successor is `φ = τρ`. The original face successor has first return `φβ` after either one or three steps. The full Euler characteristic becomes
   `c(τ) + c(ρ) + c(β) + c(φβ) − 2n`.
5. [DartComponent](DartComponent.lean) applies the loss bound with `p = φ` and `q = β`. The peripheral Euler characteristic minus the number of defective faces is at least the full Euler characteristic. This difference is additive over peripheral components. A component with positive remainder therefore has Euler characteristic two and at most one defective face. This proves the needed component conclusion by counting, without a nesting or separation hypothesis.

## Changing a matching

[Octahedral](Octahedral.lean) proves local rotation facts and chooses a matching maximizing the number of unmarked facial triangles among drawings with positive total Euler characteristic on the same finite support. [DartRing](DartRing.lean) shows that failure of the four-label window forces a repeated projected triangle. Its selected edge ends and their mates lie on opposite sides of the circuit.

[DartSwitch](DartSwitch.lean) rewires one phase of that circuit by the three-step face successor. [DartProfit](DartProfit.lean) keeps every unaffected face. With `m` cuts the surgery creates `m` unmarked triangles and at least one reverse circuit, while destroying the repeated face and at most `m` other faces. This preserves positive total Euler characteristic, even if reverse faces coincide or the drawing becomes disconnected. Maximality forces all reverse faces at the cuts to be unmarked triangles and the changed matching to attain the same maximum.

[DartReverse](DartReverse.lean) and [DartWindow](DartWindow.lean) trace the resulting central circuit. Its third label is forced by local injectivity. The circuit again repeats a triangle. Three of the four sectors at a selected vertex are already unmarked, so a spoke occupies the remaining sector. This precludes the unmarked reverse triangle forced by the same extremal argument.

## The exterior and the bounded faces

[DartStars](DartStars.lean) assigns a natural number to each apex orbit and transports both the six-label condition and noncrossing to the ordered marks. [DartBalance](DartBalance.lean) counts the darts of each oriented edge type and reverses their direction. Thus every peripheral component has equal total numbers of marks of all six labels. After the contributions of its tame bounded faces are subtracted, the exterior still has equal counts.

[DartIsland](DartIsland.lean) takes the exceptional face as exterior if one exists. An unmarked face is always tame, so this exterior is marked. When all faces are tame, any marked face works. Equal nonzero counts give all six labels. [DartIncidence](DartIncidence.lean) restricts to the actual dart subtype of the chosen component, with ordered cycles and edge pairs. [KMapPeripheral](KMapPeripheral.lean) assembles the result for the contraction proof.
