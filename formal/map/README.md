# From the peripheral component to the decorated map

`PeripheralModel.lean` proves `Negami.Peripheral.model`. Given a
`Peripheral D`, it constructs a finite incidence system and proves
`Physical.Model` for its decorated ports. The proof uses individual
dart occurrences throughout. A boundary may revisit a vertex.

## Reading the proof

1. `Peripheral.lean` specifies the input. `Rays` and `Shading` derive the
   local rotation equations and shade all triangles and those
   quadrangles with a triangle across each edge.
2. `Slots` and `Rotations` construct one rotation at every retained site
   and one along each exposed boundary. At a run of three shaded sectors
   the boundary records a marked occurrence with no port. `FirstReturn`
   suppresses these occurrences and keeps their ordered labels in the
   preceding port's gap.
3. `Segments` expands each corner back to a walk in the original face.
   `Accounting` proves the walks partition all unshaded sectors. It also
   assigns twelve units per original vertex, deducts twelve per shaded
   face, and transfers the remainder to the new rotations. The local
   sum for a rotation with k ports is 6(k − 2). This gives the Euler
   comparison in `PhysicalModel`.
4. `WhiteFaces.from_rows` (the theorem `Negami.Peripheral.from_rows`)
   reduces the construction to classifying a single rotation. The face
   walks already carry their marks, star partitions and label windows.
5. `Kept` handles retained sites. For every other rotation, `TipExists`
   finds a run of one shaded angle. Otherwise a marked face would use at
   most three labels although it must carry all six. `Leaves` and
   `StarsRows` classify isolated triangles and the two central polygons.
6. `StripFront` and `StripLabels` propagate an oriented triangle along a
   strip. `StripTraverse` records both banks at their actual endpoints.
   `StripFinite` proves termination by injectivity of the step on the
   finite set of oriented darts. No continuing step can return to the
   initial shoulder. `StripRows` and `StripRender` identify the resulting
   cyclic word with a permitted strip in its actual label frame.

The entry theorem uses only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.
