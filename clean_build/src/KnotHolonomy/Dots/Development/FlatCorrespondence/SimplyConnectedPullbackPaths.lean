import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalFrames

/-! Actual based paths induced from a genuinely simply connected source.
Only homotopy uniqueness is used; no continuity of selected reference paths
is asserted. The target basepoint is connected by an explicit actual whisker. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SimplyConnectedSpace Y] (f : C(Y, X)) {b : X} {a : Y}
  (η : Path.Homotopic.Quotient b (f a))
  (q : (y : Y) → Path.Homotopic.Quotient a y)

/-- The literal target path is the actual whisker followed by the mapped
source reference path. -/
def mappedReferencePath (y : Y) : Path.Homotopic.Quotient b (f y) :=
  η.trans ((q y).map f)

/-- At the source basepoint, simple connectivity removes its reference loop. -/
theorem mappedReferencePath_base : mappedReferencePath f η q a = η := by
  have hq : q a = Path.Homotopic.Quotient.refl a := Subsingleton.elim _ _
  have hr : (Path.Homotopic.Quotient.refl a).map f = Path.Homotopic.Quotient.refl (f a) :=
    (FundamentalGroupoid.map f).map_id _
  rw [mappedReferencePath, hq, hr, Path.Homotopic.Quotient.trans_refl]

/-- Every actual source path class gives the same append identity, by genuine
simple connectivity of the source. -/
theorem mappedReferencePath_append {y z : Y} (γ : Path.Homotopic.Quotient y z) :
    mappedReferencePath f η q z = (mappedReferencePath f η q y).trans (γ.map f) := by
  have hq : q z = (q y).trans γ := Subsingleton.elim _ _
  rw [mappedReferencePath, hq, pathClass_map_trans, mappedReferencePath,
    Path.Homotopic.Quotient.trans_assoc]

/-- The resulting actual path classes do not depend on the source reference
choice. This is a homotopy equality, not a smooth path-choice assertion. -/
theorem mappedReferencePath_choice_independent
    (q' : (y : Y) → Path.Homotopic.Quotient a y) (y : Y) :
    mappedReferencePath f η q y = mappedReferencePath f η q' y := by
  have hq : q y = q' y := Subsingleton.elim _ _
  rw [mappedReferencePath, mappedReferencePath, hq]

end KnotHolonomy.Dots.Development.FlatCorrespondence
