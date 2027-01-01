import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Sets.Opens

noncomputable section
set_option autoImplicit false

open Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

/-- Storage for an open-subspace homotopy, later specialized literally to
SC01's original filled carrier, its original boundary and its smooth atlas. -/
structure LocalOpenFaceContraction {M : Type*} [TopologicalSpace M]
    (V : TopologicalSpace.Opens M) (face : Set M)
    (smooth : (ℝ × V → M) → Prop) where
  point : V
  point_boundary : point.val ∈ face
  homotopy : (ContinuousMap.id V).Homotopy (ContinuousMap.const V point)
  preserves_boundary : ∀ q : unitInterval × V,
    q.2.val ∈ face → (homotopy q).val ∈ face
  fixes_point : ∀ t : unitInterval, homotopy (t, point) = point
  ambient : ℝ × V → M
  ambient_agrees : ∀ q : unitInterval × V,
    ambient (q.1.val, q.2) = (homotopy q).val
  ambient_smooth : smooth ambient

#check LocalOpenFaceContraction

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
