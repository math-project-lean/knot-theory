import KnotHolonomy.ContractRevision20261114.ActualCapProductGammaSmoothD075

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

The OLD012 explicit smooth criterion is an actual real Submodule of its
literal tangent-CAM Pi carrier. The ambient Pi expression below is exactly
the unfolded OLD CapProductRawForm, not a replacement bundle/form carrier.
Zero/add/constant-real-scalar smoothness are PRODUCED from actual all-slot
coordinate linearity and genuine ContDiffOn closure. No opaque certificate
or wanted closure property is a premise. The resulting submodule's subtype
has definitionally the OLD CapProductSmoothForm elements and predicate.

This is the additive/real-linear carrier stage, not yet a D-linear-map or
ChainComplex packaging claim. Existing productD square-zero and Gamma
smoothness do not identify it with a curved original native connection.
No fullAdjoint complex structure, character/projector/admissibility premise,
clock change, physical measure or FullContract completion is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapProductSmoothSubmodule075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The genuine old smooth forms form a real submodule of the literal
unfolded old raw Pi carrier. No new smoothness/SOURCE premise occurs. -/
def capProductSmoothSubmodule (k : ℕ) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    Submodule ℝ ((p : ActualCapInterior x d n hn) →
      TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] AdjointModel) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact
    { carrier := {A | CapProductFormSmooth x d n hn k A}
      zero_mem' := by
        intro p
        have he : capProductCoordinateForm x d n hn k (fun _ => 0) p =
            (fun _ : E4 => (0 : E4 [⋀^Fin k]→L[ℝ] AdjointModel)) := by
          funext z
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        change ContDiffOn ℝ ∞ (capProductCoordinateForm x d n hn k (fun _ => 0) p)
          (chartAt E4 p).target
        rw [he]
        exact contDiffOn_const
      add_mem' := by
        intro A B hA hB p
        have he : capProductCoordinateForm x d n hn k (fun y => A y + B y) p =
            (fun z => capProductCoordinateForm x d n hn k A p z +
              capProductCoordinateForm x d n hn k B p z) := by
          funext z
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        change ContDiffOn ℝ ∞ (capProductCoordinateForm x d n hn k (fun y => A y + B y) p)
          (chartAt E4 p).target
        rw [he]
        exact (hA p).add (hB p)
      smul_mem' := by
        intro r A hA p
        have he : capProductCoordinateForm x d n hn k (fun y => r • A y) p =
            (fun z => r • capProductCoordinateForm x d n hn k A p z) := by
          funext z
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        change ContDiffOn ℝ ∞ (capProductCoordinateForm x d n hn k (fun y => r • A y) p)
          (chartAt E4 p).target
        rw [he]
        exact (hA p).const_smul r
    }

/-- Exact old-predicate readback on the SAME raw carrier. In particular,
no weakening/strengthening of the old smooth test-form domain occurred. -/
theorem capProductSmoothSubmodule_mem (k : ℕ) (A : CapProductRawForm x d n hn k) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    A ∈ capProductSmoothSubmodule x d n hn k ↔ CapProductFormSmooth x d n hn k A := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  rfl

end KnotHolonomy.ContractRevision20261114.ActualCapProductSmoothSubmodule075
