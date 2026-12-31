import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Pro002Resume.OriginalEndSmoothMap

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open Pro002Resume.OriginalEndSmoothMap
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private spatialChart published_end_chart_in_the_same_named_coordinates
  smooth_constant_coordinate_section from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002Resume.OriginalEndSmoothChartFields
universe u
abbrev EC := SphereIntegration.R3 × ℝ

/-- The actual derivative of the specified chart inverse; no choice of a
metric normal or preferred frame enters this definition. -/
def chartNativeField {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (A : OpenPartialHomeomorph P EC) (v : EC) :
    CovariantSobolev.VectorField (n := 4) (M := P) :=
  fun q => mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm (A q) v

theorem chartNativeField_smooth
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P]
    (A : OpenPartialHomeomorph P EC)
    (hA : ContMDiffOn (𝓡 4) 𝓘(ℝ,EC) ∞ A A.source)
    (hInv : ContMDiffOn 𝓘(ℝ,EC) (𝓡 4) ∞ A.symm A.target)
    (v : EC) :
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,chartNativeField A v q⟩ : TangentBundle (𝓡 4) P)) A.source := by
  have hBase : ContMDiffOn (𝓡 4) 𝓘(ℝ,EC).tangent ∞
      (fun q => (⟨A q,v⟩ : TangentBundle 𝓘(ℝ,EC) EC)) A.source :=
    (smooth_constant_coordinate_section v).comp_contMDiffOn hA
  have hTm := hInv.contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) A.open_target.uniqueMDiffOn
  have hComp := hTm.comp hBase (fun q hq => A.map_source hq)
  apply hComp.congr
  intro q hq
  dsimp only [Function.comp_def,tangentMapWithin]
  rw [mfderivWithin_of_mem_nhds (A.open_target.mem_nhds (A.map_source hq))]
  apply Bundle.TotalSpace.ext (A.left_inv hq).symm
  rfl

end Pro002Resume.OriginalEndSmoothChartFields
