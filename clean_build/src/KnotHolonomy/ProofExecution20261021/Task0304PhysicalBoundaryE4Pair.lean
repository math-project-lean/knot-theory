import KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryNativePair
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertDerivativeInjective
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryE4Pair

open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceNativeDiskRecognition SurfaceOuterCollarField
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Task0304PhysicalCompactSeifertBundle Task0304PhysicalSeifertBoundaryChart
open Task0304PhysicalBoundaryNativePair Task0304PhysicalSeifertDerivativeInjective
open Manifold
open scoped Manifold ContDiff

private theorem finalBoundary_mul_circleExp_hasDerivAt
    (m : ℕ) (hm : 0 < m) (z : Circle) :
    HasDerivAt (fun r : ℝ => finalBoundary m hm (z * Circle.exp r))
      (boundaryAngularTangent m hm z) 0 := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  have hshift : HasDerivAt (fun r : ℝ => a + r) (1 : ℝ) 0 :=
    (hasDerivAt_const_add_iff
      (f := fun r : ℝ => r) (f' := (1 : ℝ)) (x := (0 : ℝ)) a).2
      (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ))
  have hu : HasDerivAt
      (fun u : ℝ => finalBoundary m hm (Circle.exp u))
      (boundaryAngularTangent m hm z) (a + 0) := by
    simpa only [add_zero, ha] using
      (finalBoundary_circleExp_hasDerivAt m hm a)
  have hh := hu.scomp (0 : ℝ) hshift
  simpa only [Function.comp_def, Circle.exp_add, ha, one_smul] using hh

private theorem ambient_inclusion_derivative_apply (m : ℕ) (hm : 0 < m) :
    letI := positiveChartedSpace m hm
    letI := positive_isManifold m hm
    ∀ (p : PositiveCarrier m hm) (theta : TangentSpace boundaryModel p),
      mvfderiv boundaryModel
        (fun y : PositiveCarrier m hm => OrientedSphereChart.ambientMap y.val) p theta =
      (fderiv ℝ OrientedSphereChart.ambientMap p.val)
        (mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space) p theta) := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  intro p theta
  have hJ : MDifferentiableAt boundaryModel 𝓘(ℝ, Space)
      (Subtype.val : PositiveCarrier m hm → Space) p :=
    (positiveInclusion_contMDiff m hm).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, Space)
      𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4)
      OrientedSphereChart.ambientMap p.val :=
    (OrientedSphereChart.hasFDerivAt_ambientMap p.val).differentiableAt.mdifferentiableAt
  change (mvfderiv boundaryModel
    (OrientedSphereChart.ambientMap ∘ (Subtype.val : PositiveCarrier m hm → Space)) p) theta =
    (fderiv ℝ OrientedSphereChart.ambientMap p.val)
      (mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space) p theta)
  calc
    _ = ((mvfderiv 𝓘(ℝ, Space) OrientedSphereChart.ambientMap p.val).comp
        (mfderiv boundaryModel 𝓘(ℝ, Space)
          (Subtype.val : PositiveCarrier m hm → Space) p)) theta := by
      rw [mvfderiv_comp p hG hJ]
    _ = (fderiv ℝ OrientedSphereChart.ambientMap p.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.val)
          (mfderiv boundaryModel 𝓘(ℝ, Space)
            (Subtype.val : PositiveCarrier m hm → Space) p theta)) := by
      rw [mvfderiv_eq_fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      rfl
    _ = _ := rfl

theorem physical_boundary_e4_tangent_data (m : ℕ) (hm : 0 < m) (z : Circle) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let pF := positiveBoundaryCircle m hm z
  let WF := normalizedInwardField fF bcF pF
  let T : KnotHolonomy.Dots.SharedGeometry.E4 :=
    deriv (fun r : ℝ => OrientedSphereChart.ambientMap
      (finalBoundary m hm (z * Circle.exp r))) 0
  ∃ theta : TangentSpace boundaryModel pF,
    mvfderiv boundaryModel
      (fun y : SF.core.carrier => (FF.embedding y : KnotHolonomy.Dots.SharedGeometry.E4)) pF theta = T ∧
      LinearIndependent ℝ ![theta, WF] := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  let _ : CompactSpace (PositiveCarrier m hm) := positiveCarrier_compactSpace m hm
  change
    let fF := initialRelativeFunction (S := PositiveCarrier m hm)
    let bcF := core_boundary_conditions (physicalPositiveSurface m hm).core
    let pF := positiveBoundaryCircle m hm z
    let WF := normalizedInwardField fF bcF pF
    let T : KnotHolonomy.Dots.SharedGeometry.E4 :=
      deriv (fun r : ℝ => OrientedSphereChart.ambientMap
        (finalBoundary m hm (z * Circle.exp r))) 0
    ∃ theta : TangentSpace boundaryModel pF,
      mvfderiv boundaryModel
        (fun y : PositiveCarrier m hm =>
          ((physicalPositiveSeifertSurface m hm).embedding y :
            KnotHolonomy.Dots.SharedGeometry.E4)) pF theta = T ∧
        LinearIndependent ℝ ![theta, WF]
  have hmap :
      (fun y : PositiveCarrier m hm =>
        ((physicalPositiveSeifertSurface m hm).embedding y :
          KnotHolonomy.Dots.SharedGeometry.E4)) =
      (fun y : PositiveCarrier m hm => OrientedSphereChart.ambientMap y.val) :=
    physical_seifert_ambient_map m hm
  rw [hmap]
  let SF := physicalPositiveSurface m hm
  let fF := initialRelativeFunction (S := PositiveCarrier m hm)
  let bcF := core_boundary_conditions SF.core
  let pF : PositiveCarrier m hm := positiveBoundaryCircle m hm z
  let WF : TangentSpace boundaryModel pF := normalizedInwardField fF bcF pF
  let T : KnotHolonomy.Dots.SharedGeometry.E4 :=
    deriv (fun r : ℝ => OrientedSphereChart.ambientMap
      (finalBoundary m hm (z * Circle.exp r))) 0
  change ∃ theta : TangentSpace boundaryModel pF,
    mvfderiv boundaryModel
      (fun y : PositiveCarrier m hm => OrientedSphereChart.ambientMap y.val) pF theta = T ∧
      LinearIndependent ℝ ![theta, WF]
  have hpair : ∃ theta : TangentSpace boundaryModel pF,
      mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space) pF theta =
        boundaryAngularTangent m hm z ∧
      LinearIndependent ℝ ![theta, WF] :=
    physical_boundary_native_pair m hm z
  obtain ⟨theta, hTheta, hLI⟩ := hpair
  have hc := finalBoundary_mul_circleExp_hasDerivAt m hm z
  have hOuter :=
    (OrientedSphereChart.hasFDerivAt_ambientMap
      (finalBoundary m hm (z * Circle.exp (0 : ℝ)))).differentiableAt.hasFDerivAt
  have hComp := hOuter.comp_hasDerivAt (0 : ℝ) hc
  have hT : T =
      (fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z))
        (boundaryAngularTangent m hm z) := by
    simpa only [T, Function.comp_def, Circle.exp_zero, mul_one] using hComp.deriv
  refine ⟨theta, ?_, hLI⟩
  calc
    _ = (fderiv ℝ OrientedSphereChart.ambientMap pF.val)
        (mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space) pF theta) :=
      ambient_inclusion_derivative_apply m hm pF theta
    _ = (fderiv ℝ OrientedSphereChart.ambientMap pF.val)
        (boundaryAngularTangent m hm z) :=
      congrArg (fderiv ℝ OrientedSphereChart.ambientMap pF.val) hTheta
    _ = T := hT.symm

theorem physical_boundary_e4_pair (m : ℕ) (hm : 0 < m) (z : Circle) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let pF := positiveBoundaryCircle m hm z
  let WF := normalizedInwardField fF bcF pF
  let T : KnotHolonomy.Dots.SharedGeometry.E4 :=
    deriv (fun r : ℝ => OrientedSphereChart.ambientMap
      (finalBoundary m hm (z * Circle.exp r))) 0
  let AF : KnotHolonomy.Dots.SharedGeometry.E4 :=
    mvfderiv boundaryModel
      (fun y : SF.core.carrier => (FF.embedding y : KnotHolonomy.Dots.SharedGeometry.E4)) pF WF
  LinearIndependent ℝ ![T, AF] := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  let _ : CompactSpace (PositiveCarrier m hm) := positiveCarrier_compactSpace m hm
  change
    let fF := initialRelativeFunction (S := PositiveCarrier m hm)
    let bcF := core_boundary_conditions (physicalPositiveSurface m hm).core
    let pF := positiveBoundaryCircle m hm z
    let WF := normalizedInwardField fF bcF pF
    let T : KnotHolonomy.Dots.SharedGeometry.E4 :=
      deriv (fun r : ℝ => OrientedSphereChart.ambientMap
        (finalBoundary m hm (z * Circle.exp r))) 0
    let AF : KnotHolonomy.Dots.SharedGeometry.E4 :=
      mvfderiv boundaryModel
        (fun y : PositiveCarrier m hm =>
          ((physicalPositiveSeifertSurface m hm).embedding y :
            KnotHolonomy.Dots.SharedGeometry.E4)) pF WF
    LinearIndependent ℝ ![T, AF]
  have hDall : ∀ p : PositiveCarrier m hm,
      Function.Injective (mvfderiv boundaryModel
        (fun y : PositiveCarrier m hm =>
          ((physicalPositiveSeifertSurface m hm).embedding y :
            KnotHolonomy.Dots.SharedGeometry.E4)) p) :=
    physical_seifert_derivative_injective m hm
  let SF := physicalPositiveSurface m hm
  let fF := initialRelativeFunction (S := PositiveCarrier m hm)
  let bcF := core_boundary_conditions SF.core
  let pF : PositiveCarrier m hm := positiveBoundaryCircle m hm z
  let WF : TangentSpace boundaryModel pF := normalizedInwardField fF bcF pF
  let T : KnotHolonomy.Dots.SharedGeometry.E4 :=
    deriv (fun r : ℝ => OrientedSphereChart.ambientMap
      (finalBoundary m hm (z * Circle.exp r))) 0
  let D : TangentSpace boundaryModel pF →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 :=
    mvfderiv boundaryModel
      (fun y : PositiveCarrier m hm =>
        ((physicalPositiveSeifertSurface m hm).embedding y :
          KnotHolonomy.Dots.SharedGeometry.E4)) pF
  change LinearIndependent ℝ ![T, D WF]
  have hdata : ∃ theta : TangentSpace boundaryModel pF,
      D theta = T ∧ LinearIndependent ℝ ![theta, WF] :=
    physical_boundary_e4_tangent_data m hm z
  obtain ⟨theta, hDtheta, hLI⟩ := hdata
  have hD : Function.Injective D := hDall pF
  have hDspan : Set.InjOn D.toLinearMap
      (Submodule.span ℝ (Set.range
        (![theta, WF] : Fin 2 → TangentSpace boundaryModel pF))) := by
    intro u _ v _ huv
    exact hD huv
  have htransport : LinearIndependent ℝ
      (D.toLinearMap ∘ (![theta, WF] : Fin 2 → TangentSpace boundaryModel pF)) :=
    hLI.map_injOn D.toLinearMap hDspan
  have htuple :
      (D.toLinearMap ∘ (![theta, WF] : Fin 2 → TangentSpace boundaryModel pF)) =
      (![D theta, D WF] : Fin 2 → KnotHolonomy.Dots.SharedGeometry.E4) := by
    funext i
    fin_cases i <;> rfl
  have hpair : LinearIndependent ℝ
      (![D theta, D WF] : Fin 2 → KnotHolonomy.Dots.SharedGeometry.E4) := by
    rw [← htuple]
    exact htransport
  simpa only [hDtheta] using hpair

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryE4Pair
