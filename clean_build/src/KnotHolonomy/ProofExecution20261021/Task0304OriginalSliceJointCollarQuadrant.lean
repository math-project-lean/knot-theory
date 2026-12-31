import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceSmoothSeamFrame
import KnotHolonomy.ProofExecution20261021.Task0304OriginalBoundaryClockDiffeomorphism
import KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarEndpointVelocity
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertCollarEndpointVelocity
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart
import KnotHolonomy.Geometry.SurfaceOuterCollar
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarQuadrant

open Set Manifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSliceSmoothSeamFrame
open Task0304OriginalBoundaryClockDiffeomorphism
open Task0304OriginalCollarEndpointVelocity
open Task0304PhysicalSeifertCollarEndpointVelocity
open Task0304PhysicalSeifertBoundaryChart

private theorem canonical_circle_collar_contMDiff
    (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  letI := nativeBoundaryChartedSpace (S := S.core.carrier)
  letI : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  ContMDiff ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ∞
    (fun x : Circle × ↥(Icc (0 : ℝ) eps) =>
      curve f bc (boundaryClockDiffeomorph S x.1, x.2.val)) := by
  intro f bc eps
  let _ := nativeBoundaryChartedSpace (S := S.core.carrier)
  let _ : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  have hbound : eps ≤ 2 * uniformTime f bc := by
    have hpos := (collarWidth_spec f bc).1
    have hlt := (collarWidth_spec f bc).2.1
    linarith
  have hpair : ContMDiff ((𝓡 1).prod (𝓡∂ 1))
      ((𝓘(ℝ)).prod (𝓡∂ 1)) ∞
      (fun x : Circle × ↥(Icc (0 : ℝ) eps) =>
        (boundaryClockDiffeomorph S x.1, x.2)) :=
    ((boundaryClockDiffeomorph S).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hinterval : ContMDiff ((𝓘(ℝ)).prod (𝓡∂ 1)) boundaryModel ∞
      (fun y : Boundary (S := S.core.carrier) × ↥(Icc (0 : ℝ) eps) =>
        curve f bc (y.1, y.2.val)) :=
    curve_interval_contMDiff (S := S.core.carrier) (T := eps)
      f bc (collarWidth_spec f bc).1 hbound
  exact ContMDiff.comp (𝕜 := ℝ) (n := ∞)
    (M := Circle × ↥(Icc (0 : ℝ) eps))
    (M' := Boundary (S := S.core.carrier) × ↥(Icc (0 : ℝ) eps))
    (M'' := S.core.carrier)
    (I := (𝓡 1).prod (𝓡∂ 1))
    (I' := (𝓘(ℝ)).prod (𝓡∂ 1)) (I'' := boundaryModel)
    (f := fun x : Circle × ↥(Icc (0 : ℝ) eps) =>
      (boundaryClockDiffeomorph S x.1, x.2))
    (g := fun y : Boundary (S := S.core.carrier) × ↥(Icc (0 : ℝ) eps) =>
      curve f bc (y.1, y.2.val)) hinterval hpair

private theorem physical_boundary_ambientMap_eq
    (m : ℕ) (hm : 0 < m) (z : Circle) :
  ((physicalPositiveSeifertSurface m hm).embedding
    ((physicalPositiveSurface m hm).boundary.map z) : E4) =
      OrientedSphereChart.ambientMap (finalBoundary m hm z) := by
  have hmap :
      (fun p : PositiveCarrier m hm =>
        ((physicalPositiveSeifertSurface m hm).embedding p : E4)) =
      (fun p : PositiveCarrier m hm => OrientedSphereChart.ambientMap p.val) :=
    physical_seifert_ambient_map m hm
  change ((physicalPositiveSeifertSurface m hm).embedding
    (positiveBoundaryCircle m hm z) : E4) =
      OrientedSphereChart.ambientMap (finalBoundary m hm z)
  simpa only [positiveBoundaryCircle] using
    congrFun hmap (positiveBoundaryCircle m hm z)

theorem original_slice_joint_collar_quadrant
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcS := core_boundary_conditions w.surface.core
  ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
    (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
      (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)) ∧
    ∃ B : Circle → Module.Basis (Fin 4) ℝ E4,
      (∀ z : Circle,
        let pF := SF.boundary.map z
        let pS := w.surface.boundary.map (e z)
        let WF := normalizedInwardField fF bcF pF
        let WS := normalizedInwardField fS bcS pS
        let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
          (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
        let T := deriv (fun r : ℝ =>
          OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
        let AF := mvfderiv boundaryModel
          (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
        let AS := mvfderiv boundaryModel
          (fun p : w.surface.core.carrier => v.embedding p) pS WS
        (B z : Fin 4 → E4) = ![N, T, AF, AS]) ∧
      (∀ i : Fin 4,
        ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z i)) ∧
      let epsF := collarWidth fF bcF
      let epsS := collarWidth fS bcS
      letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
      letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
      let IF := ↥(Set.Icc (0 : ℝ) epsF)
      let IS := ↥(Set.Icc (0 : ℝ) epsS)
      let zeroF : IF := ⟨0, le_rfl, (collarWidth_spec fF bcF).1.le⟩
      let zeroS : IS := ⟨0, le_rfl, (collarWidth_spec fS bcS).1.le⟩
      let qF : Circle → ↥(boundaryModel.boundary SF.core.carrier) := fun z =>
        ⟨SF.boundary.map z, by
          rw [← SF.boundary.wholeBoundary]
          exact ⟨z, rfl⟩⟩
      let qS : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
        ⟨w.surface.boundary.map (e z), by
          rw [← w.surface.boundary.wholeBoundary]
          exact ⟨e z, rfl⟩⟩
      let CF : Circle → ℝ → E4 := fun z t =>
        (FF.embedding (curve fF bcF (qF z, t)) : E4)
      let CS : Circle → ℝ → E4 := fun z t =>
        v.embedding (curve fS bcS (qS z, t))
      let q : Circle → E4 := fun z =>
        OrientedSphereChart.ambientMap (finalBoundary m hm z)
      let N : Circle → E4 := fun z =>
        fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
          (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
      let AF : Circle → E4 := fun z =>
        let pF := SF.boundary.map z
        mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : E4))
          pF (normalizedInwardField fF bcF pF)
      let AS : Circle → E4 := fun z =>
        let pS := w.surface.boundary.map (e z)
        mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
          pS (normalizedInwardField fS bcS pS)
      let J : Circle × (ℝ × (IF × IS)) → E4 := fun a =>
        CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
      ContMDiff ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
        𝓘(ℝ, E4) ∞ J ∧
      (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
      (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
      (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
      ∀ z : Circle,
        HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
        HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0 := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, hboundary, B, hcols, hB⟩ :=
    original_slice_smooth_seam_frame m hm h2 w
  refine ⟨Kprime, v, e, hboundary, B, hcols, hB, ?_⟩
  intro epsF epsS IF IS zeroF zeroS qF qS CF CS q N AF AS J
  let _ : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
  let _ : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
  let _ := nativeBoundaryChartedSpace (S := SF.core.carrier)
  let _ := nativeBoundaryChartedSpace (S := w.surface.core.carrier)
  let D := Circle × (ℝ × (IF × IS))
  let ID := (𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1)))
  let _ : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hIncl : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞
      (fun p : Metric.sphere (0 : E4) 1 => (p : E4)) :=
    contMDiff_coe_sphere
  have hFF : ContMDiff boundaryModel 𝓘(ℝ, E4) ∞
      (fun p : SF.core.carrier => (FF.embedding p : E4)) :=
    hIncl.comp FF.embedding.contMDiff
  have hcurveF : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ∞
      (fun x : Circle × IF =>
        curve fF bcF (boundaryClockDiffeomorph SF x.1, x.2.val)) :=
    canonical_circle_collar_contMDiff SF
  have hclockF (z : Circle) : boundaryClockDiffeomorph SF z = qF z := by
    apply Subtype.ext
    exact boundaryClockDiffeomorph_val SF z
  have hCFclock : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞
      (fun x : Circle × IF =>
        (FF.embedding (curve fF bcF
          (boundaryClockDiffeomorph SF x.1, x.2.val)) : E4)) :=
    hFF.comp hcurveF
  have heqF :
      (fun x : Circle × IF =>
        (FF.embedding (curve fF bcF
          (boundaryClockDiffeomorph SF x.1, x.2.val)) : E4)) =
      (fun x : Circle × IF => CF x.1 x.2.val) := by
    funext x
    exact congrArg
      (fun b : Boundary (S := SF.core.carrier) =>
        (FF.embedding (curve fF bcF (b, x.2.val)) : E4)) (hclockF x.1)
  rw [heqF] at hCFclock
  have hcurveS : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ∞
      (fun x : Circle × IS =>
        curve fS bcS (boundaryClockDiffeomorph w.surface x.1, x.2.val)) :=
    canonical_circle_collar_contMDiff w.surface
  have heTime : ContMDiff ((𝓡 1).prod (𝓡∂ 1))
      ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun x : Circle × IS => (e x.1, x.2)) :=
    (e.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hcurveSe : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) boundaryModel ∞
      (fun x : Circle × IS =>
        curve fS bcS (boundaryClockDiffeomorph w.surface (e x.1), x.2.val)) :=
    ContMDiff.comp (𝕜 := ℝ) (n := ∞)
      (M := Circle × IS) (M' := Circle × IS)
      (M'' := w.surface.core.carrier)
      (I := (𝓡 1).prod (𝓡∂ 1))
      (I' := (𝓡 1).prod (𝓡∂ 1)) (I'' := boundaryModel)
      (f := fun x : Circle × IS => (e x.1, x.2))
      (g := fun y : Circle × IS =>
        curve fS bcS (boundaryClockDiffeomorph w.surface y.1, y.2.val))
      hcurveS heTime
  have hclockS (z : Circle) :
      boundaryClockDiffeomorph w.surface (e z) = qS z := by
    apply Subtype.ext
    exact boundaryClockDiffeomorph_val w.surface (e z)
  have hCSclock : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞
      (fun x : Circle × IS =>
        v.embedding (curve fS bcS
          (boundaryClockDiffeomorph w.surface (e x.1), x.2.val))) :=
    v.embedding.contMDiff.comp hcurveSe
  have heqS :
      (fun x : Circle × IS =>
        v.embedding (curve fS bcS
          (boundaryClockDiffeomorph w.surface (e x.1), x.2.val))) =
      (fun x : Circle × IS => CS x.1 x.2.val) := by
    funext x
    exact congrArg
      (fun b : Boundary (S := w.surface.core.carrier) =>
        v.embedding (curve fS bcS (b, x.2.val))) (hclockS x.1)
  rw [heqS] at hCSclock
  have hqfun :
      (fun z : Circle => v.embedding (w.surface.boundary.map (e z))) = q := by
    funext z
    exact hboundary z
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ q := by
    have h : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞
        (fun z : Circle => v.embedding (w.surface.boundary.map (e z))) :=
      v.embedding.contMDiff.comp (w.surface.boundary.map.contMDiff.comp e.contMDiff)
    rw [hqfun] at h
    exact h
  have hNfun : (fun z : Circle => B z (0 : Fin 4)) = N := by
    funext z
    simpa only [Matrix.cons_val_zero] using congrFun (hcols z) (0 : Fin 4)
  have hN : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ N := by
    have h := hB (0 : Fin 4)
    rw [hNfun] at h
    exact h
  have hz : ContMDiff ID (𝓡 1) ∞ (fun a : D => a.1) := contMDiff_fst
  have htail : ContMDiff ID
      ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))) ∞
      (fun a : D => a.2) := contMDiff_snd
  have hu : ContMDiff ID 𝓘(ℝ) ∞ (fun a : D => a.2.1) := htail.fst
  have htimes : ContMDiff ID ((𝓡∂ 1).prod (𝓡∂ 1)) ∞
      (fun a : D => a.2.2) := htail.snd
  have htF : ContMDiff ID (𝓡∂ 1) ∞
      (fun a : D => a.2.2.1) := htimes.fst
  have htS : ContMDiff ID (𝓡∂ 1) ∞
      (fun a : D => a.2.2.2) := htimes.snd
  have hpairF : ContMDiff ID ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun a : D => (a.1, a.2.2.1)) := hz.prodMk htF
  have hpairS : ContMDiff ID ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun a : D => (a.1, a.2.2.2)) := hz.prodMk htS
  have hCFall : ContMDiff ID 𝓘(ℝ, E4) ∞
      (fun a : D => CF a.1 a.2.2.1.val) :=
    ContMDiff.comp (𝕜 := ℝ) (n := ∞)
      (M := D) (M' := Circle × IF) (M'' := E4)
      (I := ID) (I' := (𝓡 1).prod (𝓡∂ 1)) (I'' := 𝓘(ℝ, E4))
      (f := fun a : D => (a.1, a.2.2.1))
      (g := fun x : Circle × IF => CF x.1 x.2.val)
      hCFclock hpairF
  have hCSall : ContMDiff ID 𝓘(ℝ, E4) ∞
      (fun a : D => CS a.1 a.2.2.2.val) :=
    ContMDiff.comp (𝕜 := ℝ) (n := ∞)
      (M := D) (M' := Circle × IS) (M'' := E4)
      (I := ID) (I' := (𝓡 1).prod (𝓡∂ 1)) (I'' := 𝓘(ℝ, E4))
      (f := fun a : D => (a.1, a.2.2.2))
      (g := fun x : Circle × IS => CS x.1 x.2.val)
      hCSclock hpairS
  have hqall : ContMDiff ID 𝓘(ℝ, E4) ∞
      (fun a : D => q a.1) :=
    ContMDiff.comp (𝕜 := ℝ) (n := ∞)
      (M := D) (M' := Circle) (M'' := E4)
      (I := ID) (I' := 𝓡 1) (I'' := 𝓘(ℝ, E4))
      (f := fun a : D => a.1) (g := q) hq hz
  have hNall : ContMDiff ID 𝓘(ℝ, E4) ∞
      (fun a : D => N a.1) :=
    ContMDiff.comp (𝕜 := ℝ) (n := ∞)
      (M := D) (M' := Circle) (M'' := E4)
      (I := ID) (I' := 𝓡 1) (I'' := 𝓘(ℝ, E4))
      (f := fun a : D => a.1) (g := N) hN hz
  have hJ : ContMDiff ID 𝓘(ℝ, E4) ∞ J :=
    ((hCFall.add hCSall).sub hqall).add (hu.smul hNall)
  have hCFzero (z : Circle) : CF z 0 = q z := by
    change (FF.embedding (curve fF bcF (qF z, 0)) : E4) = q z
    rw [curve_zero fF bcF (qF z)]
    exact physical_boundary_ambientMap_eq m hm z
  have hCSzero (z : Circle) : CS z 0 = q z := by
    change v.embedding (curve fS bcS (qS z, 0)) = q z
    rw [curve_zero fS bcS (qS z)]
    exact hboundary z
  refine ⟨hJ, ?_, ?_, ?_, ?_⟩
  · intro z tF
    change CF z tF.val + CS z 0 - q z + (0 : ℝ) • N z = CF z tF.val
    rw [hCSzero z]
    simp only [zero_smul, add_zero, add_sub_cancel_right]
  · intro z tS
    change CF z 0 + CS z tS.val - q z + (0 : ℝ) • N z = CS z tS.val
    rw [hCFzero z]
    simp only [zero_smul, add_zero]
    rw [add_comm (q z) (CS z tS.val), add_sub_cancel_right]
  · intro z
    change CF z 0 + CS z 0 - q z + (0 : ℝ) • N z = q z
    rw [hCFzero z, hCSzero z]
    simp only [zero_smul, add_zero, add_sub_cancel_right]
  · intro z
    constructor
    · exact physical_seifert_original_collar_endpoint_velocity m hm z
    · exact proper_slice_original_collar_endpoint_velocity w.surface Kprime v (e z)

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarQuadrant
