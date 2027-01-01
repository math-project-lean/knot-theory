import P044GlobalColourSurface
import P044SurfaceRootCharacter

/-! Exact same-theta full matrix and same-point readback for the compact
surface. Every retained selected axis point is realized by an actual
original surface point; both true tangent slots are then transported. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SelectedSurface
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature NativeAxisCurvatureUniqueness
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry996
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection P030Original
open P026Curvature P026AxisCurvature P044NativeSurface P044SurfaceExtension P044Recovery
open GP031047 GP031050
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "V2" => EuclideanSpace ℝ (Fin 2)

def selectedSurfaceCoefficient (i : Q.D7.native.Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (p : Completion.Surface d.disk) (v : Fin 2 → V2) : AdjointModel :=
  E i ((P).D32.curvature i
    (retained950NativeGauge (retained984Weight x d n S s a.val)
      (surfaceCoordinate x d n S s p))
    (fun j => retained950NativeGauge (retained984Weight x d n S s a.val)
      (surfaceCoordinateDerivative x d n S s p (v j))))

/-- Full matrix readback of the actual selected theta curvature. -/
theorem selectedSurfaceCoefficient_eq (i : Q.D7.native.Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)))
    (p : Completion.Surface d.disk) (v : Fin 2 → V2)
    (hz : retained950NativeGauge (retained984Weight x d n S s a.val)
      (surfaceCoordinate x d n S s p) ∈ Q.D7.native.domain i) :
    selectedSurfaceCoefficient x d n S hS hAb pos anchor hn Q hReduction i s a p v =
      surfaceCoefficient x d n S hS s p v := by
  let L := retained950NativeGauge (retained984Weight x d n S s a.val)
  let z := surfaceCoordinate x d n S s p
  let u := fun j => surfaceCoordinateDerivative x d n S s p (v j)
  have h := (P).D32.retained_true_slots i s a hi (L z) hz (L (u 0)) (L (u 1))
  have hv : (fun j : Fin 2 => L (u j)) = ![L (u 0), L (u 1)] := by
    ext j; fin_cases j <;> rfl
  have hcurv : retainedCurvature x d S hS s (L.symm (L z))
      ![L.symm (L (u 0)), L.symm (L (u 1))] =
        surfaceCoefficient x d n S hS s p v := by
    rw [L.symm_apply_apply, L.symm_apply_apply, L.symm_apply_apply]
    rfl
  change E i ((P).D32.curvature i (L z) (fun j => L (u j))) = _
  rw [hv]
  exact h.trans hcurv

/-- Every selected retained axis point is on the literal original surface
and has the actual same compact projection. -/
theorem every_retained_axis_point (i : Q.D7.native.Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)))
    (z : Model 4) (hz : z ∈ Q.D7.native.domain i)
    (haxis : normalProjection
      ((retained950NativeGauge (retained984Weight x d n S s a.val)).symm z) = 0) :
    ∃ r : Retained x d n S,
      Completion.surfaceMap d.disk r.val ∈ (S.atlas.charts s).chart.chart.target ∧
      z = retained950NativeGauge (retained984Weight x d n S s a.val)
        (surfaceCoordinate x d n S s r.val) ∧
      (Q.D7.charts.chart i).projection z = (retainedInDivisor x d S.completion r).val := by
  let L := retained950NativeGauge (retained984Weight x d n S s a.val)
  let t := L.symm z
  have hd := selectedRetained_domain x d S hn Q.D7 i s a hi z hz
  obtain ⟨ht,hprojection,_hmask,_hweight⟩ := retained996_readback x d n S hn Q.D7.charts.beta s a z hd
  have hs : uniformizingMap S.completion n (S.atlas.charts s).chart t ∈
      Set.range (Completion.surfaceMap d.disk) :=
    (actualUniformizingMap_surface_iff S.completion n (S.atlas.charts s).chart t ht.1).mpr haxis
  obtain ⟨p,hp⟩ := hs
  have hpiece : Completion.surfaceMap d.disk p ∈
      KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment.capAttachmentOriginalPiece x d S.completion := by
    rw [hp]
    exact ht.2
  let r : Retained x d n S := ⟨p,hpiece⟩
  have htarget : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target := by
    rw [hp]
    exact (S.atlas.charts s).chart.chart.map_source ht.1
  have hcoord : surfaceCoordinate x d n S s p = t := by
    unfold surfaceCoordinate
    rw [hp]
    change (S.atlas.charts s).chart.chart.symm
      ((S.atlas.charts s).chart.chart (normalUniformizingCoordinates n t)) = t
    rw [(S.atlas.charts s).chart.chart.left_inv ht.1,
      normalUniformizingCoordinates_eq_self_of_axis n t haxis]
  refine ⟨r, htarget, ?_, ?_⟩
  · change z = L (surfaceCoordinate x d n S s p)
    rw [hcoord]
    exact (L.apply_symm_apply z).symm
  · change (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).projection z = _
    simp only [hi, normalized809Family]
    rw [hprojection]
    change rightInclusion (actualTwoCapOverlap x d S.completion)
      ⟨uniformizingMap S.completion n (S.atlas.charts s).chart t,ht.2⟩ =
      rightInclusion (actualTwoCapOverlap x d S.completion) (originalSurfacePointInPiece x d S.completion r)
    apply congrArg _
    apply Subtype.ext
    exact hp.symm

#print axioms selectedSurfaceCoefficient_eq
#print axioms every_retained_axis_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SelectedSurface
