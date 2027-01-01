import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryEndPrerequisitesBundle
import KnotHolonomy.ContractRevision20261027.NativeActualBoundaryLiftBundle
import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAmbientEndConnectionBundle
import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalEndReferenceBundle
import KnotHolonomy.ContractRevision20261027.NativeActualBoundaryAtlasModelBundle
import KnotHolonomy.ContractRevision20261027.NativeActualReferenceNativeConnectionsBundle
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePullback

/-! Exact-body qualification composition.
Only import headers and anonymous section boundaries are new.
Original comments retain their historical status; current verification
and adoption status is recorded separately in actual receipts. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverCoefficientsBundle -/
section

/-!
Exact actual cover coefficient suppliers, including original all-time interpolation.
The ten original bodies, signs, radius, orders and quantifiers are unchanged.
Anonymous sections preserve original file-local scope. This owner still requires
its first actual whole SOURCE and separate strict qualification. It does not by
itself establish global C comparison, the whole CoverConnection condition, the
joint Raw geometry/weighted analytic conditions, or full Thom--Euler/03.06.
-/


section

/-!
The actual B-dependent radial coefficient and the literal normal remainder
after the original nu-fold angular covering and ell killing character.
The already-qualified smooth regularized normal covector supplies the axis
extension with the exact factor -nu. No whole CoverConnectionCondition,
native adjoint derivative, or end-longitude comparison is claimed here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology
open scoped ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundarySmoothEndMatrix


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverNormalResidual

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The original cutoff is one near zero, so its actual radial composition
is smooth on the entire normal plane, including zero. -/
theorem actualBoundaryAngularCutoff_norm_smooth :
    ContDiff ℝ ∞ (fun w : Model 2 => actualBoundaryAngularCutoff G E nu ell B hB ‖w‖) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst w
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Model 2)
      (div_pos (actualBoundaryUniformNormalRadius_properties G E nu ell B hB).1
        (by norm_num : (0 : ℝ) < 4))] with y hy
    apply (actualBoundaryAngularCutoff_properties G E nu ell B hB).2.1 ‖y‖ (norm_nonneg _)
    have hyr : ‖y‖ < actualBoundaryUniformNormalRadius G E nu ell B hB / 4 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact hyr.le
  · exact (actualBoundaryAngularCutoff_properties G E nu ell B hB).1.contDiffAt.comp w
      (contDiffAt_norm ℝ hw)

/-- Literal ell minus nu*omega*chi coefficient, with no rescaled weight. -/
def actualCoverNormalCovector (omega : ℝ) (w : Model 2) : Model 2 →L[ℝ] ℝ :=
  ((ell : ℝ) - (nu : ℝ) * omega * actualBoundaryAngularCutoff G E nu ell B hB ‖w‖) •
    NormalCone.thetaForm w

theorem actualCoverNormalCovector_eq_regularized (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) (w : Model 2) :
    actualCoverNormalCovector G E nu ell B hB omega w =
      (-(nu : ℝ)) • actualRegularizedNormalCovector G E nu ell B hB omega w := by
  unfold actualCoverNormalCovector actualRegularizedNormalCovector
  rw [smul_smul, ← hintegral]
  congr 1
  ring

theorem actualCoverNormalCovector_zero_near (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) (w : Model 2)
    (hw : ‖w‖ ≤ actualBoundaryUniformNormalRadius G E nu ell B hB / 4) :
    actualCoverNormalCovector G E nu ell B hB omega w = 0 := by
  rw [actualCoverNormalCovector_eq_regularized G E nu ell B hB omega hintegral,
    actualRegularizedNormalCovector_zero_near G E nu ell B hB omega w hw, smul_zero]

theorem actualCoverNormalCovector_smooth (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) :
    ContDiff ℝ ∞ (actualCoverNormalCovector G E nu ell B hB omega) := by
  have hc : ContDiff ℝ ∞ (fun _ : Model 2 => (-(nu : ℝ))) := contDiff_const
  have h : ContDiff ℝ ∞ (fun w : Model 2 =>
      (-(nu : ℝ)) • actualRegularizedNormalCovector G E nu ell B hB omega w) :=
    hc.smul (actualRegularizedNormalCovector_smooth G E nu ell B hB omega)
  have he : actualCoverNormalCovector G E nu ell B hB omega =
      (fun w : Model 2 =>
        (-(nu : ℝ)) • actualRegularizedNormalCovector G E nu ell B hB omega w) :=
    funext (actualCoverNormalCovector_eq_regularized G E nu ell B hB omega hintegral)
  rw [he]
  exact h

/-- Pull back the same actual normal coefficient along the original physical
normal projection, on all four-dimensional coordinates. -/
def actualCoverNormalOneForm (omega : ℝ) (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (actualCoverNormalCovector G E nu ell B hB omega (normalProjection z)).comp normalProjection

theorem actualCoverNormalOneForm_apply (omega : ℝ) (z v : Model 4) :
    actualCoverNormalOneForm G E nu ell B hB omega z v =
      ((ell : ℝ) - (nu : ℝ) * omega * actualBoundaryAngularCutoff G E nu ell B hB
        ‖normalProjection z‖) * NormalCone.thetaForm (normalProjection z) (normalProjection v) := rfl

theorem actualCoverNormalOneForm_smooth (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) :
    ContDiff ℝ ∞ (actualCoverNormalOneForm G E nu ell B hB omega) :=
  ((actualCoverNormalCovector_smooth G E nu ell B hB omega hintegral).comp
    normalProjection.contDiff).clm_comp contDiff_const

theorem actualCoverNormalOneForm_zero_near (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) (z : Model 4)
    (hz : ‖normalProjection z‖ ≤ actualBoundaryUniformNormalRadius G E nu ell B hB / 4) :
    actualCoverNormalOneForm G E nu ell B hB omega z = 0 := by
  unfold actualCoverNormalOneForm
  rw [actualCoverNormalCovector_zero_near G E nu ell B hB omega hintegral _ hz,
    ContinuousLinearMap.zero_comp]

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverNormalResidual
end
end

section

/-!
Actual differential identities for the ORIGINAL radius-preserving integer-angle
uniformizer. The original normal theta pullback is reused, not reproved. The
normal residual below is the literal ell killing coefficient minus the pullback
of omega*chi_B*dtheta, at every off-axis point and every physical tangent.
Its smooth extension is the SAME already-constructed actualCoverNormalOneForm.
This file does not assert the whole CoverConnectionCondition, a smooth base map
at the axis, native adjoint derivative compatibility, or joint Raw transport.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeNormalCutoffCovariance
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryLiftCoordinates NativeActualBoundaryTransitionGeometry
open NativeActualRelativeAdaptedNormalCharts NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualPreferredConeOverlap NativeActualBoundaryAngularEnd
open NativeActualBoundaryRelativeReduction NativeActualBoundarySmoothEndMatrix
open KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverNormalResidual


namespace KnotHolonomy.ContractRevision20261027.NativeActualCoverUniformizerCalculus

theorem actualOriginalCoverNormalRadius (nu : ℕ) (z : Model 4) :
    normalRadius (normalUniformizingCoordinates nu z) = normalRadius z := by
  rw [normalRadius_eq_normalProjection_norm, actualUniformizingCoordinates_normal,
    NormalCone.coverMap_norm, normalRadius_eq_normalProjection_norm]

theorem actualOriginalCoverFDerivNormal (nu : ℕ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    normalProjection (fderiv ℝ (normalUniformizingCoordinates nu) z v) =
      fderiv ℝ (NormalCone.coverMap nu) (normalProjection z) (normalProjection v) := by
  have hu := ((normalUniformizingCoordinates_contDiffAt nu hz).differentiableAt
    (by simp)).hasFDerivAt
  have hn := normalProjection.hasFDerivAt.comp z hu
  have hc := (((NormalCone.coverMap_contDiffAt nu hz).differentiableAt
    (by simp)).hasFDerivAt).comp z normalProjection.hasFDerivAt
  have he : (fun y : Model 4 => normalProjection (normalUniformizingCoordinates nu y)) =
      (fun y : Model 4 => NormalCone.coverMap nu (normalProjection y)) :=
    funext (actualUniformizingCoordinates_normal nu)
  change HasFDerivAt (fun y : Model 4 => normalProjection (normalUniformizingCoordinates nu y))
    (normalProjection.comp (fderiv ℝ (normalUniformizingCoordinates nu) z)) z at hn
  rw [he] at hn
  have hd := hn.unique hc
  exact congrArg (fun L : Model 4 →L[ℝ] Model 2 => L v) hd

private def originalBaseProjectionCLM : Model 4 →L[ℝ] Model 2 :=
  (ContinuousLinearMap.fst ℝ (Model 2) (Model 2)).comp
    originalFourCoordinateSplit.toContinuousLinearMap

private theorem originalBaseProjectionCLM_apply (z : Model 4) :
    originalBaseProjectionCLM z = baseCoordinates z := by
  change (originalFourCoordinateSplit z).1 = baseCoordinates z
  exact (actualBaseCoordinates_eq_originalSplit z).symm

theorem actualOriginalCoverFDerivBase (nu : ℕ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    baseCoordinates (fderiv ℝ (normalUniformizingCoordinates nu) z v) =
      baseCoordinates v := by
  have hu := ((normalUniformizingCoordinates_contDiffAt nu hz).differentiableAt
    (by simp)).hasFDerivAt
  have hb := originalBaseProjectionCLM.hasFDerivAt.comp z hu
  have he : (fun y : Model 4 => originalBaseProjectionCLM (normalUniformizingCoordinates nu y)) =
      originalBaseProjectionCLM := by
    funext y
    rw [originalBaseProjectionCLM_apply, actualUniformizingCoordinates_base,
      originalBaseProjectionCLM_apply]
  change HasFDerivAt (fun y : Model 4 => originalBaseProjectionCLM (normalUniformizingCoordinates nu y))
    (originalBaseProjectionCLM.comp (fderiv ℝ (normalUniformizingCoordinates nu) z)) z at hb
  rw [he] at hb
  have hd := hb.unique (originalBaseProjectionCLM.hasFDerivAt (x := z))
  have hv := congrArg (fun L : Model 4 →L[ℝ] Model 2 => L v) hd
  simpa only [ContinuousLinearMap.comp_apply, originalBaseProjectionCLM_apply] using hv

theorem actualOriginalCoverAngularCoefficient (nu : ℕ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    angularCoefficient (normalUniformizingCoordinates nu z)
      (fderiv ℝ (normalUniformizingCoordinates nu) z v) =
        (nu : ℝ) * angularCoefficient z v := by
  rw [angularCoefficient_eq_normalAngular, actualUniformizingCoordinates_normal,
    actualOriginalCoverFDerivNormal nu z v hz,
    originalNormalAngular_eq_nativeTheta _ _ (NormalCone.coverMap_ne_zero nu hz),
    NormalCone.coverMap_thetaForm nu hz,
    angularCoefficient_eq_normalAngular, originalNormalAngular_eq_nativeTheta _ _ hz]

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

theorem actualOriginalCoverRadialCutoff (z : Model 4) :
    actualBoundaryAngularCutoff G E nu ell B hB (normalRadius (normalUniformizingCoordinates nu z)) =
      actualBoundaryAngularCutoff G E nu ell B hB ‖normalProjection z‖ := by
  rw [actualOriginalCoverNormalRadius, normalRadius_eq_normalProjection_norm]

/-- Literal scalar normal remainder in the SAME physical coordinates. The
identity itself uses no integrality assumption; the already-proved smooth axis
extension applies when the original nu*omega=ell condition is supplied. -/
theorem actualOriginalCoverNormalResidual (omega : ℝ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    (ell : ℝ) * angularCoefficient z v -
      omega * actualBoundaryAngularCutoff G E nu ell B hB
        (normalRadius (normalUniformizingCoordinates nu z)) *
        angularCoefficient (normalUniformizingCoordinates nu z)
          (fderiv ℝ (normalUniformizingCoordinates nu) z v) =
      actualCoverNormalOneForm G E nu ell B hB omega z v := by
  rw [actualOriginalCoverRadialCutoff, actualOriginalCoverAngularCoefficient nu z v hz,
    actualCoverNormalOneForm_apply, angularCoefficient_eq_normalAngular,
    originalNormalAngular_eq_nativeTheta _ _ hz]
  ring

end KnotHolonomy.ContractRevision20261027.NativeActualCoverUniformizerCalculus
end
end

section

/-!
Literal local formulas for the SAME actual corrected ambient reference.
The already-qualified protected connection is reused on the entire actual N_B,
for every totalized section and every original tangent. No flatness or
coefficient-equality premise is added. The original two cutoff factors, both
ends, longitude term and physical frame are kept exactly as constructed.

UNEXECUTED candidate. This does not assert smoothness of the radius-preserving
uniformizing map on its axis. Full-cover coefficient smoothness and comparison
with the actual native adjoint derivative remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualEndCorrectionCutoff
open NativeActualBoundaryAmbientEndMatrix NativeActualFundamentalMatrixAction
open NativeActualBoundaryEndConnection NativeActualSectionNormalSupport
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverLocalFormula
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- Extract the actual protected equality on every point of N_B from the
existing construction. The original arbitrary section is not assumed smooth. -/
theorem actualParallelConnection_eq_flat_on_neighborhood
    (σ : (q : Ambient d) → E.AmbientFiber q) (q : Ambient d)
    (hq : q ∈ actualBoundaryNormalNeighborhood G E nu ell B hB) :
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  (NativeActualParallelBoundaryReduction.data G E nu ell B hB).val σ q =
    localConnection E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) σ q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  change NativeActualProtectedSU2Connection.connection E.bundle
    (NativeActualParallelBoundaryReduction.sectionData G E) _ _ _ σ q = _
  apply NativeActualProtectedSU2Connection.connection_eq_flat
  exact Or.inl (subset_closure hq)

/-- The corrected reference retains its literal actual correction; the
qualified base becomes its constructed flat derivative on this same N_B. -/
theorem actualBoundaryEndConnection_eq_flat_add_correction (omega : ℝ)
    (σ : (q : Ambient d) → E.AmbientFiber q) (q : Ambient d)
    (hq : q ∈ actualBoundaryNormalNeighborhood G E nu ell B hB) :
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  ∀ v : TangentSpace (𝓡 4) q,
    actualBoundaryEndConnection G E nu ell B hB omega σ q v =
      localConnection E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) σ q v +
        actualEndCorrectionOneForm G E nu ell B hB omega q (σ q) v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  rw [actualBoundaryEndConnection_apply,
    actualParallelConnection_eq_flat_on_neighborhood G E nu ell B hB σ q hq]

/-- Full literal coefficient formula, with both original ends and both
original cutoff factors, in exactly the original determinant-one frame. -/
theorem actualBoundaryEndConnection_coordinate_formula (omega : ℝ)
    (σ : (q : Ambient d) → E.AmbientFiber q) (q : Ambient d)
    (hq : q ∈ actualBoundaryNormalNeighborhood G E nu ell B hB) :
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  ∀ v : TangentSpace (𝓡 4) q,
    coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q
        (actualBoundaryEndConnection G E nu ell B hB omega σ q v) =
      mvfderiv (𝓡 4)
        (coefficientSection E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) σ) q v +
      ∑ side : Bool, actualEndCorrectionCutoff G E side q •
        actualMatrixAction
          (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q) •
            actualAmbientEndMatrix G E nu ell B hB omega side q v)
          (coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q (σ q)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  have hqU : q ∈ (NativeActualParallelBoundaryReduction.sectionData G E).domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure hq)).1
  let co : E.AmbientFiber q →L[ℝ] SU2Model :=
    (coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q).restrictScalars ℝ
  rw [actualBoundaryEndConnection_eq_flat_add_correction G E nu ell B hB omega σ q hq]
  change co (_ + _) = _
  rw [map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact coordinateMap_localConnection E.bundle
      (NativeActualParallelBoundaryReduction.sectionData G E) q hqU σ v
  · rw [actualEndCorrectionOneForm_apply]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro side hside
    rw [map_smul, actualEndLocalOneForm_apply]
    congr 1
    exact coordinateMap_frameMap E.bundle
      (NativeActualParallelBoundaryReduction.sectionData G E) q hqU _

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverLocalFormula
end
end

section

/-!
The literal normal matrix component of the SAME covering connection. The
original full SU(2) killing gauge, its already-proved genuine logarithmic
derivative, the original radius-preserving cover, H, ell and nu*omega are kept.
The matrix space here is exactly the original intermediate Matrix2 realization;
the physical adjoint half-trace norm is not replaced. This supplies the normal
component and its whole-axis smooth extension, not the full native adjoint
derivative comparison or the complete CoverConnectionCondition.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open NormalCone CompatibleCover SU2HilbertTrace
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryLiftCoordinates NativeActualBoundaryRelativeReduction
open KnotHolonomy.ContractRevision20261027
open NativeActualBoundaryCoverNormalResidual NativeActualCoverUniformizerCalculus

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverGaugeNormal

def actualCoverKillingMatrix (ell : ℕ) (z : Model 4) : Matrix2 :=
  (killingGauge ell (normalProjection z) : Matrix2)

theorem actualCoverKillingMatrix_contDiffAt (ell : ℕ) (z : Model 4)
    (hz : normalProjection z ≠ 0) :
    ContDiffAt ℝ ∞ (actualCoverKillingMatrix ell) z :=
  (killingGauge_contDiffAt ell hz).comp z normalProjection.contDiff.contDiffAt

theorem actualCoverKillingMatrix_fderiv (ell : ℕ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    fderiv ℝ (actualCoverKillingMatrix ell) z v =
      (-(ell : ℝ) * thetaForm (normalProjection z) (normalProjection v)) •
        (H * actualCoverKillingMatrix ell z) := by
  have hg := ((killingGauge_contDiffAt ell hz).differentiableAt (by simp)).hasFDerivAt
  have hc := hg.comp z normalProjection.hasFDerivAt
  change fderiv ℝ ((fun w : Model 2 => (killingGauge ell w : Matrix2)) ∘ normalProjection) z v = _
  rw [hc.fderiv]
  exact killingGauge_fderiv ell hz (normalProjection v)

theorem actualCoverKillingMatrix_logDerivative (ell : ℕ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    fderiv ℝ (actualCoverKillingMatrix ell) z v *
        (((killingGauge ell (normalProjection z))⁻¹ : SU2) : Matrix2) =
      (-(ell : ℝ) * thetaForm (normalProjection z) (normalProjection v)) • H := by
  have he : fderiv ℝ (actualCoverKillingMatrix ell) z v =
      fderiv ℝ (fun w : Model 2 => (killingGauge ell w : Matrix2))
        (normalProjection z) (normalProjection v) := by
    calc
      fderiv ℝ (actualCoverKillingMatrix ell) z v =
          (-(ell : ℝ) * thetaForm (normalProjection z) (normalProjection v)) •
            (H * actualCoverKillingMatrix ell z) :=
        actualCoverKillingMatrix_fderiv ell z v hz
      _ = fderiv ℝ (fun w : Model 2 => (killingGauge ell w : Matrix2))
          (normalProjection z) (normalProjection v) :=
        (killingGauge_fderiv ell hz (normalProjection v)).symm
  rw [he]
  exact killingGauge_logDerivative ell hz (normalProjection v)

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The same original -omega*dtheta normal reference is radially cut off at
the ORIGINAL covered point and pulled back by its genuine differential. -/
def actualCoveredCutoffNormalMatrixForm (omega : ℝ) :
    TangentMatrixForm 𝓘(ℝ, Model 4) (M := Model 4) := fun z =>
  actualBoundaryAngularCutoff G E nu ell B hB
      (normalRadius (normalUniformizingCoordinates nu z)) •
    ((toMatrix.comp (referenceNormal omega
      (normalProjection (normalUniformizingCoordinates nu z)))).comp
      (normalProjection.comp (fderiv ℝ (normalUniformizingCoordinates nu) z)))

theorem actualCoveredCutoffNormalMatrixForm_apply (omega : ℝ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    actualCoveredCutoffNormalMatrixForm G E nu ell B hB omega z v =
      (-(nu : ℝ) * omega * actualBoundaryAngularCutoff G E nu ell B hB
        ‖normalProjection z‖ * thetaForm (normalProjection z) (normalProjection v)) • H := by
  change actualBoundaryAngularCutoff G E nu ell B hB
      (normalRadius (normalUniformizingCoordinates nu z)) •
    toMatrix (referenceNormal omega (normalProjection (normalUniformizingCoordinates nu z))
      (normalProjection (fderiv ℝ (normalUniformizingCoordinates nu) z v))) = _
  rw [referenceNormal_matrix]
  change actualBoundaryAngularCutoff G E nu ell B hB
      (normalRadius (normalUniformizingCoordinates nu z)) •
    (thetaForm (normalProjection (normalUniformizingCoordinates nu z))
      (normalProjection (fderiv ℝ (normalUniformizingCoordinates nu) z v)) •
        (-omega • H)) = _
  rw [actualOriginalCoverRadialCutoff, actualUniformizingCoordinates_normal,
    actualOriginalCoverFDerivNormal nu z v hz, coverMap_thetaForm nu hz,
    smul_smul, smul_smul]
  congr 1
  ring

/-- The SAME smooth scalar residual is realized in the original H direction. -/
def actualKilledNormalMatrixExtension (omega : ℝ) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight H).comp
    (actualCoverNormalOneForm G E nu ell B hB omega z)

theorem actualKilledNormalMatrixExtension_apply (omega : ℝ) (z v : Model 4) :
    actualKilledNormalMatrixExtension G E nu ell B hB omega z v =
      actualCoverNormalOneForm G E nu ell B hB omega z v • H := rfl

theorem actualKilledNormalMatrixExtension_smooth (omega : ℝ)
    (hintegral : (nu : ℝ) * omega = ell) :
    ContDiff ℝ ∞ (actualKilledNormalMatrixExtension G E nu ell B hB omega) := by
  have hH : ContDiff ℝ ∞ (fun _ : Model 4 =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight H) := contDiff_const
  exact hH.clm_comp (actualCoverNormalOneForm_smooth G E nu ell B hB omega hintegral)

/-- The ORIGINAL full SU(2) gauge transform agrees with the SAME extension at
every original off-axis point and tangent, with the exact ell-nu*omega*chi sign.
No coefficient-equality or derivative-comparison hypothesis is introduced. -/
theorem actualKilledCutoffNormalMatrixForm_eq_extension (omega : ℝ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    manifoldGaugeTransform 𝓘(ℝ, Model 4)
      (actualCoveredCutoffNormalMatrixForm G E nu ell B hB omega)
      (fun y => killingGauge ell (normalProjection y)) z v =
        actualKilledNormalMatrixExtension G E nu ell B hB omega z v := by
  rw [manifoldGaugeTransform_apply,
    actualCoveredCutoffNormalMatrixForm_apply G E nu ell B hB omega z v hz,
    mvfderiv_eq_fderiv]
  change (killingGauge ell (normalProjection z) : Matrix2) *
      ((-(nu : ℝ) * omega * actualBoundaryAngularCutoff G E nu ell B hB
        ‖normalProjection z‖ * thetaForm (normalProjection z) (normalProjection v)) • H) *
      (((killingGauge ell (normalProjection z))⁻¹ : SU2) : Matrix2) -
    fderiv ℝ (actualCoverKillingMatrix ell) z v *
      (((killingGauge ell (normalProjection z))⁻¹ : SU2) : Matrix2) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, killingGauge_conjugates_H,
    actualCoverKillingMatrix_logDerivative ell z v hz,
    actualKilledNormalMatrixExtension_apply, actualCoverNormalOneForm_apply,
    ← sub_smul]
  congr 1
  ring

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverGaugeNormal
end
end

section

/-!
Exact removal of the auxiliary spatial cutoff from the SAME actual end
correction on its original seam. The literal time cutoff is kept. Its support
lies in positive original time, where the constructed spatial cutoff is one.
Both original ends, all seam points and all physical vectors are retained.
This is a direct coefficient identity; full axis smoothness is still separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualEndCorrectionCutoff NativeActualBoundaryAmbientEndMatrix
open NativeActualBoundaryEndConnection NativeActualFundamentalMatrixAction
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverCutoffFormula
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d)

/-- Recover the literal original closed end from the actual seam inverse,
including time zero. No replacement time coordinate is introduced. -/
theorem actualSeam_nonnegative_mem_closedEnd (side : Bool) (q : Ambient d)
    (hq : q ∈ originalSeamOpen G side)
    (ht : 0 ≤ actualSeamRealTime G side q) :
    q ∈ originalClosedEnd d side := by
  let p := (originalSeamHomeomorph G side).symm q
  let t : EndTime := ⟨(p.2 : ℝ), ht⟩
  have htime : seamTimeOfEndTime d t = p.2 := Subtype.ext rfl
  have hn := originalSeamMap_nonnegative_time d side (p.1, t)
  rw [htime] at hn
  have hi := (originalSeamHomeomorph G side).right_inv
    (show q ∈ (originalSeamHomeomorph G side).target by
      rw [originalSeamHomeomorph_target]
      exact hq)
  change originalSeamMap d side p = q at hi
  rw [originalClosedEnd_eq_range]
  exact ⟨(p.1, t), hn.symm.trans hi⟩

variable (E : FramedSU2Bundle.{u} d G)

/-- The spatial factor cancels because the ACTUAL temporal factor vanishes
before time one half, and the actual spatial cutoff is one thereafter. -/
theorem actualEndCorrectionCutoff_mul_time_on_seam (side : Bool) (q : Ambient d)
    (hq : q ∈ originalSeamOpen G side) :
    actualEndCorrectionCutoff G E side q *
        actualEndCorrectionTimeCutoff (actualSeamRealTime G side q) =
      actualEndCorrectionTimeCutoff (actualSeamRealTime G side q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  by_cases ht : actualSeamRealTime G side q ≤ 1 / 2
  · rw [actualEndCorrectionTimeCutoff_zero _ ht, mul_zero]
  · have hclosed := actualSeam_nonnegative_mem_closedEnd G side q hq (by linarith)
    rw [(actualEndCorrectionCutoff_properties G E side).2.2.1 q hclosed, one_mul]

variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The equality holds for the literal original physical one-form, every
physical fiber vector and every original tangent direction on the full seam. -/
theorem actualEndCorrectionCutoff_smul_localOneForm_on_seam
    (omega : ℝ) (side : Bool) (q : Ambient d)
    (hq : q ∈ originalSeamOpen G side) (w : E.AmbientFiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
      actualEndCorrectionCutoff G E side q •
          actualEndLocalOneForm G E nu ell B hB omega side q w v =
        actualEndLocalOneForm G E nu ell B hB omega side q w v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  by_cases ht : actualSeamRealTime G side q ≤ 1 / 2
  · simp only [actualEndLocalOneForm_apply, actualEndCorrectionTimeCutoff_zero _ ht,
      zero_smul, map_zero, ContinuousLinearMap.zero_apply, smul_zero]
  · have hclosed := actualSeam_nonnegative_mem_closedEnd G side q hq (by linarith)
    rw [(actualEndCorrectionCutoff_properties G E side).2.2.1 q hclosed, one_smul]

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverCutoffFormula
end
end

section

/-!
Literal local coefficient formulas for the SAME native reference C, including
the actual restricted Abar, both original end corrections and MINUS omega eta.
The existing actual Abar formula holds for arbitrary totalized sections, so
the original complement zero extension supplies every original section here.
No smoothness, flatness or coefficient identity is added as a premise.
The native adjoint comparison and full covering extension are later obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualEndCorrectionCutoff
open NativeActualBoundaryAmbientEndMatrix NativeActualFundamentalMatrixAction
open NativeActualBoundaryEndConnection NativeActualSectionNormalSupport
open NativeActualBoundaryNormalReference NativeActualComplementConnectionRestriction
open NativeActualComplementSectionExtension
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection NativeActualBoundaryCoverLocalFormula


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverReferenceFormula

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

theorem actualSingularOneForm_coordinate (omega : ℝ) (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB) (w : E.Fiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
        (actualSingularOneForm G E nu ell B hB omega q w v) =
      actualMatrixAction ((-omega * actualBoundaryCutoffAngularForm G E nu ell B hB q v) •
          KnotHolonomy.Analysis.SU2AngularConnection.H)
        (coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val w) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  have hqU : q.val ∈ (NativeActualParallelBoundaryReduction.sectionData G E).domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure hq)).1
  rw [actualSingularOneForm_apply]
  exact coordinateMap_frameMap E.bundle
    (NativeActualParallelBoundaryReduction.sectionData G E) q.val hqU _

/-- Every original complement section is kept, with its literal zero extension
only as the existing ambient evaluation device. Both ends, the original time
cutoff and spatial cutoff and the entire singular coefficient remain present. -/
theorem actualBoundaryNativeReference_coordinate (omega : ℝ)
    (s : ASDConfiguration.Section E) (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
          (actualBoundaryNativeReference G E nu ell B hB omega s q v) =
        (mvfderiv (𝓡 4)
          (coefficientSection E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
            (actualComplementZeroExtension G E s)) q.val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) +
        ∑ side : Bool, actualEndCorrectionCutoff G E side q.val •
          actualMatrixAction
            (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q.val) •
              actualAmbientEndMatrix G E nu ell B hB omega side q.val
                (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v))
            (coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
              q.val (s q))) +
        actualMatrixAction ((-omega * actualBoundaryCutoffAngularForm G E nu ell B hB q v) •
            KnotHolonomy.Analysis.SU2AngularConnection.H)
          (coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
            q.val (s q)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  rw [actualBoundaryNativeReference_apply, map_add,
    actualSingularOneForm_coordinate G E nu ell B hB omega q hq,
    actualComplementConnection_apply,
    actualBoundaryEndConnection_coordinate_formula G E nu ell B hB omega
      (actualComplementZeroExtension G E s) q.val hq]
  simp only [actualComplementZeroExtension_apply]

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverReferenceFormula
end
end

section

/-!
The actual regularized normal component of the SAME ambient end correction,
pulled back by the ORIGINAL radius-preserving uniformizer. This supplies its
actual smooth matrix extension, not a regularity hypothesis for a replacement
connection. The coefficient nu*omega*(chi_B-1), the original H and all physical
normal directions are retained. The existing whole-plane smooth covector and
the original cover theta pullback are reused. Full CoverConnectionCondition
and the actual native adjoint comparison remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open NormalCone CompatibleCover SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryLiftCoordinates NativeActualBoundaryRelativeReduction
open NativeActualBoundarySmoothEndMatrix
open KnotHolonomy.ContractRevision20261027.NativeActualCoverUniformizerCalculus

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverRegularizedNormal

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The literal nu multiple of the SAME already-constructed regularized normal
covector, in the unchanged original H direction. -/
def actualCoveredRegularizedNormalMatrix (omega : ℝ) (z : Model 4) :
    Model 4 →L[ℝ] Matrix2 :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight H).comp
    (((nu : ℝ) • actualRegularizedNormalCovector G E nu ell B hB omega
      (normalProjection z)).comp normalProjection)

theorem actualCoveredRegularizedNormalMatrix_apply (omega : ℝ) (z v : Model 4) :
    actualCoveredRegularizedNormalMatrix G E nu ell B hB omega z v =
      ((nu : ℝ) * (omega *
        (actualBoundaryAngularCutoff G E nu ell B hB ‖normalProjection z‖ - 1) *
          thetaForm (normalProjection z) (normalProjection v))) • H := rfl

/-- Smooth on all original four-dimensional coordinates, including the entire
normal axis. Compatibility is not needed for this regularized summand. -/
theorem actualCoveredRegularizedNormalMatrix_smooth (omega : ℝ) :
    ContDiff ℝ ∞ (actualCoveredRegularizedNormalMatrix G E nu ell B hB omega) := by
  have hnormal : ContDiff ℝ ∞ (fun z : Model 4 =>
      (nu : ℝ) • actualRegularizedNormalCovector G E nu ell B hB omega
        (normalProjection z)) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => (nu : ℝ))).smul
      ((actualRegularizedNormalCovector_smooth G E nu ell B hB omega).comp
      normalProjection.contDiff)
  have hH : ContDiff ℝ ∞ (fun _ : Model 4 =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight H) := contDiff_const
  exact hH.clm_comp (hnormal.clm_comp contDiff_const)

/-- The genuine differential pullback of the original regularized normal term
of actualRegularizedSourceMatrix equals the SAME extension, for every off-axis
point and every original tangent. No pullback-equality premise is introduced. -/
theorem actualCoveredRegularizedNormalMatrix_pullback (omega : ℝ) (z v : Model 4)
    (hz : normalProjection z ≠ 0) :
    (actualRegularizedNormalCovector G E nu ell B hB omega
      (normalProjection (normalUniformizingCoordinates nu z))).smulRight H
        (normalProjection (fderiv ℝ (normalUniformizingCoordinates nu) z v)) =
      actualCoveredRegularizedNormalMatrix G E nu ell B hB omega z v := by
  rw [actualUniformizingCoordinates_normal, actualOriginalCoverFDerivNormal nu z v hz,
    actualCoveredRegularizedNormalMatrix_apply]
  change (omega * (actualBoundaryAngularCutoff G E nu ell B hB
      ‖coverMap nu (normalProjection z)‖ - 1) *
        thetaForm (coverMap nu (normalProjection z))
          (fderiv ℝ (coverMap nu) (normalProjection z) (normalProjection v))) • H = _
  rw [coverMap_norm, coverMap_thetaForm nu hz]
  congr 1
  ring

/-- The SAME full SU(2) killing gauge leaves this actual correction coefficient
unchanged. This is conjugation of a summand, not its standalone gauge transform. -/
theorem actualCoveredRegularizedNormalMatrix_conjugates (omega : ℝ) (z v : Model 4) :
    (killingGauge ell (normalProjection z) : Matrix2) *
        actualCoveredRegularizedNormalMatrix G E nu ell B hB omega z v *
        (((killingGauge ell (normalProjection z))⁻¹ : SU2) : Matrix2) =
      actualCoveredRegularizedNormalMatrix G E nu ell B hB omega z v := by
  rw [actualCoveredRegularizedNormalMatrix_apply, Matrix.mul_smul, Matrix.smul_mul,
    killingGauge_conjugates_H]

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverRegularizedNormal
end
end

section

/-!
The SAME actual boundary regularized source matrix under the ORIGINAL
radius-preserving tube cover. The original longitudinal covector beta is kept
literally, while only the genuine differential pullback multiplies the normal
coefficient by nu. The actual whole-source smooth extension is the existing
actualRegularizedSourceMatrix evaluated at nu*omega; its smoothness and su2
membership are reused, with no new regularity or equality premise.
This does not identify arbitrary normal charts with end coordinates, or assert
full CoverConnectionCondition, its native adjoint derivative law, or joint Raw.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261026.NativeActualBoundarySmoothEndMatrix
open NormalCone CompatibleCover SU2HilbertTrace


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverRegularizedSource

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The literal true differential pullback of the actual Abar source coefficient
is its constructed full-source extension. The original beta/true-speed circle
covector and every circle/normal tangent are unchanged. -/
theorem actualRegularizedSourceMatrix_originalTubeCover (omega : ℝ) (side : Bool)
    (x : Source) (hx : x.2 ≠ 0) (v : TangentSpace sourceModel x) :
    manifoldPullback sourceModel sourceModel
      (actualRegularizedSourceMatrix G E nu ell B hB omega side)
      (tubeSourceCover nu) x v =
        actualRegularizedSourceMatrix G E nu ell B hB ((nu : ℝ) * omega) side x v := by
  rw [manifoldPullback_apply, tubeSourceCover_mfderiv nu hx,
    actualRegularizedSourceMatrix_apply, actualRegularizedSourceMatrix_apply]
  change _ + (omega *
      (NativeActualBoundaryRelativeReduction.actualBoundaryAngularCutoff G E nu ell B hB
        ‖coverMap nu x.2‖ - 1) *
      thetaForm (coverMap nu x.2) (fderiv ℝ (coverMap nu) x.2 v.2)) • H =
    _ + (((nu : ℝ) * omega) *
      (NativeActualBoundaryRelativeReduction.actualBoundaryAngularCutoff G E nu ell B hB
        ‖x.2‖ - 1) * thetaForm x.2 v.2) • H
  rw [coverMap_norm, coverMap_thetaForm nu hx]
  congr 2
  ring

/-- The SAME full SU(2) killing gauge centralizes the entire actual extended
coefficient, including its nonzero original longitude term. This is the
conjugation term alone; the gauge derivative is the separately proved term. -/
theorem actualRegularizedSourceMatrix_covered_conjugates (omega : ℝ) (side : Bool)
    (x : Source) (v : TangentSpace sourceModel x) :
    (killingGauge ell x.2 : Matrix2) *
        actualRegularizedSourceMatrix G E nu ell B hB ((nu : ℝ) * omega) side x v *
        (((killingGauge ell x.2)⁻¹ : SU2) : Matrix2) =
      actualRegularizedSourceMatrix G E nu ell B hB ((nu : ℝ) * omega) side x v := by
  rw [actualRegularizedSourceMatrix_diagonal, Matrix.mul_smul, Matrix.smul_mul,
    killingGauge_conjugates_H]

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverRegularizedSource
end
end

section

/-!
The already constructed B-dependent chart uses the SAME original end coordinates.
Its full inverse-coordinate formula and its base independence are transported
from the qualified actual relative normal realization. The radius is the
original tube radius, and every original EndTime, including zero, is retained.
No whole cover connection, smooth pullback of an arbitrary ambient coefficient,
native adjoint comparison, or analytic domain identification is assumed here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeActualSurfaceCoordinateDerivative
open NativeActualNormalQuotientCoordinates NativeActualNormalQuotientBundle
open NativeActualNormalizedNormalCharts NativeActualNormalBundleCore
open NativeActualSurfaceOrientationCoefficient
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeAdaptedNormalFrame
open NativeActualRelativeNormalConnectionPullback NativeActualRelativeNormalMetric
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeGaugedNormalFrame
open NativeActualRelativeGaugedNormalTransition NativeActualRelativeNormalEndAgreement
open NativeActualRelativeEndFlatLocalConnection NativeActualRelativeEndFlatConnection
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualPreferredOriginalEndConnectionRate
open NativeActualFinalConeMetricData NativeActualBoundaryNormalCharts
open NativeActualPreferredConeOverlap


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- Literal inverse coordinates in the SAME B-dependent chart. The target
restriction changes neither inverse function nor the original end radius. -/
theorem actualBoundaryChart_originalEnd_inverse_coordinates
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target)
    (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart.symm
        (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) =
      originalFourCoordinateSplit.symm
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t),
          actualRelativeSeamChartMatrix G side s
            (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) v) := by
  have hp' := actualFinalNormalChart_target_subset_preferred G s
    ((actualBoundaryNormalChart_target G E nu ell B hB s _).mp hp).1
  rw [actualBoundaryNormalChart_symm_apply, actualFinalNormalChart_symm_apply]
  exact (actualPreferredChart_originalEnd_inverse_coordinates G side s c t hp' v hv).2

/-- The actual chart map, for the full original tube. This is a function
identity; membership in the smaller B-dependent target is not fabricated. -/
theorem actualBoundaryChart_originalEnd_apply_coordinates
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target)
    (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart
      (originalFourCoordinateSplit.symm
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t),
          actualRelativeSeamChartMatrix G side s
            (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) v)) =
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
  have hp' := actualFinalNormalChart_target_subset_preferred G s
    ((actualBoundaryNormalChart_target G E nu ell B hB s _).mp hp).1
  have h := actualPreferredChart_originalEnd_inverse_coordinates G side s c t hp' v hv
  rw [actualBoundaryNormalChart_apply, actualFinalNormalChart_apply, ← h.2]
  exact (actualPreferredRestrictedNormalChart G s).chart.right_inv h.1

/-- The original circle/time base is independent of the entire normal disk. -/
theorem actualBoundaryChart_originalEnd_inverse_base
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target)
    (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    baseCoordinates ((actualBoundaryNormalChart G E nu ell B hB s).chart.symm
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t))) =
      fixedSurfaceChart G s (originalEndSurfacePoint d side c t) := by
  rw [actualBoundaryChart_originalEnd_inverse_coordinates G E nu ell B hB side s c t hp v hv,
    actualBaseCoordinates_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]

/-- The normal coordinate retains the actual original orthogonal frame. -/
theorem actualBoundaryChart_originalEnd_inverse_normal
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target)
    (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    normalProjection ((actualBoundaryNormalChart G E nu ell B hB s).chart.symm
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t))) =
      actualRelativeSeamChartMatrix G side s
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) v := by
  rw [actualBoundaryChart_originalEnd_inverse_coordinates G E nu ell B hB side s c t hp v hv,
    actualNormalProjection_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]

/-- The actual full derivative in every normal direction is zero on the
original open disk; this follows from an actual constant germ, including at
the normal axis, rather than an added basicness assumption. -/
theorem actualBoundaryChart_originalEnd_base_normalDerivative_zero
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualBoundaryNormalChart G E nu ell B hB s).chart.target)
    (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    fderiv ℝ (fun w : N2 =>
      baseCoordinates ((actualBoundaryNormalChart G E nu ell B hB s).chart.symm
        (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, w), t)))) v = 0 := by
  have he : (fun w : N2 =>
      baseCoordinates ((actualBoundaryNormalChart G E nu ell B hB s).chart.symm
        (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, w), t)))) =ᶠ[𝓝 v]
      (fun _ : N2 => fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with w hw
    exact actualBoundaryChart_originalEnd_inverse_base G E nu ell B hB side s c t hp w hw
  simpa only [fderiv_const_apply] using (he.fderiv_eq (𝕜 := ℝ))

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverEndCoordinates
end
end

section

/-!
The literal original temporal interpolation of the same boundary source
coefficient, including its full nonzero longitude and its MINUS singular
cutoff term. The actual radius-preserving tube differential and full SU(2)
killing gauge give a joint smooth extension for every real time, including
both original endpoints of the transition. No replacement time, radius,
normal weight, or connection-equation premise is introduced.

This constructs and verifies the actual end-coordinate matrix summand. Its
transport to every B-dependent normal chart and the original native adjoint
localLift equality remain separate obligations; no full CoverConnection or
joint Raw conclusion is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundarySmoothEndMatrix
open NativeActualEndCorrectionCutoff NativeActualBoundaryNormalFormConverse
open KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverRegularizedSource
open NormalCone CompatibleCover SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverTimeInterpolation

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The actual temporal end correction and the unchanged singular coefficient,
on the original Circle × normal-plane source. -/
def actualInterpolatedEndSourceMatrix (omega : ℝ) (side : Bool) (t : ℝ) :
    TangentMatrixForm sourceModel (M := Source) :=
  actualEndCorrectionTimeCutoff t • actualRegularizedSourceMatrix G E nu ell B hB omega side -
    manifoldPullback sourceModel 𝓘(ℝ, KnotHolonomy.Family.KnotNormalTwoFrame.E2)
      (fun w => ((omega * actualBoundaryAngularCutoff G E nu ell B hB ‖w‖) •
        thetaForm w).smulRight H) Prod.snd

theorem actualInterpolatedEndSourceMatrix_apply (omega : ℝ) (side : Bool) (t : ℝ)
    (x : Source) (v : TangentSpace sourceModel x) :
    actualInterpolatedEndSourceMatrix G E nu ell B hB omega side t x v =
      actualEndCorrectionTimeCutoff t • actualRegularizedSourceMatrix G E nu ell B hB omega side x v -
      (omega * actualBoundaryAngularCutoff G E nu ell B hB ‖x.2‖ * thetaForm x.2 v.2) • H := by
  change _ - manifoldPullback sourceModel 𝓘(ℝ, KnotHolonomy.Family.KnotNormalTwoFrame.E2)
    (fun w => ((omega * actualBoundaryAngularCutoff G E nu ell B hB ‖w‖) •
      thetaForm w).smulRight H) Prod.snd x v = _
  rw [manifoldPullback_apply, mfderiv_snd]
  rfl

/-- The ORIGINAL radius-preserving differential multiplies only the normal
angular part by nu; the original beta and temporal factor are unchanged. -/
theorem actualInterpolatedEndSourceMatrix_originalTubeCover
    (omega : ℝ) (side : Bool) (t : ℝ) (x : Source) (hx : x.2 ≠ 0)
    (v : TangentSpace sourceModel x) :
    manifoldPullback sourceModel sourceModel
      (actualInterpolatedEndSourceMatrix G E nu ell B hB omega side t)
      (tubeSourceCover nu) x v =
      actualEndCorrectionTimeCutoff t •
        actualRegularizedSourceMatrix G E nu ell B hB ((nu : ℝ) * omega) side x v -
      ((nu : ℝ) * omega * actualBoundaryAngularCutoff G E nu ell B hB ‖x.2‖ *
        thetaForm x.2 v.2) • H := by
  have hr := actualRegularizedSourceMatrix_originalTubeCover G E nu ell B hB omega side x hx v
  rw [manifoldPullback_apply, tubeSourceCover_mfderiv nu hx] at hr
  rw [manifoldPullback_apply, tubeSourceCover_mfderiv nu hx,
    actualInterpolatedEndSourceMatrix_apply, hr]
  change _ - (omega * actualBoundaryAngularCutoff G E nu ell B hB ‖coverMap nu x.2‖ *
    thetaForm (coverMap nu x.2) (fderiv ℝ (coverMap nu) x.2 v.2)) • H = _
  rw [coverMap_norm, coverMap_thetaForm nu hx]
  congr 2
  ring

/-- The full SU(2) negative-phase gauge has its genuine original source
derivative. It is differentiated only off axis. -/
theorem actualSourceKillingGauge_logDerivative (ell : ℕ)
    (x : Source) (hx : x.2 ≠ 0) (v : TangentSpace sourceModel x) :
    mvfderiv sourceModel (fun y : Source => (killingGauge ell y.2 : Matrix2)) x v *
      (((killingGauge ell x.2)⁻¹ : SU2) : Matrix2) =
        (-(ell : ℝ) * thetaForm x.2 v.2) • H := by
  change mvfderiv sourceModel
    ((fun w => (killingGauge ell w : Matrix2)) ∘ Prod.snd) x v * _ = _
  rw [mvfderiv_comp x
    ((killingGauge_contDiffAt ell hx).differentiableAt (by simp)).mdifferentiableAt
    mdifferentiableAt_snd, mvfderiv_eq_fderiv, mfderiv_snd]
  exact killingGauge_logDerivative ell hx v.2

/-- The literal joint extension: temporal end correction minus the same
regularized normal covector. It is defined through the normal axis. -/
def actualInterpolatedCoverMatrixExtension (omega : ℝ) (side : Bool) (t : ℝ) :
    TangentMatrixForm sourceModel (M := Source) :=
  actualEndCorrectionTimeCutoff t •
      actualRegularizedSourceMatrix G E nu ell B hB ((nu : ℝ) * omega) side -
    manifoldPullback sourceModel 𝓘(ℝ, KnotHolonomy.Family.KnotNormalTwoFrame.E2)
      (fun w => (actualRegularizedNormalCovector G E nu ell B hB
        ((nu : ℝ) * omega) w).smulRight H) Prod.snd

theorem actualInterpolatedCoverMatrixExtension_apply
    (omega : ℝ) (side : Bool) (t : ℝ) (x : Source) (v : TangentSpace sourceModel x) :
    actualInterpolatedCoverMatrixExtension G E nu ell B hB omega side t x v =
      actualEndCorrectionTimeCutoff t •
        actualRegularizedSourceMatrix G E nu ell B hB ((nu : ℝ) * omega) side x v -
      (((nu : ℝ) * omega) * (actualBoundaryAngularCutoff G E nu ell B hB ‖x.2‖ - 1) *
        thetaForm x.2 v.2) • H := by
  change _ - manifoldPullback sourceModel 𝓘(ℝ, KnotHolonomy.Family.KnotNormalTwoFrame.E2)
    (fun w => (actualRegularizedNormalCovector G E nu ell B hB
      ((nu : ℝ) * omega) w).smulRight H) Prod.snd x v = _
  rw [manifoldPullback_apply, mfderiv_snd]
  rfl

/-- Joint smoothness in the full original source tangent and ALL real times,
including both endpoints of the actual temporal cutoff. -/
theorem actualInterpolatedCoverMatrixExtension_joint_smooth (omega : ℝ) (side : Bool) :
    ContMDiff (sourceModel.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle sourceModel Source × ℝ =>
        actualInterpolatedCoverMatrixExtension G E nu ell B hB omega side z.2 z.1.proj z.1.2) := by
  have ht : ContMDiff (sourceModel.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle sourceModel Source × ℝ => actualEndCorrectionTimeCutoff z.2) :=
    actualEndCorrectionTimeCutoff_smooth.contMDiff.comp contMDiff_snd
  have hr := (actualRegularizedSourceMatrix_smooth G E nu ell B hB
    ((nu : ℝ) * omega) side).comp
      (contMDiff_fst : ContMDiff (sourceModel.tangent.prod 𝓘(ℝ, ℝ)) sourceModel.tangent ∞
        (Prod.fst : TangentBundle sourceModel Source × ℝ → TangentBundle sourceModel Source))
  have hp : ContMDiff (sourceModel.tangent.prod 𝓘(ℝ, ℝ)) sourceModel ∞
      (fun z : TangentBundle sourceModel Source × ℝ => z.1.proj) :=
    (show ContMDiff sourceModel.tangent sourceModel ∞
      (fun z : TangentBundle sourceModel Source => z.proj) from contMDiff_proj _).comp contMDiff_fst
  have hn := ((actualRegularizedNormalCovector_smooth G E nu ell B hB
    ((nu : ℝ) * omega)).contMDiff.comp (contMDiff_snd.comp hp)).clm_apply
      (tubeNormalVelocity_contMDiff.comp contMDiff_fst)
  convert (ht.smul hr).sub (hn.smul (contMDiff_const (c := H))) using 1
  funext z
  rw [actualInterpolatedCoverMatrixExtension_apply]
  rfl

theorem actualInterpolatedCoverMatrixExtension_su2 (omega : ℝ) (side : Bool) (t : ℝ)
    (x : Source) (v : TangentSpace sourceModel x) :
    actualInterpolatedCoverMatrixExtension G E nu ell B hB omega side t x v ∈ su2 := by
  rw [actualInterpolatedCoverMatrixExtension_apply]
  exact su2.sub_mem (su2.smul_mem _
    (actualRegularizedSourceMatrix_su2 G E nu ell B hB ((nu : ℝ) * omega) side x v))
    (su2.smul_mem _ H_mem_su2)

/-- Actual gauge transformation, with its original derivative and MINUS sign,
equals the same smooth extension at every off-axis source point and tangent. -/
theorem actualInterpolatedEndSourceMatrix_killed_eq_extension
    (omega : ℝ) (hintegral : (nu : ℝ) * omega = (ell : ℝ))
    (side : Bool) (t : ℝ) (x : Source) (hx : x.2 ≠ 0) (v : TangentSpace sourceModel x) :
    manifoldGaugeTransform sourceModel
      (manifoldPullback sourceModel sourceModel
        (actualInterpolatedEndSourceMatrix G E nu ell B hB omega side t)
        (tubeSourceCover nu))
      (fun y : Source => killingGauge ell y.2) x v =
        actualInterpolatedCoverMatrixExtension G E nu ell B hB omega side t x v := by
  rw [manifoldGaugeTransform_apply,
    actualInterpolatedEndSourceMatrix_originalTubeCover G E nu ell B hB omega side t x hx v,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul,
    actualRegularizedSourceMatrix_covered_conjugates G E nu ell B hB omega side x v,
    killingGauge_conjugates_H, actualSourceKillingGauge_logDerivative ell x hx v,
    actualInterpolatedCoverMatrixExtension_apply, sub_sub, ← add_smul]
  congr 1
  congr 1
  rw [← hintegral]
  ring

/-- On the original uniform normal radius divided by four, the extension is
exactly the original longitudinal covector times the unchanged time cutoff. -/
theorem actualInterpolatedCoverMatrixExtension_near_axis
    (omega : ℝ) (side : Bool) (t : ℝ) (x : Source)
    (hx : ‖x.2‖ ≤ actualBoundaryUniformNormalRadius G E nu ell B hB / 4)
    (v : TangentSpace sourceModel x) :
    actualInterpolatedCoverMatrixExtension G E nu ell B hB omega side t x v =
      actualEndCorrectionTimeCutoff t •
        (actualBoundaryLongitudeCovector nu ell B hB side x.1 v.1 • H) := by
  rw [actualInterpolatedCoverMatrixExtension_apply, actualRegularizedSourceMatrix_apply,
    (actualBoundaryAngularCutoff_properties G E nu ell B hB).2.1 _ (norm_nonneg _) hx]
  simp only [sub_self, mul_zero, zero_mul, zero_smul, add_zero, sub_zero]

/-- All original closed-end times t>=1 retain the literal original nonzero
longitude at every normal point, not merely near the normal axis. -/
theorem actualInterpolatedCoverMatrixExtension_original_closedEnd
    (omega : ℝ) (side : Bool) (t : ℝ) (ht : 1 ≤ t)
    (x : Source) (v : TangentSpace sourceModel x) :
    actualInterpolatedCoverMatrixExtension G E nu ell B hB omega side t x v =
      actualBoundaryLongitudeCovector nu ell B hB side x.1 v.1 • H := by
  rw [actualInterpolatedCoverMatrixExtension_apply, actualRegularizedSourceMatrix_apply,
    actualEndCorrectionTimeCutoff_one t ht, one_smul, add_sub_cancel_right]

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverTimeInterpolation
end
end

end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualBoundaryNativeCoverBundle -/
section

/-!
The seven exact SOURCE-passed bodies supplying the SAME physical-C native law.
Every nonimport byte, original full type and proof remains unchanged, in closed
sections and original dependency order. Historical UNEXECUTED comments in the
exact bodies remain historical; their actual terminal receipts are pinned.

The existing whole CoverCoefficients56 is the sole localFormula/Cformula owner.
Those five public bodies and the old individual formula modules are neither
copied nor imported here. Existing geometry74/seed30/native18 remain external;
the raw1 value and all original prior qualified owners are not copied.

This import-rebased WHOLE35 is UNEXECUTED. Individual successes do not supply
whole SOURCE, generated/private all-owned, axioms, same-source, restoration,
or adoption credit. There is no new mathematical public credit from assembly.
Equality to the actual full-axis coefficient, full CoverConnection, same Raw
GeometryConditions, all weighted admission and the full contracts remain OPEN.
-/


section ActualNativeCoverExactBody01

/-!
Actual global smooth test sections for the SAME relative frame R_B, and the
literal coefficient derivative of the SAME reference C on the original open
complement. A genuine ambient bump, equal to one near the chosen point, is
multiplied by the existing joint smooth frame. The ambient section is then
restricted using the original pullback bundle. No global frame or global
extension is an assumption.

The coefficient chain rule differentiates the existing zero extension only
at interior complement points and uses the actual inclusion tangent. Both
end correction terms, all original cutoffs/times, MINUS omega eta, B and hB,
all original points, tangent vectors and model vectors remain unchanged.
The subsequent native adjoint comparison uses these actual test sections.
SOURCE, strict qualification, external restoration and adoption are separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualEndCorrectionCutoff
open NativeActualBoundaryAmbientEndMatrix NativeActualFundamentalMatrixAction
open NativeActualBoundaryNormalReference NativeActualComplementSectionExtension
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection NativeActualBoundaryCoverReferenceFormula


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryRelativeFrameTests

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

private theorem restrictedAmbientSection_smooth:
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ (t : (y : Ambient d) → E.AmbientFiber y)
    (ht : ASDReference.SmoothAmbientSection E t),
    ASDConfiguration.SmoothSection E (fun q : Complement G => t q.val) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro t ht
  change ContMDiff (𝓡 4) IF ∞
    (fun q : Complement G => (⟨q, t q.val⟩ : TotalSpace SU2Model E.Fiber))
  intro q
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  let inc : C(Complement G, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model
      ((inc : Complement G → Ambient d) *ᵖ E.AmbientFiber) (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hq : q.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (Subtype.val : Complement G → Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).contMDiffAt
  have htotal : ContMDiffAt (𝓡 4) IF ∞
      (fun r : Complement G => (⟨r.val, t r.val⟩ : TotalSpace SU2Model E.AmbientFiber)) q :=
    (ht.contMDiffAt (x := q.val)).comp q hi
  have hc := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun r : Complement G =>
      (⟨r.val, t r.val⟩ : TotalSpace SU2Model E.AmbientFiber))
    (x₀ := q) (e.mem_source.mpr hq)).mp htotal).2
  apply (ep.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun r : Complement G => (⟨r, t r.val⟩ : TotalSpace SU2Model E.Fiber))
    (x₀ := q) (ep.mem_source.mpr hq)).mpr
  exact ⟨contMDiffAt_id, hc⟩

variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- Every original point and every model vector have an actual global smooth
test section whose local physical value is the original R_B frame vector. -/
theorem actualBoundaryRelativeFrame_global_test:
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB)
    (w : SU2Model),
    ∃ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s ∧
          (∀ᶠ (r : Complement G) in 𝓝 q, s r =
            frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) r.val w) ∧
          (∀ᶠ (r : Complement G) in 𝓝 q,
            coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
              r.val (s r) = w) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro q hq w
  let R := NativeActualParallelBoundaryReduction.sectionData G E
  have hqU : q.val ∈ R.domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure hq)).1
  have hf : ContMDiffOn (𝓡 4) IF ∞
      (fun y : Ambient d => (⟨y, frameMap E.bundle R y w⟩ :
        TotalSpace SU2Model E.AmbientFiber)) R.domain := by
    letI : TopologicalSpace (Ambient d × SU2Model) :=
      @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance
    have hp : ContMDiffOn (𝓡 4) IF ∞
        (fun y : Ambient d => (y, w)) (R.domain : Set (Ambient d)) :=
      contMDiffOn_id.prodMk (contMDiffOn_const (c := w))
    have hh := (frameTotal_contMDiffOn E.bundle R).comp hp (fun y hy => hy)
    exact hh
  have hd : Disjoint (R.domain : Set (Ambient d))ᶜ ({q.val} : Set (Ambient d)) := by
    apply Set.disjoint_left.mpr
    intro y hy hyq
    have heq : y = q.val := Set.mem_singleton_iff.mp hyq
    subst y
    exact hy hqU
  obtain ⟨b, hbzero, hbone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      R.domain.isOpen.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : Ambient d → ℝ) ⊆ R.domain := by
    intro y hy
    by_contra hout
    have he : (b : Ambient d → ℝ) =ᶠ[𝓝 y] (0 : Ambient d → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  let t (y : Ambient d) : E.AmbientFiber y := b y • frameMap E.bundle R y w
  have ht : ASDReference.SmoothAmbientSection E t :=
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn R.domain.isOpen hbsupp hf
  let s : ASDConfiguration.Section E := fun r => t r.val
  have hs : ASDConfiguration.SmoothSection E s := restrictedAmbientSection_smooth G E t ht
  have hone : ∀ᶠ y in 𝓝 q.val, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton q.val))
  have hframe : ∀ᶠ (r : Complement G) in 𝓝 q, s r = frameMap E.bundle R r.val w := by
    filter_upwards [continuous_subtype_val.continuousAt hone] with r hr
    dsimp only [s, t]
    rw [hr, one_smul]
  refine ⟨s, hs, hframe, ?_⟩
  filter_upwards [hframe,
    continuous_subtype_val.continuousAt (R.domain.isOpen.mem_nhds hqU)] with r hr hrU
  rw [hr, coordinateMap_frameMap E.bundle R r.val hrU w]

/-- The actual inclusion derivative converts the existing ambient zero-extension
coefficient derivative into the coefficient derivative on the original
complement. Only the original pointwise differentiability law is needed. -/
theorem actualBoundaryComplementCoefficient_derivative:
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ (s : ASDConfiguration.Section E) (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB)
    (hs : MDifferentiableAt (𝓡 4) IF
      (fun r => (⟨r, s r⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q),
    mvfderiv (𝓡 4)
          (coefficientSection E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
            (actualComplementZeroExtension G E s)) q.val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) =
        mvfderiv (𝓡 4)
          (fun r : Complement G => coordinateMap E.bundle
            (NativeActualParallelBoundaryReduction.sectionData G E) r.val (s r)) q v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro s q hq hs v
  let R := NativeActualParallelBoundaryReduction.sectionData G E
  have hqU : q.val ∈ R.domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure hq)).1
  have hz := NativeOpenSectionExtension.zeroExtension_mdifferentiableAt
    E.bundle G.complementOpen s q hs
  have hc := coefficientSection_mdifferentiableAt E.bundle R
    (actualComplementZeroExtension G E s) hqU hz
  have hi : MDifferentiable (𝓡 4) (𝓡 4)
      (Subtype.val : Complement G → Ambient d) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiable (by simp)
  have he : coefficientSection E.bundle R (actualComplementZeroExtension G E s) ∘
      (Subtype.val : Complement G → Ambient d) =
      (fun r : Complement G => coordinateMap E.bundle R r.val (s r)) := by
    funext r
    simp only [Function.comp_apply, coefficientSection, actualComplementZeroExtension_apply]
  have hd := congrArg (fun f : Complement G → SU2Model => mvfderiv (𝓡 4) f q v) he
  rw [mvfderiv_comp q hc (hi q)] at hd
  exact hd

/-- The SAME actual fundamental coefficient in R_B: both literal end terms
plus the original MINUS omega eta term. This merely packages the existing
pointwise expression as an operator on the original SU2 model. -/
def actualBoundaryReferenceFundamentalCoefficient:
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ (omega : ℝ) (q : Complement G)
    (v : TangentSpace (𝓡 4) q),
    SU2Model →L[ℝ] SU2Model := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro omega q v
  exact (∑ side : Bool, actualEndCorrectionCutoff G E side q.val •
    actualMatrixAction
      (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q.val) •
        actualAmbientEndMatrix G E nu ell B hB omega side q.val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v))) +
    actualMatrixAction ((-omega * actualBoundaryCutoffAngularForm G E nu ell B hB q v) •
      KnotHolonomy.Analysis.SU2AngularConnection.H)

/-- Actual native C in R_B coordinates on the original complement. No
coordinate law or global extension is assumed. -/
theorem actualBoundaryNativeReference_complement_coordinate:
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ (omega : ℝ)
    (s : ASDConfiguration.Section E) (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB)
    (hs : MDifferentiableAt (𝓡 4) IF
      (fun r => (⟨r, s r⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q),
    coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
          (actualBoundaryNativeReference G E nu ell B hB omega s q v) =
        mvfderiv (𝓡 4)
          (fun r : Complement G => coordinateMap E.bundle
            (NativeActualParallelBoundaryReduction.sectionData G E) r.val (s r)) q v +
        actualBoundaryReferenceFundamentalCoefficient G E nu ell B hB omega q v
          (coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
            q.val (s q)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro omega s q hq hs v
  rw [actualBoundaryNativeReference_coordinate G E nu ell B hB omega s q hq v,
    actualBoundaryComplementCoefficient_derivative G E nu ell B hB s q hq hs v]
  simp only [actualBoundaryReferenceFundamentalCoefficient, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, add_assoc]

/-- Actual global test sections satisfy the native frame equation at every
original point and tangent. Their coordinate germ is literally constant. -/
theorem actualBoundaryRelativeFrame_global_native_test:
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ (omega : ℝ) (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB)
    (w : SU2Model),
    ∃ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s ∧
          (∀ᶠ (r : Complement G) in 𝓝 q, s r =
            frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) r.val w) ∧
          (∀ v : TangentSpace (𝓡 4) q,
            coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
              (actualBoundaryNativeReference G E nu ell B hB omega s q v) =
            actualBoundaryReferenceFundamentalCoefficient G E nu ell B hB omega q v w) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : LocallyCompactSpace (Complement G) := ChartedSpace.locallyCompactSpace (Model 4) _
  intro omega q hq w
  obtain ⟨s, hs, hf, hc⟩ := actualBoundaryRelativeFrame_global_test
    G E nu ell B hB q hq w
  refine ⟨s, hs, hf, ?_⟩
  intro v
  rw [actualBoundaryNativeReference_complement_coordinate G E nu ell B hB omega s q hq
    ((hs.contMDiffAt (x := q)).mdifferentiableAt (by simp)) v,
    NativeActualUnitaryConnectionCompatibility.actual_mvfderiv_congr hc]
  simp only [mvfderiv_const, ContinuousLinearMap.zero_apply, zero_add, hc.self_of_nhds]

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryRelativeFrameTests
end
end ActualNativeCoverExactBody01

section ActualNativeCoverExactBody02

/-!
The actual native Adjoint derivative of the SAME C in the SAME R_B frame.
The original AdjointModel and its normalized Frobenius norm are retained.
Actual global smooth frame test sections supply the original native
commutator law at every original q and every model vector. The complement
coefficient derivative is the actual derivative, not an assumed chart law.

The original inclusion into real operators is used only to express the
literal commutator. Derivatives are taken in the original AdjointModel.
The existing finite-dimensional retraction is only a regularity detector;
it does not replace the norm, topology, section or final pointwise action.
Full covering gauge/axis extension, Raw and weighted transport remain separate.
This source is UNEXECUTED until its actual complete SOURCE receipt exists.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryAdjointFrame
open NativeActualBoundaryNormalReference NativeActualComplementSectionExtension
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection NativeActualEndAdjointGeometry
open NativeActualEndConjugationTransitions NativeActualReferenceInducedConnections
open NativeActualBoundaryRelativeFrameTests NativeActualUnitaryConnectionCompatibility


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryNativeAdjointCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
local notation "Adj" => ASDAdjoint.AdjointModel
local notation "ROp" => (SU2Model →L[ℝ] SU2Model)


/-- Literal unitary conjugation in the already selected R_B frame. The
totalization is zero away from that frame's original open domain. -/
def actualBoundaryRelativeAdjointCoordinates :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (q : Complement G),
    ASDAdjoint.Fiber E q →L[ℝ] Adj := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro q
  letI : FiniteDimensional ℂ (E.AmbientFiber q.val) :=
    ASDAdjoint.fiberFiniteDimensional E q
  letI : CompleteSpace (E.AmbientFiber q.val) :=
    ASDAdjoint.fiberCompleteSpace E q
  classical
  let R := NativeActualParallelBoundaryReduction.sectionData G E
  exact if hq : q.val ∈ R.domain then
    let c := actualAdjointConjugation (coordinates E.bundle R ⟨q.val, hq⟩)
    c.toContinuousLinearEquiv.toContinuousLinearMap
  else 0

theorem actualBoundaryRelativeAdjointCoordinates_apply :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (q : Complement G)
    (hq : q.val ∈ (NativeActualParallelBoundaryReduction.sectionData G E).domain)
    (T : ASDAdjoint.Fiber E q) (w : SU2Model),
    ASDAdjoint.AdjointFiber.toEnd SU2Model
          (actualBoundaryRelativeAdjointCoordinates G E q T) w =
        coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
          (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) T
            (frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val w)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro q hq T w
  simp only [actualBoundaryRelativeAdjointCoordinates, dif_pos hq]
  simp only [coordinateMap, frameMap, dif_pos hq]
  rfl

def actualBoundaryRelativeAdjointSection :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (T : ASDAdjoint.Section E) (q : Complement G),
    Adj := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T q
  exact actualBoundaryRelativeAdjointCoordinates G E q (T q)

variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

private theorem complement_coefficient_contMDiffAt :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB),
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
          (fun r : Complement G => coordinateMap E.bundle
            (NativeActualParallelBoundaryReduction.sectionData G E) r.val (s r)) q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro s hs q hq
  let R := NativeActualParallelBoundaryReduction.sectionData G E
  have hqU : q.val ∈ R.domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure hq)).1
  have hz := NativeOpenSectionExtension.zeroExtension_contMDiffOn
    E.bundle G.complementOpen s hs
  have hσ : ContMDiffAt (𝓡 4) IF ∞
      (fun y : Ambient d => (⟨y, actualComplementZeroExtension G E s y⟩ :
        TotalSpace SU2Model E.AmbientFiber)) q.val :=
    (hz q.val q.property).contMDiffAt (G.complementOpen.isOpen.mem_nhds q.property)
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  have he : q.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun y : Ambient d => (⟨y, actualComplementZeroExtension G E s y⟩ :
      TotalSpace SU2Model E.AmbientFiber))
    (x₀ := q.val) (e.mem_source.mpr he)).mp hσ).2
  have hcoeff : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (coefficientSection E.bundle R (actualComplementZeroExtension G E s)) q.val := by
    apply ((matrix_contMDiffAt E.bundle R e hqU he).clm_apply hc).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact coefficientSection_eq_matrix E.bundle R e (actualComplementZeroExtension G E s) hy
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (Subtype.val : Complement G → Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).contMDiffAt (x := q)
  have hout := hcoeff.comp q hi
  apply hout.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun r => by
    simp only [Function.comp_apply, coefficientSection, actualComplementZeroExtension_apply]
    rfl)

/-- Actual regularity in the ORIGINAL AdjointModel. Every evaluation is
supplied by a global smooth test section having the actual frame germ. -/
theorem actualBoundaryRelativeAdjointSection_contMDiffAt :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB),
    ContMDiffAt (𝓡 4) 𝓘(ℝ, Adj) ∞ (actualBoundaryRelativeAdjointSection G E T) q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T hT q hq
  let R := NativeActualParallelBoundaryReduction.sectionData G E
  have hqU : q.val ∈ R.domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure hq)).1
  have hTsm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun r => (⟨r, T r⟩ : TotalSpace Adj (ASDAdjoint.Fiber E))) := hT
  have hTI := (actualAdjointGeometry G E).inclusion_smooth.comp hTsm
  have hop : ContMDiffAt (𝓡 4) 𝓘(ℝ, ROp) ∞
      (fun r => ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (actualBoundaryRelativeAdjointSection G E T r)) q := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro w
    obtain ⟨s, hs, hgerm, hcoeff⟩ :=
      actualBoundaryRelativeFrame_global_test G E nu ell B hB q hq w
    have hs' : ContMDiff (𝓡 4) IF ∞
        (fun r => (⟨r, s r⟩ : TotalSpace SU2Model E.Fiber)) := hs
    have hprod : ASDConfiguration.SmoothSection E
        (fun r => ASDAdjoint.AdjointFiber.toEnd _ (T r) (s r)) := hTI.clm_bundle_apply hs'
    have hcoeff := complement_coefficient_contMDiffAt G E nu ell B hB _ hprod q hq
    apply hcoeff.congr_of_eventuallyEq
    filter_upwards [hgerm,
      continuous_subtype_val.continuousAt (R.domain.isOpen.mem_nhds hqU)] with r hr hrU
    change ASDAdjoint.AdjointFiber.toEnd SU2Model
      (actualBoundaryRelativeAdjointCoordinates G E r (T r)) w = _
    rw [actualBoundaryRelativeAdjointCoordinates_apply G E r hrU (T r) w, hr]
  have hret := actualAdjointModelRetraction.contDiff.contDiffAt.contMDiffAt.comp q hop
  apply hret.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun r =>
    (actualAdjointModelRetraction_inclusion (actualBoundaryRelativeAdjointSection G E T r)).symm)

private theorem adjoint_model_evaluation_derivative :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    ∀ (f : Complement G → Adj) (q : Complement G)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Adj) f q)
    (v : TangentSpace (𝓡 4) q) (w : SU2Model),
    mvfderiv (𝓡 4) (fun r => ASDAdjoint.AdjointFiber.toEnd SU2Model (f r) w) q v =
        ASDAdjoint.AdjointFiber.toEnd SU2Model (mvfderiv (𝓡 4) f q v) w := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  intro f q hf v w
  let L : Adj →L[ℝ] SU2Model :=
    (ContinuousLinearMap.apply ℝ SU2Model w).comp
      (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model)
  have hd := mvfderiv_comp q L.differentiableAt.mdifferentiableAt hf
  rw [mvfderiv_eq_fderiv, L.fderiv] at hd
  exact congrArg (fun A => A v) hd

variable (hnu : nu ≠ 0) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))

/-- The SAME native adjoint derivative has the literal original d + [A,-]
law in R_B, for every globally smooth original T and every q/v/w. -/
theorem actualBoundaryNativeAdjoint_relative_coordinate_apply :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB)
    (v : TangentSpace (𝓡 4) q) (w : SU2Model),
    ASDAdjoint.AdjointFiber.toEnd SU2Model
          (actualBoundaryRelativeAdjointCoordinates G E q
            ((actualNativeAdjointConnection G E nu ell B hB hnu omega hcompat).val T q v)) w =
        ASDAdjoint.AdjointFiber.toEnd SU2Model
          (mvfderiv (𝓡 4) (actualBoundaryRelativeAdjointSection G E T) q v) w +
          actualBoundaryReferenceFundamentalCoefficient G E nu ell B hB omega q v
            (ASDAdjoint.AdjointFiber.toEnd SU2Model (actualBoundaryRelativeAdjointSection G E T q) w) -
          ASDAdjoint.AdjointFiber.toEnd SU2Model (actualBoundaryRelativeAdjointSection G E T q)
            (actualBoundaryReferenceFundamentalCoefficient G E nu ell B hB omega q v w) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T hT q hq v w
  let R := NativeActualParallelBoundaryReduction.sectionData G E
  have hqU : q.val ∈ R.domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure hq)).1
  obtain ⟨s, hs, hgerm, hCs⟩ :=
    actualBoundaryRelativeFrame_global_native_test G E nu ell B hB omega q hq w
  have hTsm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun r => (⟨r, T r⟩ : TotalSpace Adj (ASDAdjoint.Fiber E))) := hT
  have hTI := (actualAdjointGeometry G E).inclusion_smooth.comp hTsm
  have hs' : ContMDiff (𝓡 4) IF ∞
      (fun r => (⟨r, s r⟩ : TotalSpace SU2Model E.Fiber)) := hs
  have hprod : ASDConfiguration.SmoothSection E
      (fun r => ASDAdjoint.AdjointFiber.toEnd _ (T r) (s r)) := hTI.clm_bundle_apply hs'
  have heval :
      (fun r : Complement G => coordinateMap E.bundle R r.val
        (ASDAdjoint.AdjointFiber.toEnd _ (T r) (s r))) =ᶠ[𝓝 q]
      (fun r : Complement G => ASDAdjoint.AdjointFiber.toEnd SU2Model
        (actualBoundaryRelativeAdjointSection G E T r) w) := by
    filter_upwards [hgerm,
      continuous_subtype_val.continuousAt (R.domain.isOpen.mem_nhds hqU)] with r hr hrU
    rw [hr]
    exact (actualBoundaryRelativeAdjointCoordinates_apply G E r hrU (T r) w).symm
  have hder : mvfderiv (𝓡 4)
      (fun r : Complement G => coordinateMap E.bundle R r.val
        (ASDAdjoint.AdjointFiber.toEnd _ (T r) (s r))) q v =
      ASDAdjoint.AdjointFiber.toEnd SU2Model
        (mvfderiv (𝓡 4) (actualBoundaryRelativeAdjointSection G E T) q v) w := by
    letI : LocallyCompactSpace (Complement G) :=
      ChartedSpace.locallyCompactSpace (Model 4) _
    rw [actual_mvfderiv_congr heval]
    have hsection := actualBoundaryRelativeAdjointSection_contMDiffAt G E nu ell B hB T hT q hq
    exact adjoint_model_evaluation_derivative G _ q
      (hsection.mdifferentiableAt (by simp)) v w
  have heval0 :
      coordinateMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
        (ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q)) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model
        (actualBoundaryRelativeAdjointSection G E T q) w :=
    heval.self_of_nhds
  have hTcs : coordinateMap E.bundle R q.val
      (ASDAdjoint.AdjointFiber.toEnd _ (T q)
        (actualBoundaryNativeReference G E nu ell B hB omega s q v)) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (actualBoundaryRelativeAdjointSection G E T q)
        (actualBoundaryReferenceFundamentalCoefficient G E nu ell B hB omega q v w) := by
    have hh := actualBoundaryRelativeAdjointCoordinates_apply G E q hqU (T q)
      (coordinateMap E.bundle R q.val
        (actualBoundaryNativeReference G E nu ell B hB omega s q v))
    rw [frameMap_coordinateMap E.bundle R q.val hqU, hCs v] at hh
    exact hh.symm
  have hD := (actualNativeAdjointConnection G E nu ell B hB hnu omega hcompat).property.2
    T s hT hs q v
  have hcD := congrArg (coordinateMap E.bundle R q.val) hD
  change coordinateMap E.bundle R q.val
      (ASDAdjoint.AdjointFiber.toEnd _
        ((actualNativeAdjointConnection G E nu ell B hB hnu omega hcompat).val T q v) (s q)) =
    coordinateMap E.bundle R q.val
      (actualBoundaryNativeReference G E nu ell B hB omega
          (fun r => ASDAdjoint.AdjointFiber.toEnd _ (T r) (s r)) q v -
        ASDAdjoint.AdjointFiber.toEnd _ (T q)
          (actualBoundaryNativeReference G E nu ell B hB omega s q v)) at hcD
  rw [map_sub,
    actualBoundaryNativeReference_complement_coordinate G E nu ell B hB omega _ q hq
      ((hprod.contMDiffAt (x := q)).mdifferentiableAt (by simp)) v,
    hder, heval0, hTcs, hgerm.self_of_nhds] at hcD
  exact (actualBoundaryRelativeAdjointCoordinates_apply G E q hqU
    ((actualNativeAdjointConnection G E nu ell B hB hnu omega hcompat).val T q v) w).trans hcD

/-- Faithful operator equality expressing the original Adjoint-model chart
law. The derivative remains in the original AdjointModel, with its original
half-trace norm; the real inclusion changes neither object nor derivative. -/
theorem actualBoundaryNativeAdjoint_relative_coordinate :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB)
    (v : TangentSpace (𝓡 4) q),
    ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
          (actualBoundaryRelativeAdjointCoordinates G E q
            ((actualNativeAdjointConnection G E nu ell B hB hnu omega hcompat).val T q v)) =
          ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
            (mvfderiv (𝓡 4) (actualBoundaryRelativeAdjointSection G E T) q v) +
          (actualBoundaryReferenceFundamentalCoefficient G E nu ell B hB omega q v).comp
            (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
              (actualBoundaryRelativeAdjointSection G E T q)) -
          (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
            (actualBoundaryRelativeAdjointSection G E T q)).comp
              (actualBoundaryReferenceFundamentalCoefficient G E nu ell B hB omega q v) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T hT q hq v
  apply ContinuousLinearMap.ext
  intro w
  exact actualBoundaryNativeAdjoint_relative_coordinate_apply
    G E nu ell B hB hnu omega hcompat T hT q hq v w

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryNativeAdjointCoordinates
end
end ActualNativeCoverExactBody02

section ActualNativeCoverExactBody03

/-!
The literal matrix-valued tangent form of the SAME reference C in the SAME
relative frame R_B. Both actual end corrections and the original MINUS
omega eta H term are retained on the original full complement. Its action
is exactly the already constructed fundamental coefficient, and its su(2)
range is supplied for every original point and tangent from the actual end
matrices. No coordinate law, smoothness, gauge extension or analytic output
is added as an assumption.

This supplies the actual coefficient and range input of the existing native
gauge covariance theorem. The full-cover axis extension, native-coordinate
identification, GeometryConditions and weighted analytic transport remain
separate. No SOURCE or strict qualification is claimed before execution.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualEndCorrectionCutoff
open NativeActualBoundaryAmbientEndMatrix NativeActualFundamentalMatrixAction
open KnotHolonomy.ContractRevision20261027.NativeActualBoundaryRelativeFrameTests


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryReferenceMatrix

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The original R_B coefficient as an actual tangent-dependent Matrix2 form.
The actual inclusion differential occurs in both end terms. -/
def actualBoundaryReferenceMatrix (omega : ℝ) :
    letI := G.ambientCharts
    TangentMatrixForm (𝓡 4) (M := Complement G) := by
  letI := G.ambientCharts
  intro q
  let di := mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q
  exact (∑ side : Bool, actualEndCorrectionCutoff G E side q.val •
    (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q.val) •
      (actualAmbientEndMatrix G E nu ell B hB omega side q.val).comp di)) +
    (-omega) • (actualBoundaryCutoffAngularForm G E nu ell B hB q).smulRight H

/-- Exact pointwise formula, with both original ends and the MINUS residue. -/
theorem actualBoundaryReferenceMatrix_apply (omega : ℝ) (q : Complement G) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualBoundaryReferenceMatrix G E nu ell B hB omega q v =
        (∑ side : Bool, actualEndCorrectionCutoff G E side q.val •
          (actualEndCorrectionTimeCutoff (actualSeamRealTime G side q.val) •
            actualAmbientEndMatrix G E nu ell B hB omega side q.val
              (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v))) +
        (-omega * actualBoundaryCutoffAngularForm G E nu ell B hB q v) • H := by
  letI := G.ambientCharts
  intro v
  simp only [actualBoundaryReferenceMatrix, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_smul]

/-- The actual form has su(2) values on the entire original complement.
No trace, skew, range or gauge input is assumed. -/
theorem actualBoundaryReferenceMatrix_su2 (omega : ℝ) (q : Complement G) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualBoundaryReferenceMatrix G E nu ell B hB omega q v ∈ su2 := by
  letI := G.ambientCharts
  intro v
  rw [actualBoundaryReferenceMatrix_apply]
  apply su2.add_mem
  · apply su2.sum_mem
    intro side _
    exact su2.smul_mem _ (su2.smul_mem _
      (actualAmbientEndMatrix_su2 G E nu ell B hB omega side q.val _))
  · exact su2.smul_mem _ H_mem_su2

/-- The literal defining matrix action recovers exactly the already constructed
fundamental coefficient K(q,v), with no frame or sign substitution. -/
theorem actualBoundaryReferenceMatrix_action (omega : ℝ) (q : Complement G) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualMatrixAction (actualBoundaryReferenceMatrix G E nu ell B hB omega q v) =
        actualBoundaryReferenceFundamentalCoefficient G E nu ell B hB omega q v := by
  letI := G.ambientCharts
  intro v
  rw [actualBoundaryReferenceMatrix_apply]
  simp only [map_add, map_sum, map_smul, actualBoundaryReferenceFundamentalCoefficient]

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryReferenceMatrix
end
end ActualNativeCoverExactBody03

section ActualNativeCoverExactBody04

/-!
Literal matrix and Hilbert native coordinates of the SAME actual C and D.
The physical AdjointModel keeps its original normalized half-trace norm.
The already constructed actual model identification fixes every matrix entry.
Its original Hilbert realization is used without a new normalization.

Every section regularity and su(2)-range premise of the original native API
is supplied from actual coordinate6 and reference matrix4. All original
q in N_B, tangent vectors and global smooth T are retained. The connection
has the original PLUS commutator d+[M_C,-]; M_C retains both end terms and
the MINUS omega eta residue. No chart-law or regularity premise is added.

Full-cover axis extension, CoverConnectionCondition, GeometryConditions and
weighted analytic transport remain separate. This source is UNEXECUTED
until its actual whole SOURCE receipt exists.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryNormalReference
open NativeActualFundamentalMatrixAction NativeActualAdjointModelIdentification
open KnotHolonomy.ContractRevision20261027
open NativeActualEndAdjointGeometry NativeActualReferenceInducedConnections
open NativeActualBoundaryRelativeFrameTests NativeActualBoundaryReferenceMatrix
open NativeActualBoundaryNativeAdjointCoordinates


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryNativeModelCoordinates

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
local notation "Adj" => ASDAdjoint.AdjointModel
local notation "ROp" => (SU2Model →L[ℝ] SU2Model)

private theorem matrixAction_frobenius (A : FrobeniusEnd SU2Model) :
    actualMatrixAction (actualFrobeniusModelMatrix A) =
      (FrobeniusEnd.toEnd SU2Model A).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro w
  apply PiLp.ext
  intro i
  change (∑ j : Fin 2, actualFrobeniusModelMatrix A i j * w j) =
    FrobeniusEnd.toEnd SU2Model A w i
  have h := LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (FrobeniusEnd.toEnd SU2Model A).toLinearMap w
  exact congrFun h i

private theorem matrixAction_model (A : Adj) :
    actualMatrixAction (modelMatrix A) = AdjointFiber.realEndInclusion SU2Model A := by
  have h := matrixAction_frobenius A.val
  have hm : actualFrobeniusModelMatrix A.val = modelMatrix A :=
    actualAdjointModelMatrix_apply A
  rw [hm] at h
  exact h

private theorem matrixAction_mul (M N : Matrix2) :
    actualMatrixAction (M * N) = (actualMatrixAction M).comp (actualMatrixAction N) := by
  apply ContinuousLinearMap.ext
  intro w
  apply PiLp.ext
  intro i
  change ((M * N) *ᵥ (fun j => w j)) i = (M *ᵥ (N *ᵥ (fun j => w j))) i
  exact congrFun (Matrix.mulVec_mulVec (fun j => w j) M N).symm i

private theorem matrixAction_injective : Function.Injective actualMatrixAction := by
  intro M N h
  ext i j
  have hv := congrArg (fun L : ROp => L (EuclideanSpace.basisFun (Fin 2) ℂ j) i) h
  change (∑ k : Fin 2, M i k * (EuclideanSpace.basisFun (Fin 2) ℂ j) k) =
    (∑ k : Fin 2, N i k * (EuclideanSpace.basisFun (Fin 2) ℂ j) k) at hv
  simpa only [EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hv

/-- A bounded comparison map; the original point norm is unchanged. -/
private def modelMatrixCLM : Adj →L[ℝ] Matrix2 :=
  SU2Coordinates.inclusion.comp
    actualAdjointModelMatrix.toContinuousLinearEquiv.toContinuousLinearMap

private theorem modelMatrixCLM_apply (A : Adj) : modelMatrixCLM A = modelMatrix A :=
  actualAdjointModelMatrix_apply A

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The same actual R_B adjoint section in literal su(2) matrices. -/
def actualBoundaryRelativeMatrixSection :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ASDAdjoint.Section E → Complement G → su2 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T q
  exact actualAdjointModelMatrix (actualBoundaryRelativeAdjointSection G E T q)

/-- Actual smoothness supplied by the original physical section and fixed model map. -/
theorem actualBoundaryRelativeMatrixSection_contMDiffAt :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB),
    ContMDiffAt (𝓡 4) 𝓘(ℝ, su2) ∞ (actualBoundaryRelativeMatrixSection G E T) q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T hT q hq
  have hs := actualBoundaryRelativeAdjointSection_contMDiffAt G E nu ell B hB T hT q hq
  let L : Adj ≃L[ℝ] su2 := actualAdjointModelMatrix.toContinuousLinearEquiv
  have hL : ContMDiff 𝓘(ℝ, Adj) 𝓘(ℝ, su2) ∞ L := L.contDiff.contMDiff
  exact hL.contMDiffAt.comp q hs

variable (hnu : nu ≠ 0) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))

/-- Exact native matrix connection for the same C; the full-range proof is supplied. -/
theorem actualBoundaryNativeAdjoint_matrix_coordinate :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB)
    (v : TangentSpace (𝓡 4) q),
    actualAdjointModelMatrix
        (actualBoundaryRelativeAdjointCoordinates G E q
          ((actualNativeAdjointConnection G E nu ell B hB hnu omega hcompat).val T q v)) =
      nativeAdjointConnection (𝓡 4)
        (actualBoundaryReferenceMatrix G E nu ell B hB omega)
        (fun r u => actualBoundaryReferenceMatrix_su2 G E nu ell B hB omega r u)
        (actualBoundaryRelativeMatrixSection G E T) q v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T hT q hq v
  have hs := actualBoundaryRelativeAdjointSection_contMDiffAt G E nu ell B hB T hT q hq
  have hmatrix := actualBoundaryRelativeMatrixSection_contMDiffAt G E nu ell B hB T hT q hq
  have hd := clm_mvfderiv_comp (𝓡 4) modelMatrixCLM (hs.mdifferentiableAt (by simp))
  have hdv := congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] Matrix2 => L v) hd
  have hder :
      mvfderiv (𝓡 4) (fun r : Complement G =>
        (actualBoundaryRelativeMatrixSection G E T r : Matrix2)) q v =
      modelMatrix (mvfderiv (𝓡 4) (actualBoundaryRelativeAdjointSection G E T) q v) := by
    calc
      _ = modelMatrixCLM
          (mvfderiv (𝓡 4) (actualBoundaryRelativeAdjointSection G E T) q v) := hdv
      _ = _ := modelMatrixCLM_apply _
  have hcoord :
      modelMatrix (actualBoundaryRelativeAdjointCoordinates G E q
        ((actualNativeAdjointConnection G E nu ell B hB hnu omega hcompat).val T q v)) =
      modelMatrix (mvfderiv (𝓡 4) (actualBoundaryRelativeAdjointSection G E T) q v) +
        (actualBoundaryReferenceMatrix G E nu ell B hB omega q v *
            modelMatrix (actualBoundaryRelativeAdjointSection G E T q) -
          modelMatrix (actualBoundaryRelativeAdjointSection G E T q) *
            actualBoundaryReferenceMatrix G E nu ell B hB omega q v) := by
    apply matrixAction_injective
    have h := actualBoundaryNativeAdjoint_relative_coordinate
      G E nu ell B hB hnu omega hcompat T hT q hq v
    simpa only [map_add, map_sub, matrixAction_model, matrixAction_mul,
      actualBoundaryReferenceMatrix_action, add_sub_assoc] using h
  have hval : (actualBoundaryRelativeMatrixSection G E T q : Matrix2) =
      modelMatrix (actualBoundaryRelativeAdjointSection G E T q) :=
    actualAdjointModelMatrix_apply _
  have hn := nativeAdjointConnection_matrix_apply (𝓡 4)
    (actualBoundaryReferenceMatrix G E nu ell B hB omega)
    (fun r u => actualBoundaryReferenceMatrix_su2 G E nu ell B hB omega r u)
    (actualBoundaryRelativeMatrixSection G E T) q v
    (hmatrix.mdifferentiableAt (by simp))
  rw [hder, hval] at hn
  apply Subtype.ext
  exact (actualAdjointModelMatrix_apply _).trans (hcoord.trans hn.symm)

/-- The same original section in the already fixed normalized Hilbert model. -/
def actualBoundaryRelativeHilbertSection :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ASDAdjoint.Section E → Complement G → SU2HilbertTrace.HilbertSU2 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T q
  exact actualAdjointModelCoordinates (actualBoundaryRelativeAdjointSection G E T q)

/-- Actual local Hilbert smoothness, without an additional section premise. -/
theorem actualBoundaryRelativeHilbertSection_contMDiffAt :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB),
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2HilbertTrace.HilbertSU2) ∞
      (actualBoundaryRelativeHilbertSection G E T) q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T hT q hq
  have hs := actualBoundaryRelativeAdjointSection_contMDiffAt G E nu ell B hB T hT q hq
  let L : Adj ≃L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    actualAdjointModelCoordinates.toContinuousLinearEquiv
  have hL : ContMDiff 𝓘(ℝ, Adj) 𝓘(ℝ, SU2HilbertTrace.HilbertSU2) ∞ L :=
    L.contDiff.contMDiff
  exact hL.contMDiffAt.comp q hs

/-- The original Hilbert native derivative is exactly the same physical D in the same R_B frame. -/
theorem actualBoundaryNativeAdjoint_hilbert_coordinate :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (q : Complement G)
    (hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB)
    (v : TangentSpace (𝓡 4) q),
    actualAdjointModelCoordinates
        (actualBoundaryRelativeAdjointCoordinates G E q
          ((actualNativeAdjointConnection G E nu ell B hB hnu omega hcompat).val T q v)) =
      hilbertNativeAdjointConnection (𝓡 4)
        (actualBoundaryReferenceMatrix G E nu ell B hB omega)
        (fun r u => actualBoundaryReferenceMatrix_su2 G E nu ell B hB omega r u)
        (actualBoundaryRelativeHilbertSection G E T) q v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro T hT q hq v
  have hmatrix := actualBoundaryRelativeMatrixSection_contMDiffAt G E nu ell B hB T hT q hq
  have hactual := actualBoundaryNativeAdjoint_matrix_coordinate
    G E nu ell B hB hnu omega hcompat T hT q hq v
  have hh := hilbertNativeAdjointConnection_fromActual (𝓡 4)
    (actualBoundaryReferenceMatrix G E nu ell B hB omega)
    (fun r u => actualBoundaryReferenceMatrix_su2 G E nu ell B hB omega r u)
    (actualBoundaryRelativeMatrixSection G E T) q v
    (hmatrix.mdifferentiableAt (by simp))
  exact (congrArg SU2HilbertTrace.toActual.symm hactual).trans hh.symm

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryNativeModelCoordinates
end
end ActualNativeCoverExactBody04

section ActualNativeCoverExactBody05

/-!
Actual local lifts of the SAME physical C, D and original R_B coordinates.
The qualified whole atlas supplies the whole B-dependent OffAxis source and
its original inverse killing frame. The old actual model identification keeps
its original normalized half-trace inner product. The formulas below identify
that exact localLift with the original Hilbert gaugeIsometry; neither a new
frame nor a new coordinate normalization is chosen.

The smoothness result is on the entire ORIGINAL OFF-AXIS OPEN SET only.
The final formula identifies the actual physical native output, with the
original coverTangent and all global smooth T. The separate derivative-of-lift
pullback calculation, full-axis coefficient extension, CoverConnectionCondition,
GeometryConditions and weighted analytic transport are NOT claimed here.
This candidate is UNEXECUTED and requires actual whole NativeModelCoordinates6
SOURCE success before a SOURCE run may consume it.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryNormalReference
open NativeActualBoundaryNormalCharts NativeActualBoundaryOffAxisFrame
open NativeActualBoundaryKillingFrame NativeActualBoundaryAdjointFrame
open NativeActualBoundaryOrbifoldAlgebra
open NativeActualBoundaryFrameRegularity NativeActualBoundaryOrbifoldCharts
open NativeActualSectionUnitaryFrame NativeActualAdjointModelIdentification
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection
open NativeActualEndAdjointGeometry NativeActualReferenceInducedConnections
open NativeActualBoundaryNativeAdjointCoordinates NativeActualBoundaryReferenceMatrix
open NativeActualBoundaryNativeModelCoordinates
open CompatibleCover SU2HilbertTrace


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryLocalLiftCoordinates

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
local notation "Adj" => ASDAdjoint.AdjointModel

/-- Entries of the already constructed full rank-two diagonal unitary. -/
private theorem diagonal_matrix (c : Circle) :
    actualFrobeniusModelMatrix
        ((actualDiagonalCircleUnitary c).toContinuousLinearEquiv.toContinuousLinearMap :
          FrobeniusEnd SU2Model) = (circleDiagonalHom c : Matrix2) := by
  ext i j
  rw [actualFrobeniusModelMatrix_apply]
  change actualDiagonalCircleUnitary c (EuclideanSpace.basisFun (Fin 2) ℂ j) i = _
  have h := congrArg (fun w : SU2Model => w i)
    (actualDiagonalCircleUnitary_matrix c (EuclideanSpace.basisFun (Fin 2) ℂ j))
  fin_cases j <;>
    simpa [Fin.sum_univ_two, EuclideanSpace.basisFun_apply] using h

private theorem diagonal_inverse_matrix (c : Circle) :
    actualFrobeniusModelMatrix
        ((actualDiagonalCircleUnitary c).symm.toContinuousLinearEquiv.toContinuousLinearMap :
          FrobeniusEnd SU2Model) = ((circleDiagonalHom c)⁻¹ : SU2) := by
  rw [actualDiagonalCircleUnitary_inverse, diagonal_matrix]
  exact congrArg (fun g : SU2 => (g : Matrix2)) (map_inv circleDiagonalHom c)

/-- Literal matrix conjugation, retaining the original Frobenius realization. -/
private theorem diagonal_model_matrix (c : Circle) (A : Adj) :
    modelMatrix (actualAdjointConjugation (actualDiagonalCircleUnitary c) A) =
      (circleDiagonalHom c : Matrix2) * modelMatrix A * ((circleDiagonalHom c)⁻¹ : SU2) := by
  let U := actualDiagonalCircleUnitary c
  have hA : actualFrobeniusModelMatrix A.val = modelMatrix A :=
    actualAdjointModelMatrix_apply A
  have hC : actualFrobeniusModelMatrix (actualAdjointConjugation U A).val =
      modelMatrix (actualAdjointConjugation U A) :=
    actualAdjointModelMatrix_apply _
  have hcomp : actualFrobeniusModelMatrix (actualAdjointConjugation U A).val =
      actualFrobeniusModelMatrix (U.toContinuousLinearEquiv.toContinuousLinearMap :
        FrobeniusEnd SU2Model) * actualFrobeniusModelMatrix A.val *
      actualFrobeniusModelMatrix (U.symm.toContinuousLinearEquiv.toContinuousLinearMap :
        FrobeniusEnd SU2Model) := by
    change actualFrobeniusModelMatrix
      ((U.toContinuousLinearEquiv.toContinuousLinearMap.comp (AdjointFiber.toEnd SU2Model A)).comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap) = _
    rw [actualFrobeniusModelMatrix_comp, actualFrobeniusModelMatrix_comp]
    rfl
  calc
    modelMatrix (actualAdjointConjugation U A) =
        actualFrobeniusModelMatrix (actualAdjointConjugation U A).val := hC.symm
    _ = _ := hcomp
    _ = _ := by rw [diagonal_matrix, hA, diagonal_inverse_matrix]

/-- The original inverse Killing unitary has EXACTLY the original Hilbert
adjoint action. The identity is algebraic at every z; no axis smoothness is asserted. -/
theorem actualKillingAdjoint_modelCoordinates (ell : ℕ) (z : Model 2) (A : Adj) :
    actualAdjointModelCoordinates (actualAdjointConjugation (actualKillingUnitary ell z) A) =
      gaugeIsometry (killingGauge ell z) (actualAdjointModelCoordinates A) := by
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (actualAdjointModelCoordinates
      (actualAdjointConjugation (actualKillingUnitary ell z) A)) =
    toMatrix (gaugeIsometry (killingGauge ell z) (actualAdjointModelCoordinates A))
  rw [actualAdjointModelCoordinates_matrix, gaugeIsometry_apply,
    toMatrix_gaugeLinear, actualAdjointModelCoordinates_matrix]
  exact diagonal_model_matrix (((normalPhase z) ^ ell)⁻¹) A

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The genuine physical fiber map over the WHOLE original OffAxis source,
written in the already constructed R_B coordinates followed by the inverse gauge. -/
theorem actualBoundaryOffAxisAdjointCoordinates_relative :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (s : Surface d)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (T : ASDAdjoint.Fiber E (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)),
    actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s z T =
      actualAdjointConjugation (actualKillingUnitary ell (normalProjection z.val))
        (actualBoundaryRelativeAdjointCoordinates G E
          (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z) T) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro s z T
  let q : Complement G := coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z
  have hq : q.val ∈ (NativeActualParallelBoundaryReduction.sectionData G E).domain :=
    actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB s z
  letI : FiniteDimensional ℂ (E.AmbientFiber q.val) := ASDAdjoint.fiberFiniteDimensional E q
  letI : CompleteSpace (E.AmbientFiber q.val) := ASDAdjoint.fiberCompleteSpace E q
  have hr : actualAdjointConjugation (actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z) T =
      actualBoundaryRelativeAdjointCoordinates G E q T := by
    simp only [actualBoundaryRelativeAdjointCoordinates, dif_pos hq]
    rfl
  calc
    actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s z T =
        actualAdjointConjugation (actualKillingUnitary ell (normalProjection z.val))
          (actualAdjointConjugation (actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z) T) :=
      actualAdjointConjugation_trans _ _ T
    _ = _ := congrArg
      (actualAdjointConjugation (actualKillingUnitary ell (normalProjection z.val))) hr

variable (hnu : 0 < nu) (omega : ℝ) (hcompat : (nu : ℝ) * omega = ell)

/-- The literal original localLift, including its original zero extension,
at every point of its complete off-axis source. -/
theorem actualBoundaryLocalLift_relative :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (s : Surface d) (T : ASDAdjoint.Section E)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s)),
    localLift E (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s) T z.val =
      actualAdjointConjugation (actualKillingUnitary ell (normalProjection z.val))
        (actualBoundaryRelativeAdjointSection G E T
          (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro s T z
  have hl : localLift E (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s) T z.val =
      actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s z
        (T (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)) := by
    classical
    change (if hz : z.val ∈ OffAxisSource (G := G) nu
        (actualBoundaryNormalChart G E nu ell B hB s) then
      actualBoundaryOffAxisAdjointCoordinates G E nu ell B hB s ⟨z.val, hz⟩
        (T (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) ⟨z.val, hz⟩))
      else 0) = _
    simp only [dif_pos z.property]
  exact hl.trans (actualBoundaryOffAxisAdjointCoordinates_relative G E nu ell B hB s z _)

/-- The SAME physical localLift in the original Hilbert realization; the
inverse gauge and multiplication order are literal, not chosen by convention. -/
theorem actualBoundaryLocalLift_hilbert :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (s : Surface d) (T : ASDAdjoint.Section E)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s)),
    actualAdjointModelCoordinates
        (localLift E (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s) T z.val) =
      gaugeIsometry (killingGauge ell (normalProjection z.val))
        (actualBoundaryRelativeHilbertSection G E T
          (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro s T z
  rw [actualBoundaryLocalLift_relative G E nu ell B hB hnu omega hcompat s T z]
  exact actualKillingAdjoint_modelCoordinates ell (normalProjection z.val) _

/-- Every original global smooth section has a genuinely smooth original
localLift on the ENTIRE off-axis open set. No assertion across its axis. -/
theorem actualBoundaryLocalLift_contDiffOn :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (s : Surface d) (T : ASDAdjoint.Section E)
    (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T),
    ContDiffOn ℝ ∞
      (localLift E (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s) T)
      (OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro s T hT
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  let C := actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s
  let g : U → SU2 := fun z => killingGauge ell (normalProjection z.val)
  let σ : U → HilbertSU2 := fun z => actualBoundaryRelativeHilbertSection G E T
    (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
  have hg : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Matrix2) ∞ (fun z : U => (g z : Matrix2)) := by
    intro z
    have hn := actualOffAxisSource_normal_ne_zero G nu
      (actualBoundaryNormalChart G E nu ell B hB s) z
    have ha : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Matrix2) ∞
        (fun w : Model 4 => (killingGauge ell (normalProjection w) : Matrix2)) z.val :=
      ((killingGauge_contDiffAt ell hn).comp z.val normalProjection.contDiff.contDiffAt).contMDiffAt
    exact ha.comp z ((contMDiff_subtype_val (I := 𝓘(ℝ, Model 4)) (U := U) (n := ∞)) z)
  have hσ : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, HilbertSU2) ∞ σ := by
    intro z
    have hp := actualOffAxisCoverPoint_contMDiff G nu
      (actualBoundaryNormalChart G E nu ell B hB s)
    exact (actualBoundaryRelativeHilbertSection_contMDiffAt G E nu ell B hB T hT _
      (actualBoundaryCoverPoint_mem_neighborhood G E nu ell B hB s z)).comp z (hp z)
  have hh := hilbertGauge_contMDiff 𝓘(ℝ, Model 4) g σ hg hσ
  let L : Adj ≃L[ℝ] HilbertSU2 := actualAdjointModelCoordinates.toContinuousLinearEquiv
  have hL : ContMDiff 𝓘(ℝ, HilbertSU2) 𝓘(ℝ, Adj) ∞ L.symm :=
    L.symm.contDiff.contMDiff
  have hout := hL.comp hh
  have he : (fun z : U => L.symm (gaugeIsometry (g z) (σ z))) =
      (fun z : U => localLift E C T z.val) := by
    funext z
    have h := actualBoundaryLocalLift_hilbert G E nu ell B hB hnu omega hcompat s T z
    change actualAdjointModelCoordinates (localLift E C T z.val) = gaugeIsometry (g z) (σ z) at h
    rw [← h]
    exact L.symm_apply_apply _
  change ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Adj) ∞
    (fun z : U => L.symm (gaugeIsometry (g z) (σ z))) at hout
  rw [he] at hout
  intro z hz
  have hat : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Adj) ∞ (localLift E C T) z :=
    (contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz⟩)).mp (hout ⟨z, hz⟩)
  exact hat.contDiffAt.contDiffWithinAt

/-- The actual physical native output in the original covering frame,
with the original coverTangent and every global smooth section. This is the
right-hand side of CoverConnectionCondition, not that completed condition. -/
theorem actualBoundaryOrbifoldNative_hilbert :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (s : Surface d) (T : ASDAdjoint.Section E)
    (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (z : OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (v : Model 4),
    actualAdjointModelCoordinates
        ((actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s).fiberIsometry z
          ((actualNativeAdjointConnection G E nu ell B hB (Nat.ne_of_gt hnu) omega hcompat).val T
            (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
            (coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v))) =
      gaugeIsometry (killingGauge ell (normalProjection z.val))
        (hilbertNativeAdjointConnection (𝓡 4)
          (actualBoundaryReferenceMatrix G E nu ell B hB omega)
          (fun r u => actualBoundaryReferenceMatrix_su2 G E nu ell B hB omega r u)
          (actualBoundaryRelativeHilbertSection G E T)
          (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
          (coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro s T hT z v
  let q : Complement G := coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z
  let w : TangentSpace (𝓡 4) q := coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v
  have hr := actualBoundaryOffAxisAdjointCoordinates_relative G E nu ell B hB s z
    ((actualNativeAdjointConnection G E nu ell B hB (Nat.ne_of_gt hnu) omega hcompat).val T q w)
  have hh := congrArg actualAdjointModelCoordinates hr
  rw [actualKillingAdjoint_modelCoordinates] at hh
  have hd := actualBoundaryNativeAdjoint_hilbert_coordinate G E nu ell B hB (Nat.ne_of_gt hnu) omega hcompat
    T hT q (actualBoundaryCoverPoint_mem_neighborhood G E nu ell B hB s z) w
  exact hh.trans (congrArg (gaugeIsometry (killingGauge ell (normalProjection z.val))) hd)

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryLocalLiftCoordinates
end
end ActualNativeCoverExactBody05

section ActualNativeCoverExactBody06

/-!
The actual tangent bridge on the WHOLE original OffAxis source. The model
vector is sent through the inverse of the actual open-inclusion derivative,
with the canonical NormedSpace.fromTangentSpace map explicitly retained.
The actual coverPoint derivative is then exactly the original coverTangent.
No tangent space is replaced by a model through an unproved identification.

The last theorem applies the actual whole LocalLift6 smoothness supplier to
all original globally smooth sections and compares the actual restricted
manifold derivative with the original fderivWithin. Full CoverConnection,
axis extension and weighted analytic transport are separate obligations.
This new source is UNEXECUTED; existing actual LocalLift002 is a dependency.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryNormalReference
open NativeActualBoundaryNormalCharts NativeActualBoundaryOffAxisFrame
open NativeActualBoundaryKillingFrame NativeActualBoundaryAdjointFrame
open NativeActualBoundaryOrbifoldAlgebra
open NativeActualBoundaryFrameRegularity NativeActualBoundaryOrbifoldCharts
open NativeActualSectionUnitaryFrame NativeActualAdjointModelIdentification
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection
open NativeActualEndAdjointGeometry NativeActualReferenceInducedConnections
open NativeActualBoundaryNativeAdjointCoordinates NativeActualBoundaryReferenceMatrix
open NativeActualBoundaryNativeModelCoordinates
open CompatibleCover SU2HilbertTrace

open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianTangent
open NativeActualBoundaryLocalLiftCoordinates


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverTangent

local notation "I4" => 𝓘(ℝ, Model 4)
local notation "Adj" => ASDAdjoint.AdjointModel
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- A thin projection identity, before specializing to the large actual chart. -/
private theorem coverPoint_val_thin (n : ℕ) (C : AdaptedNormalChart G)
    (z : OffAxisSource (G := G) n C) :
    (coverPoint n C z).val = uniformizingMap G n C z.val := rfl

/-- The genuine open-chart inclusion has invertible derivative. This is the
existing actual chart derivative theorem specialized to the original open set. -/
private theorem offAxisInclusion_isInvertible (s : Surface d)
    (z : actualBoundaryOffAxisDomain G E nu ell B hB s) :
    (mfderiv I4 I4
      (Subtype.val : actualBoundaryOffAxisDomain G E nu ell B hB s → Model 4) z).IsInvertible := by
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  have he : (extChartAt I4 z : U → Model 4) = (Subtype.val : U → Model 4) := rfl
  have hd := mfderiv_extChartAt_self (I := I4) (x := z)
  rw [he] at hd
  rw [hd]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

/-- The original model vector, converted by the genuine inclusion derivative. -/
def actualBoundaryOffAxisVector (s : Surface d)
    (z : actualBoundaryOffAxisDomain G E nu ell B hB s) :
    Model 4 →L[ℝ] TangentSpace I4 z :=
  (mfderiv I4 I4
      (Subtype.val : actualBoundaryOffAxisDomain G E nu ell B hB s → Model 4) z).inverse.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm.toContinuousLinearMap

/-- The vector conversion cancels the actual inclusion derivative. -/
theorem actualBoundaryOffAxisVector_inclusion (s : Surface d)
    (z : actualBoundaryOffAxisDomain G E nu ell B hB s) (v : Model 4) :
    mfderiv I4 I4
      (Subtype.val : actualBoundaryOffAxisDomain G E nu ell B hB s → Model 4) z
      (actualBoundaryOffAxisVector G E nu ell B hB s z v) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v := by
  change (mfderiv I4 I4
      (Subtype.val : actualBoundaryOffAxisDomain G E nu ell B hB s → Model 4) z)
    ((mfderiv I4 I4
      (Subtype.val : actualBoundaryOffAxisDomain G E nu ell B hB s → Model 4) z).inverse
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) = _
  exact (offAxisInclusion_isInvertible G E nu ell B hB s z).self_apply_inverse _

/-- The actual differential of coverPoint is precisely the original
coverTangent, with the original complement inclusion inverse and every v. -/
theorem actualBoundaryCoverTangent_mfderiv (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : actualBoundaryOffAxisDomain G E nu ell B hB s) (v : Model 4),
      mfderiv I4 (𝓡 4)
        (fun w : actualBoundaryOffAxisDomain G E nu ell B hB s =>
          coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) w) z
        (actualBoundaryOffAxisVector G E nu ell B hB s z v) =
      coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z v
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  let C := actualBoundaryNormalChart G E nu ell B hB s
  let f : U → Complement G := fun w => coverPoint nu C w
  let a : TangentSpace I4 z := actualBoundaryOffAxisVector G E nu ell B hB s z v
  have hp : MDifferentiableAt I4 (𝓡 4) f z :=
    (actualOffAxisCoverPoint_contMDiff G nu C z).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : Complement G → Ambient d) (f z) :=
    ((contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞))
      (f z)).mdifferentiableAt (by simp)
  have hu : MDifferentiableAt I4 (𝓡 4) (uniformizingMap G nu C) z.val :=
    (uniformizingMap_contMDiffAt G nu C z.property.1
      (actualOffAxisSource_normal_ne_zero G nu C z)).mdifferentiableAt (by simp)
  have hz : MDifferentiableAt I4 I4 (Subtype.val : U → Model 4) z :=
    ((contMDiff_subtype_val (I := I4) (U := U) (n := ∞)) z).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply z hi hp a
  have hu' := mfderiv_comp_apply z hu hz a
  have he : (Subtype.val : Complement G → Ambient d) ∘ f =
      (uniformizingMap G nu C) ∘ (Subtype.val : U → Model 4) := by
    funext y
    exact coverPoint_val_thin G nu C y
  rw [he] at hc
  have ha : mfderiv I4 I4 (Subtype.val : U → Model 4) z a =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v :=
    actualBoundaryOffAxisVector_inclusion G E nu ell B hB s z v
  have hd : uniformizingDerivative G nu C z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
      mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) (f z)
        (mfderiv I4 (𝓡 4) f z a) := by
    change mfderiv I4 (𝓡 4) (uniformizingMap G nu C) z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = _
    rw [← ha]
    exact hu'.symm.trans hc
  change mfderiv I4 (𝓡 4) f z a =
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) (f z)).inverse
      (uniformizingDerivative G nu C z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v))
  exact ((inclusion_mfderiv_invertible G (f z)).inverse_apply_eq.mpr hd).symm

variable (hnu : 0 < nu) (omega : ℝ) (hcompat : (nu : ℝ) * omega = ell)

/-- The derivative of the actual original localLift on its whole original
open source. All smoothness is supplied by actual LocalLift002, not assumed
for arbitrary local functions or a different section space. -/
theorem actualBoundaryLocalLift_mvfderiv :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (s : Surface d) (T : ASDAdjoint.Section E)
    (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (z : actualBoundaryOffAxisDomain G E nu ell B hB s) (v : Model 4),
      mvfderiv I4
        (fun w : actualBoundaryOffAxisDomain G E nu ell B hB s =>
          localLift E (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s) T w.val)
        z (actualBoundaryOffAxisVector G E nu ell B hB s z v) =
      fderivWithin ℝ
        (localLift E (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s) T)
        (OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s)) z.val v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro s T hT z v
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  let C := actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s
  let L : Model 4 → Adj := localLift E C T
  let a : TangentSpace I4 z := actualBoundaryOffAxisVector G E nu ell B hB s z v
  have hL : ContDiffAt ℝ ∞ L z.val :=
    (actualBoundaryLocalLift_contDiffOn G E nu ell B hB hnu omega hcompat s T hT
      z.val z.property).contDiffAt (U.isOpen.mem_nhds z.property)
  have hi : MDifferentiableAt I4 I4 (Subtype.val : U → Model 4) z :=
    ((contMDiff_subtype_val (I := I4) (U := U) (n := ∞)) z).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply z
    (hL.contMDiffAt.mdifferentiableAt (by simp)) hi a
  calc
    mvfderiv I4 (fun w : U => L w.val) z a =
        mvfderiv I4 L z.val (mfderiv I4 I4 (Subtype.val : U → Model 4) z a) := hc
    _ = fderiv ℝ L z.val v := by
      rw [actualBoundaryOffAxisVector_inclusion, mvfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply]
      have hcancel : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).toContinuousLinearMap
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = v :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).apply_symm_apply v
      exact congrArg (fderiv ℝ L z.val) hcancel
    _ = fderivWithin ℝ L (OffAxisSource (G := G) nu
        (actualBoundaryNormalChart G E nu ell B hB s)) z.val v := by
      have hw : fderivWithin ℝ L (OffAxisSource (G := G) nu
          (actualBoundaryNormalChart G E nu ell B hB s)) z.val = fderiv ℝ L z.val :=
        fderivWithin_of_isOpen
          (actualOffAxisSource_isOpen G nu (actualBoundaryNormalChart G E nu ell B hB s))
          z.property
      exact (congrArg (fun D : Model 4 →L[ℝ] Adj => D v) hw).symm

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryCoverTangent
end
end ActualNativeCoverExactBody06

section ActualNativeCoverExactBody07

/-!
Actual native local-cover law for the SAME C, D, R_B and original localLift.
The form is the actual pullback of the already constructed reference matrix,
followed by the original inverse Killing gauge. Every differentiability premise
of the existing native pullback and Hilbert gauge calculus is supplied by the
same original global smooth section and actual full OffAxis geometry.

No arbitrary local section, gauge regularity, coordinate law, or full-cover
condition is assumed. The final equality holds on the entire original OffAxis
source with the original coverTangent and original fderivWithin. Matching this
actual form to the separate full-axis smooth matrix extension remains OPEN,
as do full GeometryConditions and weighted analytic transport.
This candidate is UNEXECUTED and depends on actual CoverTangent4 SOURCE success.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryNormalReference
open NativeActualBoundaryNormalCharts NativeActualBoundaryOffAxisFrame
open NativeActualBoundaryKillingFrame NativeActualBoundaryAdjointFrame
open NativeActualBoundaryOrbifoldAlgebra
open NativeActualBoundaryFrameRegularity NativeActualBoundaryOrbifoldCharts
open NativeActualSectionUnitaryFrame NativeActualAdjointModelIdentification
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection
open NativeActualEndAdjointGeometry NativeActualReferenceInducedConnections
open NativeActualBoundaryNativeAdjointCoordinates NativeActualBoundaryReferenceMatrix
open NativeActualBoundaryNativeModelCoordinates
open CompatibleCover SU2HilbertTrace

open KnotHolonomy.Dots.Development.ReferenceConnection
open NativeActualBoundaryLocalLiftCoordinates NativeActualBoundaryCoverTangent


namespace KnotHolonomy.ContractRevision20261027.NativeActualBoundaryNativeCoverLaw

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
local notation "I4" => 𝓘(ℝ, Model 4)
local notation "Adj" => ASDAdjoint.AdjointModel
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

private theorem actualGauge_contMDiff (s : Surface d) :
    ContMDiff I4 𝓘(ℝ, Matrix2) ∞
      (fun z : actualBoundaryOffAxisDomain G E nu ell B hB s =>
        (killingGauge ell (normalProjection z.val) : Matrix2)) := by
  intro z
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  have hn := actualOffAxisSource_normal_ne_zero G nu
    (actualBoundaryNormalChart G E nu ell B hB s) z
  have hg : ContMDiffAt I4 𝓘(ℝ, Matrix2) ∞
      (fun y : Model 4 => (killingGauge ell (normalProjection y) : Matrix2)) z.val :=
    ((killingGauge_contDiffAt ell hn).comp z.val normalProjection.contDiff.contDiffAt).contMDiffAt
  exact hg.comp z ((contMDiff_subtype_val (I := I4) (U := U) (n := ∞)) z)

/-- The literal actual reference matrix pulled to the original OffAxis domain
and transformed by the actual inverse Killing gauge. -/
def actualBoundaryOffAxisKilledReference (omega : ℝ) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentMatrixForm I4 (M := actualBoundaryOffAxisDomain G E nu ell B hB s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact manifoldGaugeTransform I4
    (manifoldPullback I4 (𝓡 4) (actualBoundaryReferenceMatrix G E nu ell B hB omega)
      (fun z : actualBoundaryOffAxisDomain G E nu ell B hB s =>
        coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z))
    (fun z => killingGauge ell (normalProjection z.val))

/-- The original actual range condition is supplied at EVERY off-axis tangent. -/
theorem actualBoundaryOffAxisKilledReference_su2 (omega : ℝ) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : actualBoundaryOffAxisDomain G E nu ell B hB s) (u : TangentSpace I4 z),
      actualBoundaryOffAxisKilledReference G E nu ell B hB omega s z u ∈ su2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z u
  apply manifoldGaugeTransform_mem_su2
  · exact manifoldPullback_mem_su2 I4 (𝓡 4)
      (actualBoundaryReferenceMatrix G E nu ell B hB omega)
      (fun w : actualBoundaryOffAxisDomain G E nu ell B hB s =>
        coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) w) z u
      (actualBoundaryReferenceMatrix_su2 G E nu ell B hB omega _)
  · exact (actualGauge_contMDiff G E nu ell B hB s z).mdifferentiableAt (by simp)

/-- Literal coefficient equality with the original physical coverTangent and
ordinary derivative of the same inverse Killing gauge. This is the concrete
interface to the separately constructed full-axis extension. -/
theorem actualBoundaryOffAxisKilledReference_apply (omega : ℝ) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : actualBoundaryOffAxisDomain G E nu ell B hB s) (v : Model 4),
      actualBoundaryOffAxisKilledReference G E nu ell B hB omega s z
        (actualBoundaryOffAxisVector G E nu ell B hB s z v) =
      (killingGauge ell (normalProjection z.val) : Matrix2) *
        actualBoundaryReferenceMatrix G E nu ell B hB omega
          (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
          (coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v) *
        (((killingGauge ell (normalProjection z.val))⁻¹ : SU2) : Matrix2) -
      fderiv ℝ (fun y : Model 4 => (killingGauge ell (normalProjection y) : Matrix2)) z.val v *
        (((killingGauge ell (normalProjection z.val))⁻¹ : SU2) : Matrix2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z v
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  let g₀ : Model 4 → Matrix2 := fun y => (killingGauge ell (normalProjection y) : Matrix2)
  let a : TangentSpace I4 z := actualBoundaryOffAxisVector G E nu ell B hB s z v
  have hn := actualOffAxisSource_normal_ne_zero G nu
    (actualBoundaryNormalChart G E nu ell B hB s) z
  have hg₀ : MDifferentiableAt I4 𝓘(ℝ, Matrix2) g₀ z.val :=
    (((killingGauge_contDiffAt ell hn).comp z.val normalProjection.contDiff.contDiffAt).contMDiffAt).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I4 I4 (Subtype.val : U → Model 4) z :=
    ((contMDiff_subtype_val (I := I4) (U := U) (n := ∞)) z).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply z hg₀ hi a
  have hd : mvfderiv I4 (fun y : U => g₀ y.val) z a = fderiv ℝ g₀ z.val v := by
    calc
      mvfderiv I4 (fun y : U => g₀ y.val) z a =
          mvfderiv I4 g₀ z.val (mfderiv I4 I4 (Subtype.val : U → Model 4) z a) := hc
      _ = fderiv ℝ g₀ z.val v := by
        rw [actualBoundaryOffAxisVector_inclusion, mvfderiv_eq_fderiv,
          ContinuousLinearMap.comp_apply]
        have hcancel : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).toContinuousLinearMap
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = v :=
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).apply_symm_apply v
        exact congrArg (fderiv ℝ g₀ z.val) hcancel
  change g₀ z.val * actualBoundaryReferenceMatrix G E nu ell B hB omega
      (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
      (mfderiv I4 (𝓡 4)
        (fun y : U => coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) y) z a) *
      (((killingGauge ell (normalProjection z.val))⁻¹ : SU2) : Matrix2) -
      mvfderiv I4 (fun y : U => g₀ y.val) z a *
      (((killingGauge ell (normalProjection z.val))⁻¹ : SU2) : Matrix2) = _
  rw [actualBoundaryCoverTangent_mfderiv, hd]

variable (hnu : 0 < nu) (omega : ℝ) (hcompat : (nu : ℝ) * omega = ell)

/-- The actual native local-cover law for every original global smooth T.
The original Hilbert model is an isometry of the same normalized half-trace
fiber; the matrix is the actual same-C pullback and inverse Killing gauge. -/
theorem actualBoundaryNativeCover_hilbert :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
      actualAdjointSmoothBundle G E
    ∀ (s : Surface d) (T : ASDAdjoint.Section E)
    (hT : ASDAdjoint.SmoothSection E (actualAdjointGeometry G E) T)
    (z : actualBoundaryOffAxisDomain G E nu ell B hB s) (v : Model 4),
      actualAdjointModelCoordinates
        (fderivWithin ℝ
          (localLift E (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s) T)
          (OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s)) z.val v) +
      adjoint (⟨actualBoundaryOffAxisKilledReference G E nu ell B hB omega s z
          (actualBoundaryOffAxisVector G E nu ell B hB s z v),
        actualBoundaryOffAxisKilledReference_su2 G E nu ell B hB omega s z _⟩ : su2)
        (actualAdjointModelCoordinates
          (localLift E (actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s) T z.val)) =
      actualAdjointModelCoordinates
        ((actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s).fiberIsometry z
          ((actualNativeAdjointConnection G E nu ell B hB (Nat.ne_of_gt hnu) omega hcompat).val T
            (coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
            (coverTangent nu (actualBoundaryNormalChart G E nu ell B hB s) z v))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Adj (ASDAdjoint.Fiber E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (ASDAdjoint.Fiber E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (ASDAdjoint.Fiber E) (𝓡 4) :=
    actualAdjointSmoothBundle G E
  intro s T hT z v
  let U := actualBoundaryOffAxisDomain G E nu ell B hB s
  let C := actualBoundaryOrbifoldChart G E nu ell B hB hnu omega hcompat s
  let f : U → Complement G := fun y => coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) y
  let g : U → SU2 := fun y => killingGauge ell (normalProjection y.val)
  let A := actualBoundaryReferenceMatrix G E nu ell B hB omega
  let hA : ∀ q u, A q u ∈ su2 := actualBoundaryReferenceMatrix_su2 G E nu ell B hB omega
  let Aₚ := manifoldPullback I4 (𝓡 4) A f
  let hAₚ : ∀ y u, Aₚ y u ∈ su2 :=
    fun y u => manifoldPullback_mem_su2 I4 (𝓡 4) A f y u (hA (f y))
  let σ := actualBoundaryRelativeHilbertSection G E T
  let σₚ : U → HilbertSU2 := fun y => σ (f y)
  let ρ : U → Adj := fun y => localLift E C T y.val
  let a : TangentSpace I4 z := actualBoundaryOffAxisVector G E nu ell B hB s z v
  have hf : MDifferentiableAt I4 (𝓡 4) f z :=
    (actualOffAxisCoverPoint_contMDiff G nu
      (actualBoundaryNormalChart G E nu ell B hB s) z).mdifferentiableAt (by simp)
  have hσ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, HilbertSU2) σ (f z) :=
    (actualBoundaryRelativeHilbertSection_contMDiffAt G E nu ell B hB T hT _
      (actualBoundaryCoverPoint_mem_neighborhood G E nu ell B hB s z)).mdifferentiableAt (by simp)
  have hσₚ : MDifferentiableAt I4 𝓘(ℝ, HilbertSU2) σₚ z := hσ.comp z hf
  have hg : MDifferentiable I4 𝓘(ℝ, Matrix2) (fun y => (g y : Matrix2)) :=
    (actualGauge_contMDiff G E nu ell B hB s).mdifferentiable (by simp)
  have hpull : hilbertNativeAdjointConnection I4 Aₚ hAₚ σₚ z a =
      hilbertNativeAdjointConnection (𝓡 4) A hA σ (f z) (mfderiv I4 (𝓡 4) f z a) := by
    apply toActual.injective
    rw [hilbertNativeAdjointConnection_toActual I4 Aₚ hAₚ σₚ z a hσₚ,
      hilbertNativeAdjointConnection_toActual (𝓡 4) A hA σ (f z)
        (mfderiv I4 (𝓡 4) f z a) hσ]
    exact nativeAdjointConnection_pullback_section I4 (𝓡 4) A hA f
      (fun q => toActual (σ q)) z a hf (toActual.differentiable.comp_mdifferentiableAt hσ)
  have hgc := hilbertNativeAdjointConnection_gauge_covariance I4 Aₚ hAₚ g hg σₚ z a hσₚ
  have he : (fun y : U => gaugeIsometry (g y) (σₚ y)) =
      (fun y : U => actualAdjointModelCoordinates (ρ y)) := by
    funext y
    exact (actualBoundaryLocalLift_hilbert G E nu ell B hB hnu omega hcompat s T y).symm
  have hρ : MDifferentiableAt I4 𝓘(ℝ, Adj) ρ z := by
    have hloc : ContMDiffAt I4 𝓘(ℝ, Adj) ∞ (localLift E C T) z.val :=
      ((actualBoundaryLocalLift_contDiffOn G E nu ell B hB hnu omega hcompat s T hT
        z.val z.property).contDiffAt (U.isOpen.mem_nhds z.property)).contMDiffAt
    exact (hloc.comp z
      ((contMDiff_subtype_val (I := I4) (U := U) (n := ∞)) z)).mdifferentiableAt (by simp)
  have hd := clm_mvfderiv_comp I4
    actualAdjointModelCoordinates.toContinuousLinearEquiv.toContinuousLinearMap hρ
  have hdv := congrArg (fun D : TangentSpace I4 z →L[ℝ] HilbertSU2 => D a) hd
  have hder : mvfderiv I4 (fun y : U => actualAdjointModelCoordinates (ρ y)) z a =
      actualAdjointModelCoordinates
        (fderivWithin ℝ (localLift E C T)
          (OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s)) z.val v) := by
    calc
      mvfderiv I4 (fun y : U => actualAdjointModelCoordinates (ρ y)) z a =
          actualAdjointModelCoordinates (mvfderiv I4 ρ z a) := hdv
      _ = _ := congrArg actualAdjointModelCoordinates
        (actualBoundaryLocalLift_mvfderiv G E nu ell B hB hnu omega hcompat s T hT z v)
  rw [he, hilbertNativeAdjointConnection_apply, hder] at hgc
  rw [hpull, actualBoundaryCoverTangent_mfderiv] at hgc
  have hout := actualBoundaryOrbifoldNative_hilbert G E nu ell B hB hnu omega hcompat s T hT z v
  exact hgc.trans hout.symm

end KnotHolonomy.ContractRevision20261027.NativeActualBoundaryNativeCoverLaw
end
end ActualNativeCoverExactBody07

end
