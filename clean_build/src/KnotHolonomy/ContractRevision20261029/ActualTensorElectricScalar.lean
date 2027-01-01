import KnotHolonomy.ContractRevision20261029.ActualTensorElectricSpatialJet
import KnotHolonomy.ContractRevision20261029.ActualBoundaryScalarTrace
import KnotHolonomy.ContractRevision20261029.ActualBoundaryTraceContraction

/-! The scalar output of the SAME original native Hessian on the electric
slice of the SAME original curvature core. The divergence is not discarded:
its original coordinate density and inverse Gram give exactly the actual
covariant trace in the original patched-cone orthonormal frame. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualTensorElectricScalar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualBoundaryConeMetric ActualBoundaryCoordinateConnection ActualBoundaryRaisedCoordinates
open ActualBoundaryScalarTrace ActualBoundaryTraceContraction
open ActualTensorElectricSlice ActualTensorElectricSpatialJet ActualEndTensorReadout

section Boundary
variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The same smooth one-form, only regarded as a rank-one tensor. -/
def boundaryOneFormTensor (alpha : ConeSmoothOneForm K V) :
    Tensor (n := 3) (V := Bundle.Trivial (Complement K) V) 1 :=
  fun x => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) V (0 : Fin 1) (alpha x)

theorem boundaryOneFormTensor_smooth (alpha : ConeSmoothOneForm K V) :
    SmoothTensor V (boundaryOneFormTensor K alpha) := by
  apply nativeSmoothTensor_of_smoothGlobalContractions V
  intro X hX
  exact (nativeOneFormAppliedSection alpha (X 0) (hX 0)).contMDiff

/-- The original tensor derivative equals the original connection minus
the original Levi-Civita correction, on any genuine smooth fields. -/
theorem boundaryOneFormTensor_covariant_fields
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (alpha : ConeSmoothOneForm K V)
    (X Y : (x : Complement K) → TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) (Complement K))))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 3) (Complement K))))
    (x : Complement K) :
    nativeCovariantTensor V (actualBoundaryConeMetric K hnu) cov
      (boundaryOneFormTensor K alpha) (boundaryOneFormTensor_smooth K alpha) x ![X x,Y x] =
      cov (fun y => alpha y (Y y)) x (X x) -
        alpha x (leviCivitaFormula (actualBoundaryConeMetric K hnu) Y X x) := by
  let Z : Fin 2 → VectorField (n := 3) (M := Complement K) := ![X,Y]
  have hZ (i : Fin 2) : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => (⟨y,Z i y⟩ : TangentBundle (𝓡 3) (Complement K))) x := by
    fin_cases i
    · exact (hX x).mdifferentiableAt (by simp)
    · exact (hY x).mdifferentiableAt (by simp)
  have h := nativeCovariantTensor_on_differentiable_fields V (actualBoundaryConeMetric K hnu)
    cov (boundaryOneFormTensor K alpha) (boundaryOneFormTensor_smooth K alpha) Z x hZ
  rw [nativeCovariantStep_eq_action] at h
  have hhead : (fun j : Fin 2 => Z j x) = ![X x,Y x] := by
    funext j
    fin_cases j <;> rfl
  have hz : Z 0 = X := rfl
  have hs : Z (Fin.succ (0 : Fin 1)) = Y := rfl
  simpa only [hhead,nativeTensorStepAction,Fin.sum_univ_one,boundaryOneFormTensor,
    ContinuousMultilinearMap.ofSubsingleton_apply_apply,Function.update_self,hz,hs] using h

/-- Exact trace formula for the original coordinate divergence. The
metric, density, connection and smooth one-form are all unchanged. -/
theorem boundaryCoordinateDivergence_frame
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (alpha : ConeSmoothOneForm K V) (x : Complement K) :
    coneSmoothCoordinateDivergence K hnu z0 cov hcov alpha x =
      ∑ i : Fin 3,
        (cov (fun y => alpha y (patchedConeFrame K nu z0 y i)) x (patchedConeFrame K nu z0 x i) -
          alpha x (leviCivitaFormula (actualBoundaryConeMetric K hnu)
            (fun y => patchedConeFrame K nu z0 y i) (fun y => patchedConeFrame K nu z0 y i) x)) := by
  let T := nativeCovariantTensor V (actualBoundaryConeMetric K hnu) cov
    (boundaryOneFormTensor K alpha) (boundaryOneFormTensor_smooth K alpha)
  have htrace := actualBoundaryTwoTensor_trace_coordinate K hnu z0 x (T x)
  have hframe (i : Fin 3) := boundaryOneFormTensor_covariant_fields K hnu cov alpha
    (fun y => patchedConeFrame K nu z0 y i) (fun y => patchedConeFrame K nu z0 y i)
    (patchedConeFrame_contMDiff K hnu z0 i) (patchedConeFrame_contMDiff K hnu z0 i) x
  have hcoord (i j : Fin 3) := boundaryOneFormTensor_covariant_fields K hnu cov alpha
    (actualBoundaryCoordinateField K z0 i) (actualBoundaryCoordinateField K z0 j)
    (complementCoordinateFrame_contMDiff K z0 (Pi.single i 1))
    (complementCoordinateFrame_contMDiff K z0 (Pi.single j 1)) x
  change (∑ i : Fin 3, T x ![patchedConeFrame K nu z0 x i,patchedConeFrame K nu z0 x i]) =
    ∑ i : Fin 3, ∑ j : Fin 3, actualBoundaryRaisedGram K nu z0 x i j •
      T x ![actualBoundaryCoordinateField K z0 i x,actualBoundaryCoordinateField K z0 j x] at htrace
  simp only [T,hframe,hcoord] at htrace
  rw [actualBoundaryCoordinateDivergence_LCTrace]
  exact htrace.symm
end Boundary

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
set_option maxHeartbeats 400000 in
/-- The full scalar output of the original Hessian on the SAME electric
slice is the actual sum of spatial electric first-jet components. -/
theorem actualTensorElectric_nativeHessian_scalar
    (T : CovariantTensor S.bundle 2)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      (0,actualTensorElectricSmoothSlice S T hT side p.2)).1 p.1 =
      ∑ i : Fin 3, actualEndTensorComponent S
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        z0 side ![i.succ,0,i.succ] p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  change coneSmoothCoordinateDivergence (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
    (hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2)
    (actualTensorElectricSmoothSlice S T hT side p.2) p.1 = _
  rw [boundaryCoordinateDivergence_frame]
  apply Finset.sum_congr rfl
  intro i _
  exact (actualTensorElectric_spatial_readout S hS T hT z0 side anchor i i p ht).symm

#print axioms boundaryCoordinateDivergence_frame
#print axioms actualTensorElectric_nativeHessian_scalar
end KnotHolonomy.ContractRevision20261029.ActualTensorElectricScalar
end
