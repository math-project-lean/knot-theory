import KnotHolonomy.ContractRevision20261031.ActualClosedScalarWeakParallel

/-!
Actual compact scalar-coordinate tests for the original weak parallel
equation. Metric lowering and the original cone density are retained in
the constructed one-form, and are then cancelled by a proved evaluation
identity. This is the required direction toward ordinary weak partials
of the same scalar representative; it does not assume a smooth kernel
representative or replace the connection by an angular model.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarCoordinateTests
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualClosedScalarWeakParallel

/-- Metric dual of the original global coordinate vector, expressed in
the already constructed genuine smooth orthonormal coframe. -/
def coordinateMetricDual (K : Representative) (nu : ℝ) (z0 : Circle)
    (i : Fin 3) (p : Complement K) : TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  ∑ j : Fin 3, patchedConeCoframe K nu z0 p j
    (complementCoordinateFrame K z0 p (Pi.single i 1)) •
      patchedConeCoframe K nu z0 p j

theorem coordinateMetricDual_eq_flat (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (i : Fin 3) (p : Complement K) :
    coordinateMetricDual K nu z0 i p = patchedConeFlat K nu z0 p
      (complementCoordinateFrame K z0 p (Pi.single i 1)) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [coordinateMetricDual, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, patchedConeFlat_apply]
  exact (patchedConeInner_eq_coframe_sum K hnu z0 p _ v).symm

theorem coordinateMetricDual_raised (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (i j : Fin 3) (p : Complement K) :
    coordinateMetricDual K nu z0 i p (nativeConeRaisedCoordinate K nu z0 p j) =
      if i = j then 1 else 0 := by
  rw [coordinateMetricDual_eq_flat K hnu, patchedConeFlat_apply,
    nativeConeRaisedCoordinate, patchedConeInner_symmetric, patchedConeInner_sharp K hnu]
  simp only [nativeCoordinateCovector, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, complementCoordinateFrame_velocity, Pi.single_apply]
  split_ifs <;> simp_all

theorem coordinateMetricDual_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (i : Fin 3) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => coordinateMetricDual K nu z0 i z.proj z.2) := by
  have hb : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 3))
  simp only [coordinateMetricDual, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply contMDiff_finsetSum
  intro j _
  exact (((patchedConeCoframe_contMDiff K hnu z0 j).comp
    (complementCoordinateFrame_contMDiff K z0 (Pi.single i 1))).comp hb).mul
      (patchedConeCoframe_contMDiff K hnu z0 j)

/-- A literal original smooth one-form test, including its density
inverse and metric lowering. -/
def scalarCoordinateOneForm (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (i : Fin 3) (psi : ConeSmoothSection K ℝ) (X : HilbertSU2) :
    ConeSmoothOneForm K HilbertSU2 :=
  ⟨fun p => ((psi p * (nativeConeCoordinateDensity K nu z0 p)⁻¹) •
      coordinateMetricDual K nu z0 i p).smulRight X, by
    apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
    have hb : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => z.proj) :=
      Bundle.contMDiff_proj (TangentSpace (𝓡 3))
    have hp := (contMDiff_trivial_section_iff (𝓡 3) ℝ _).mp psi.contMDiff
    exact (((hp.mul (nativeConeCoordinateDensity_inv_contMDiff K hnu z0)).comp hb).mul
      (coordinateMetricDual_contMDiff K hnu z0 i)).smul contMDiff_const⟩

theorem scalarCoordinateOneForm_weighted_raised
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (i j : Fin 3) (psi : ConeSmoothSection K ℝ) (X : HilbertSU2) (p : Complement K) :
    nativeConeCoordinateDensity K nu z0 p •
      scalarCoordinateOneForm K hnu z0 i psi X p (nativeConeRaisedCoordinate K nu z0 p j) =
        if i = j then psi p • X else 0 := by
  change _ • (((psi p * _) * coordinateMetricDual K nu z0 i p
    (nativeConeRaisedCoordinate K nu z0 p j)) • X) = _
  rw [coordinateMetricDual_raised K hnu]
  split_ifs with hij
  · rw [mul_one, smul_smul]
    congr 1
    field_simp [(nativeConeCoordinateDensity_pos K hnu z0 p).ne']
  · simp only [mul_zero, zero_smul, smul_zero]

/-- Compact support of the scalar test proves admission in the original
compact Hessian core, before any graph closure is taken. -/
def scalarCoordinateCore (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (i : Fin 3) (psi : ConeSmoothSection K ℝ)
    (hpsi : HasCompactSupport (fun p => psi p)) (X : HilbertSU2) :
    nativeCompactSmoothCore K nu z0 := by
  refine ⟨(0, scalarCoordinateOneForm K hnu z0 i psi X), ?_⟩
  apply hpsi.mono
  intro p hp
  contrapose! hp
  simp only [mem_support, not_not] at hp ⊢
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [nativeSmoothCoordinateMap, nativeSmoothFieldMap, nativeFieldCoordinateMap,
      smoothNativeField, fieldCoordinates, fiberCoordinates, scalarCoordinateOneForm, hp]

theorem scalarCoordinateCore_oneForm (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (i : Fin 3) (psi : ConeSmoothSection K ℝ)
    (hpsi : HasCompactSupport (fun p => psi p)) (X : HilbertSU2) :
    (scalarCoordinateCore K hnu z0 i psi hpsi X).val.2 =
      scalarCoordinateOneForm K hnu z0 i psi X := rfl

theorem scalarCoordinateCore_divergence (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (i : Fin 3) (psi : ConeSmoothSection K ℝ) (X : HilbertSU2) (p : Complement K) :
    coneSmoothCoordinateDivergence K hnu z0
      (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (scalarCoordinateOneForm K hnu z0 i psi X) p =
    (nativeConeCoordinateDensity K nu z0 p)⁻¹ •
      (mvfderiv (𝓡 3) psi p (complementCoordinateFrame K z0 p (Pi.single i 1)) • X +
        psi p • adjoint (tangentFormToSU2 (𝓡 3) A hA p
          (complementCoordinateFrame K z0 p (Pi.single i 1))) X) := by
  have he (j : Fin 3) :
      (fun q => nativeConeCoordinateDensity K nu z0 q •
        scalarCoordinateOneForm K hnu z0 i psi X q (nativeConeRaisedCoordinate K nu z0 q j)) =
        fun q => if i = j then psi q • X else 0 := by
    funext q
    exact scalarCoordinateOneForm_weighted_raised K hnu z0 i j psi X q
  have hzero (j : Fin 3) : hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun _ : Complement K => (0 : HilbertSU2)) p
        (complementCoordinateFrame K z0 p (Pi.single j 1)) = 0 := by
    rw [hilbertNativeAdjointConnection_apply, mvfderiv_const]
    simp only [ContinuousLinearMap.zero_apply, map_zero, add_zero]
  rw [coneSmoothCoordinateDivergence_apply]
  simp_rw [he]
  have hsum : (∑ j : Fin 3, hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q => if i = j then psi q • X else 0) p
        (complementCoordinateFrame K z0 p (Pi.single j 1))) =
      hilbertNativeAdjointConnection (𝓡 3) A hA (fun q => psi q • X) p
        (complementCoordinateFrame K z0 p (Pi.single i 1)) := by
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
    · intro j _ hji
      simpa only [if_neg (Ne.symm hji)] using hzero j
    · simp
  let L : ℝ →L[ℝ] HilbertSU2 := (ContinuousLinearMap.id ℝ ℝ).smulRight X
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) psi p :=
    (((contMDiff_trivial_section_iff (𝓡 3) ℝ _).mp psi.contMDiff).mdifferentiable
      (by simp)) p
  have hd : mvfderiv (𝓡 3) (fun q => psi q • X) p
      (complementCoordinateFrame K z0 p (Pi.single i 1)) =
      mvfderiv (𝓡 3) psi p (complementCoordinateFrame K z0 p (Pi.single i 1)) • X :=
    congrArg (fun f => f (complementCoordinateFrame K z0 p (Pi.single i 1)))
      (clm_mvfderiv_comp (𝓡 3) L hs)
  rw [hsum, hilbertNativeAdjointConnection_apply, map_smul, hd]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Original closed scalar kernel, tested against an arbitrary compact
scalar coordinate test and an arbitrary physical real su2 vector. -/
theorem actual_closedKernel_scalar_coordinate_test
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker)
    (i : Fin 3) (psi : ConeSmoothSection (ASDGeometry.endKnot (K := K) side) ℝ)
    (hpsi : HasCompactSupport (fun p => psi p)) (X : HilbertSU2) :
    let L := ASDGeometry.endKnot (K := K) side
    let E := fun p => complementCoordinateFrame L z0 p (Pi.single i 1)
    let f := fun p => (nativeConeCoordinateDensity L (nu : ℝ) z0 p)⁻¹ *
      (mvfderiv (𝓡 3) psi p (E p) * inner ℝ (eta p 0) X +
        psi p * inner ℝ (eta p 0)
          (adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val
            (S.boundary side).property.1 p (E p)) X))
    Integrable f (patchedConeMeasure L (nu : ℝ)) ∧
      (∫ p, f p ∂patchedConeMeasure L (nu : ℝ)) = 0 := by
  have hw := actual_closedKernel_scalar_weak_parallel S hS hAb side z0 eta heta
    (scalarCoordinateCore (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 i psi hpsi X)
  dsimp only at hw ⊢
  have he (p : Complement (ASDGeometry.endKnot (K := K) side)) :=
    scalarCoordinateCore_divergence (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2 i psi X p
  simpa only [scalarCoordinateCore_oneForm, he, real_inner_smul_right, inner_add_right] using hw

#print axioms coordinateMetricDual_raised
#print axioms scalarCoordinateCore_divergence
#print axioms actual_closedKernel_scalar_coordinate_test

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarCoordinateTests
