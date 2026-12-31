import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMeasureSupport

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCriticalCoreHasItsActualMatrixCancellation

open FloerCriticalContracts FloerGeometricContracts

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The physical pairing separates the original closed span of core zero-jets. -/
private theorem physical_pairing_zero {K : Representative} {n ell : ℕ}
    {hn : (n : ℝ) ≠ 0} {A : FloerPerturbations.SmoothConnection K} {k : ℕ}
    (v : L2Tangent K n ell hn A k)
    (hz : gradientDifferential K n ell hn A k v = 0) :
    (v : H K (n : ℝ)) = 0 := by
  let L : H K (n : ℝ) →L[ℝ] ℝ := innerSL ℝ (v : H K (n : ℝ))
  have hSpan :
      Submodule.span ℝ (range (fun c : Core K n ell hn A k =>
        physicalZeroJet K n ell hn A k (coreToBanach K n ell hn A k c))) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    change L (physicalZeroJet K n ell hn A k (coreToBanach K n ell hn A k c)) = 0
    exact DFunLike.congr_fun hz (coreToBanach K n ell hn A k c)
  have hv : (v : H K (n : ℝ)) ∈ L.ker :=
    (Submodule.topologicalClosure_minimal _ hSpan L.isClosed_ker) v.property
  exact inner_self_eq_zero.mp (show ⟪(v : H K (n : ℝ)), (v : H K (n : ℝ))⟫_ℝ = 0 from hv)

/-- The velocity of the same varying physical cone vector, in one fixed chart. -/
private theorem chart_velocity_frame_continuousOn (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (a : Complement K) (i : Fin 3) :
    ContinuousOn (fun p => chartVelocity K a p (patchedConeFrame K ν 1 p i))
      (extChartAt (𝓡 3) a).source := by
  let chart := extChartAt (𝓡 3) a
  let s : Set (Complement K) := chart.source
  have hOpen : IsOpen s := isOpen_extChartAt_source (I := 𝓡 3) a
  have hc : ContMDiffOn (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞ chart s := by
    simpa only [s, chart, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 3) (x := a) (n := ∞))
  have hT := hc.continuousOn_tangentMapWithin (by simp) hOpen.uniqueMDiffOn
  have hf := (patchedConeFrame_contMDiff K hν 1 i).continuous
  have hSnd : Continuous (fun v : TangentBundle 𝓘(ℝ, ComplementCoordinates) ComplementCoordinates => v.2) :=
    (contMDiff_snd_tangentBundle_modelSpace (I := 𝓘(ℝ, ComplementCoordinates)) (n := ∞)).continuous
  have h := hSnd.comp_continuousOn (hT.comp hf.continuousOn (fun p hp => hp))
  apply h.congr
  intro p hp
  have hDeriv := mfderivWithin_eq_mfderiv (hOpen.uniqueMDiffWithinAt hp)
    (((hc p hp).contMDiffAt (hOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  change chartVelocity K a p (patchedConeFrame K ν 1 p i) =
    (mfderivWithin (𝓡 3) 𝓘(ℝ, ComplementCoordinates) chart s p) (patchedConeFrame K ν 1 p i)
  rw [hDeriv]
  rfl

/-- Continuity of the actual curvature on a pair of the actual cone frame fields. -/
private theorem curvature_frame_continuous (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (A : FloerPerturbations.SmoothConnection K) (i j : Fin 3) :
    Continuous (fun p => complementCurvature K A.val p
      (patchedConeFrame K ν 1 p i) (patchedConeFrame K ν 1 p j)) := by
  rw [continuous_iff_continuousAt]
  intro a
  let φ := extChartAt (𝓡 3) a
  let f := complementChartForm K A.val a
  let u (p : Complement K) := chartVelocity K a p (patchedConeFrame K ν 1 p i)
  let w (p : Complement K) := chartVelocity K a p (patchedConeFrame K ν 1 p j)
  have hφ : ContinuousAt (fun p : Complement K => φ p) a := continuousAt_extChartAt (I := 𝓡 3) a
  have hs : φ.source ∈ 𝓝 a := (isOpen_extChartAt_source (I := 𝓡 3) a).mem_nhds (mem_extChartAt_source a)
  have hF : ContDiffAt ℝ ∞ f (φ a) :=
    complementChartForm_contDiffAt K A.val A.property.2 a (mem_extChartAt_target a)
  have hD := (hF.fderiv_right (m := 0) (by simp)).continuousAt.comp hφ
  have hC := hF.continuousAt.comp hφ
  have hu : ContinuousAt u a := ((chart_velocity_frame_continuousOn K hν a i) a
    (mem_extChartAt_source a)).continuousAt hs
  have hw : ContinuousAt w a := ((chart_velocity_frame_continuousOn K hν a j) a
    (mem_extChartAt_source a)).continuousAt hs
  have hLocal : ContinuousAt (fun p => GaugeGeometry.matrixFormCurvature f (φ p) (u p) (w p)) a := by
    unfold GaugeGeometry.matrixFormCurvature
    exact ((hD.clm_apply hu).clm_apply hw).sub ((hD.clm_apply hw).clm_apply hu) |>.add
      (((hC.clm_apply hu).mul (hC.clm_apply hw)).sub ((hC.clm_apply hw).mul (hC.clm_apply hu)))
  apply hLocal.congr_of_eventuallyEq
  filter_upwards [hs] with p hp
  exact complementCurvature_in_chart K A.val A.property.2 a p hp _ _

private theorem physical_spatial_slot (K : Representative) (ν : ℝ) (U : NativeField K)
    (b : Complement K) (i : Fin 3) :
    fieldCoordinates K ν 1 U b i.succ = (U b).2 (patchedConeFrame K ν 1 b i) := by
  fin_cases i <;> rfl

private theorem curvature_spatial_matrix (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : FloerPerturbations.SmoothConnection K) (k : ℕ) (c : Core K n ell hn A k)
    (b : Complement K) (i : Fin 3) :
    SU2HilbertTrace.toMatrix
        (fieldCoordinates K (n : ℝ) 1 (nativeStarCurvatureField K n ell hn A k c) b i.succ) =
      complementCurvature K (coreConnection A c.val).val b
        (patchedConeFrame K (n : ℝ) 1 b (coneHodgeFirst i))
        (patchedConeFrame K (n : ℝ) 1 b (coneHodgeSecond i)) := by
  rw [physical_spatial_slot]
  simp only [nativeStarCurvatureField, sum_apply,
    ContinuousLinearMap.smulRight_apply, patchedConeCoframe_frame K hn, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, SU2HilbertTrace.toMatrix_symm]

theorem the_original_boundary_critical_core_has_its_actual_matrix_cancellation :
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : FloerPerturbations.SmoothConnection K) (k : ℕ)
    (B : FloerGeometricContracts.BoundaryRealizationData K n ell hn A k)
    (P : FloerCriticalContracts.BoundaryGradientOutput K n ell hn A k B)
    (T : FloerCriticalContracts.TotalGradientOutput K n ell hn A k B)
    (N : FloerCriticalContracts.NativePerturbationRealizationOutput K n ell hn A k B P)
    (V : CobordismPerturbations.SmoothGradientOutput n B.family)
    (_normalization : FloerCriticalContracts.NativeFlowNormalizationOutput K n ell hn A k B P T),
    CobordismPerturbations.SmoothGradientBoundaryAgreement K n ell hn A k B P N V →
    ∀ (pi : FloerPerturbations.Perturbation) (c : FloerGeometricContracts.Core K n ell hn A k),
      let config := FloerGeometricContracts.coreToBanach K n ell hn A k c
      let native := FloerGeometricContracts.coreConnection A c.val
      HasFDerivAt (𝕜 := ℝ) (FloerCriticalContracts.imoriFunctional K n ell hn A k B pi) 0 config →
      FloerCriticalContracts.normalizedTemporalVelocity K n ell hn A k B T pi config = 0 ∧
      ∀ (b : KnotHolonomy.Family.KnotComplement.Complement K) (i : Fin 3),
        let e := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame K (n : ℝ) 1 b
        (2 * Real.pi ^ 2) • (V.gradient pi native).val b (e i) +
          KnotHolonomy.Dots.Development.ManifoldConnections.complementCurvature K native.val b
            (e (KnotHolonomy.Dots.Development.SphereIntegration.coneHodgeFirst i))
            (e (KnotHolonomy.Dots.Development.SphereIntegration.coneHodgeSecond i)) = 0 := by
  intro K n ell hn A k B P T N V normalization hAgreement pi c config native hDeriv
  let γ := totalL2Gradient K n ell hn A k B T.exists_unique pi config
  have hz : gradientDifferential K n ell hn A k γ = 0 :=
    (totalL2Gradient_derivative K n ell hn A k B T.exists_unique pi config).unique hDeriv
  have hγ : (γ : H K (n : ℝ)) = 0 := physical_pairing_zero γ hz
  have hVelocity : normalizedTemporalVelocity K n ell hn A k B T pi config = 0 := by
    change (2 * Real.pi ^ 2 : ℝ) • (γ : H K (n : ℝ)) = 0
    rw [hγ, smul_zero]
  refine ⟨hVelocity, ?_⟩
  let C := nativeStarCurvatureField K n ell hn A k c
  let W := nativePerturbationField K (N.value pi c)
  let Fc := toH K (n : ℝ) 1 C (normalization.curvature_l2 c)
  let Fw := toH K (n : ℝ) 1 W (N.mem_l2 pi c)
  have hSum : Fc + Fw = 0 := by
    have h := normalization.velocity_identity pi c
    rw [← N.agreement pi c] at h
    exact h.symm.trans hVelocity
  have hAe : ∀ᵐ b ∂patchedConeMeasure K (n : ℝ),
      fieldCoordinates K (n : ℝ) 1 C b + fieldCoordinates K (n : ℝ) 1 W b = 0 := by
    filter_upwards [toH_ae K (n : ℝ) 1 C (normalization.curvature_l2 c),
      toH_ae K (n : ℝ) 1 W (N.mem_l2 pi c), Lp.coeFn_add Fc Fw,
      Lp.coeFn_zero (E := SU2OneForm.RealForm) (p := 2) (μ := patchedConeMeasure K (n : ℝ))]
      with b hC hW hAdd hZero
    have h := congrArg (fun F : H K (n : ℝ) => F b) hSum
    rw [hAdd, hZero] at h
    change Fc b + Fw b = 0 at h
    rwa [hC, hW] at h
  intro b i
  let e (p : Complement K) := patchedConeFrame K (n : ℝ) 1 p
  let F (p : Complement K) := complementCurvature K native.val p
    (e p (coneHodgeFirst i)) (e p (coneHodgeSecond i))
  let G (p : Complement K) := matrixOneForm (N.value pi c) p (e p i)
  have hG (p : Complement K) :
      SU2HilbertTrace.toMatrix (fieldCoordinates K (n : ℝ) 1 W p i.succ) = G p := by
    rw [physical_spatial_slot]
    rfl
  have hSumAE : (fun p => F p + G p) =ᵐ[patchedConeMeasure K (n : ℝ)] (fun _ => 0) := by
    filter_upwards [hAe] with p hp
    have h := congrArg (fun a : SU2OneForm.RealForm => a i.succ) hp
    change fieldCoordinates K (n : ℝ) 1 C p i.succ +
      fieldCoordinates K (n : ℝ) 1 W p i.succ = 0 at h
    have hm := congrArg SU2HilbertTrace.toMatrix h
    unfold C at hm
    rw [map_add, map_zero, curvature_spatial_matrix, hG] at hm
    exact hm
  have hContinuousF : Continuous F := curvature_frame_continuous K hn native
    (coneHodgeFirst i) (coneHodgeSecond i)
  have hContinuousG : Continuous G :=
    ((matrixOneForm_smooth (N.value pi c)).comp (patchedConeFrame_contMDiff K hn 1 i)).continuous
  let _ := patchedConeMeasure_fullSupport K hn
  have hPoint := congrFun (MeasureTheory.Measure.eq_of_ae_eq hSumAE
    (hContinuousF.add hContinuousG) continuous_const) b
  have hNative :
      (2 * Real.pi ^ 2) • (V.gradient pi native).val b (e b i) = G b :=
    hAgreement pi c b (e b i)
  change (2 * Real.pi ^ 2) • (V.gradient pi native).val b (e b i) + F b = 0
  rw [hNative, add_comm]
  exact hPoint

#print axioms the_original_boundary_critical_core_has_its_actual_matrix_cancellation

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCriticalCoreHasItsActualMatrixCancellation
