import KnotHolonomy.ProofExecution20261021.Task0608OriginalD0ClosedRange
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianGreen
import KnotHolonomy.Dots.Development.SphereIntegration.ConeGaugeGreenIntegral
import KnotHolonomy.Dots.Development.SphereIntegration.ConeCurlGreenIntegral
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeOriginalFlatComplex
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

private abbrev kphi_hp_MatrixAddCommGroup :
    AddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  Matrix.normedAddCommGroup.toAddCommGroup
attribute [local instance] kphi_hp_MatrixAddCommGroup
private abbrev kphi_hp_MatrixModule :
    Module ℝ KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  (Matrix.normedSpace (R := ℝ)).toModule
attribute [local instance] kphi_hp_MatrixModule
private abbrev kphi_hp_MatrixTopology :
    TopologicalSpace KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  (Matrix.normedAddCommGroup :
    NormedAddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
  ).toUniformSpace.toTopologicalSpace
attribute [local instance] kphi_hp_MatrixTopology
private abbrev kphi_hp_MatrixChartedSpace :
    ChartedSpace KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
      KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  _root_.chartedSpaceSelf KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
attribute [local instance] kphi_hp_MatrixChartedSpace

private theorem kphi_hp_MatrixAddCommGroup_rfl :
    kphi_hp_MatrixAddCommGroup = Matrix.normedAddCommGroup.toAddCommGroup := rfl
private theorem kphi_hp_MatrixModule_rfl :
    kphi_hp_MatrixModule = (Matrix.normedSpace (R := ℝ)).toModule := rfl
private theorem kphi_hp_MatrixTopology_rfl :
    kphi_hp_MatrixTopology =
      (Matrix.normedAddCommGroup :
        NormedAddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
      ).toUniformSpace.toTopologicalSpace := rfl
private theorem kphi_hp_MatrixChartedSpace_rfl :
    kphi_hp_MatrixChartedSpace =
      _root_.chartedSpaceSelf KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 := rfl

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal NNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] KnotHolonomy.Dots.Development.FlatCorrespondence.coreFiber_topologicalAddGroup KnotHolonomy.Dots.Development.FlatCorrespondence.coreFiber_continuousSMul
namespace KnotHolonomy.ProofExecution20261021.Task0608OriginalHarmonicProjection

/-!
CP138 HP1 finite Source-only fragment.
Insert inside Task0608OriginalHarmonicProjection, after the fixed canonical
Matrix2 dictionaries and the approved original parent imports.
No new model, measure, domain, graph equality, or original-input provider.
TC UNKNOWN: no parser, Lean, native, registration, or probe was run.
-/

section HP1Projection

private def hp1_nativeCoordinatesLinear (K : Representative) (nu : ℝ)
    (z0 : Circle) :
    NativeField K →ₗ[ℝ] (Complement K → KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm) where
  toFun := fieldCoordinates K nu z0
  map_add' u v := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c u := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

private theorem hp1_nativeCoordinatesLinear_rfl
    (K : Representative) (nu : ℝ) (z0 : Circle) :
    (hp1_nativeCoordinatesLinear K nu z0 :
      NativeField K → (Complement K →
        KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm)) =
      fieldCoordinates K nu z0 := rfl

private theorem hp1_nativeMemL2_zero (K : Representative) (nu : ℝ)
    (z0 : Circle) :
    NativeMemL2 K nu z0 (0 : NativeField K) := by
  change MemLp (hp1_nativeCoordinatesLinear K nu z0 0) 2
    (patchedConeMeasure K nu)
  rw [map_zero]
  exact MemLp.zero

private theorem hp1_nativeMemL2_add (K : Representative) (nu : ℝ)
    (z0 : Circle) {u v : NativeField K}
    (hu : NativeMemL2 K nu z0 u) (hv : NativeMemL2 K nu z0 v) :
    NativeMemL2 K nu z0 (u + v) := by
  change MemLp (hp1_nativeCoordinatesLinear K nu z0 (u + v)) 2
    (patchedConeMeasure K nu)
  rw [map_add]
  exact hu.add hv

private theorem hp1_nativeMemL2_smul (K : Representative) (nu : ℝ)
    (z0 : Circle) (c : ℝ) {u : NativeField K}
    (hu : NativeMemL2 K nu z0 u) :
    NativeMemL2 K nu z0 (c • u) := by
  change MemLp (hp1_nativeCoordinatesLinear K nu z0 (c • u)) 2
    (patchedConeMeasure K nu)
  rw [map_smul]
  exact hu.const_smul c

private theorem hp1_toH_zero (K : Representative) (nu : ℝ)
    (z0 : Circle) (h0 : NativeMemL2 K nu z0 (0 : NativeField K)) :
    toH K nu z0 0 h0 = 0 := by
  apply Lp.ext
  filter_upwards [toH_ae K nu z0 0 h0,
    Lp.coeFn_zero
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm
      2 (patchedConeMeasure K nu)] with p hp hz
  rw [hp, hz]
  exact congrFun ((hp1_nativeCoordinatesLinear K nu z0).map_zero) p

private theorem hp1_toH_add (K : Representative) (nu : ℝ)
    (z0 : Circle) (u v : NativeField K)
    (hu : NativeMemL2 K nu z0 u) (hv : NativeMemL2 K nu z0 v) :
    toH K nu z0 (u + v) (hp1_nativeMemL2_add K nu z0 hu hv) =
      toH K nu z0 u hu + toH K nu z0 v hv := by
  apply Lp.ext
  filter_upwards [
    toH_ae K nu z0 (u + v) (hp1_nativeMemL2_add K nu z0 hu hv),
    Lp.coeFn_add (toH K nu z0 u hu) (toH K nu z0 v hv),
    toH_ae K nu z0 u hu, toH_ae K nu z0 v hv] with p hp hsum hpu hpv
  rw [hp, hsum, Pi.add_apply, hpu, hpv]
  exact congrFun ((hp1_nativeCoordinatesLinear K nu z0).map_add u v) p

private theorem hp1_toH_smul (K : Representative) (nu : ℝ)
    (z0 : Circle) (c : ℝ) (u : NativeField K)
    (hu : NativeMemL2 K nu z0 u) :
    toH K nu z0 (c • u) (hp1_nativeMemL2_smul K nu z0 c hu) =
      c • toH K nu z0 u hu := by
  apply Lp.ext
  filter_upwards [
    toH_ae K nu z0 (c • u) (hp1_nativeMemL2_smul K nu z0 c hu),
    Lp.coeFn_smul c (toH K nu z0 u hu), toH_ae K nu z0 u hu] with p hp hsmul hpu
  rw [hp, hsmul, Pi.smul_apply, hpu]
  exact congrFun ((hp1_nativeCoordinatesLinear K nu z0).map_smul c u) p

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
variable (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- Both original real weak pairings are integrable before any integral_add. -/
private theorem hp1_physical_pairings_integrable
    (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (v : compactSmoothCore K nu z0) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    Integrable (fun p => inner ℝ (f p)
      ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p))
      (patchedConeMeasure K nu) ∧
    Integrable (fun p => coloredCometric K nu z0 p (a p) (v.val.2 p))
      (patchedConeMeasure K nu) := by
  have hv := smoothNativeField_memL2 K hnu z0 v.val v.property
  have hTv := compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property
  have hleft := native_pairing_integrable K hnu.ne' z0
    (nativeZeroForm K f)
    (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
    hf hTv
  have hright := native_pairing_integrable K hnu.ne' z0
    (kphi_scalar_native_oneform K a) (smoothNativeField K v.val) ha hv
  constructor
  · simpa only [extendedInner, nativeZeroForm, smoothNativeField,
      nativeConeExtendedHessian, coneSmoothExtendedHessian_apply,
      coloredCometric_frame K hnu.ne', ContinuousLinearMap.zero_apply,
      inner_zero_left, Finset.sum_const_zero, add_zero] using hleft
  · simpa only [extendedInner, kphi_scalar_native_oneform, smoothNativeField,
      inner_zero_left, zero_add] using hright

private theorem hp1_scalar_hessian_pairing
    (f : Complement K → HilbertSU2)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (v : compactSmoothCore K nu z0) :
    inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
      (toH K nu z0
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
        (compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property)) =
      let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
      let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
      ∫ p, inner ℝ (f p)
        ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p)
        ∂patchedConeMeasure K nu := by
  rw [toH_inner K hnu.ne' z0]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    simp only [extendedInner, nativeZeroForm, smoothNativeField,
      nativeConeExtendedHessian, coneSmoothExtendedHessian_apply,
      coloredCometric_frame K hnu.ne', ContinuousLinearMap.zero_apply,
      inner_zero_left, Finset.sum_const_zero, add_zero])

private theorem hp1_oneform_core_pairing
    (a : ∀ p : Complement K, NativeOneForm K p)
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (v : compactSmoothCore K nu z0) :
    inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
      (compactCoreToH K z0 hnu v) =
      ∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
        ∂patchedConeMeasure K nu := by
  change inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
    (toH K nu z0 (smoothNativeField K v.val)
      (smoothNativeField_memL2 K hnu z0 v.val v.property)) = _
  rw [toH_inner K hnu.ne' z0]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    simp only [extendedInner, kphi_scalar_native_oneform, smoothNativeField,
      inner_zero_left, zero_add])

/-- Exact reversible physical/Hilbert dictionary, with no graph premise. -/
private theorem hp1_physical_weak_gradient_iff_pairings
    (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a)) :
    kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a ↔
    ∀ v : compactSmoothCore K nu z0,
      inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
        (toH K nu z0
          (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
          (compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property)) =
      -inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
        (compactCoreToH K z0 hnu v) := by
  constructor
  · intro hw v
    rw [hp1_scalar_hessian_pairing K hnu z0 A hA hreg f hf v,
      hp1_oneform_core_pairing K hnu z0 a ha v]
    exact hw v
  · intro hw v
    have hv := hw v
    rw [hp1_scalar_hessian_pairing K hnu z0 A hA hreg f hf v,
      hp1_oneform_core_pairing K hnu z0 a ha v] at hv
    exact hv

private theorem hp1_physical_weak_gradient_zero :
    kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg
      (0 : Complement K → HilbertSU2)
      (0 : ∀ p : Complement K, NativeOneForm K p) := by
  intro v
  simp only [Pi.zero_apply, inner_zero_left, integral_zero,
    coloredCometric_frame K hnu.ne', ContinuousLinearMap.zero_apply,
    Finset.sum_const_zero, neg_zero]

private theorem hp1_physical_weak_gradient_add
    (f g : Complement K → HilbertSU2)
    (a b : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (hg : NativeMemL2 K nu z0 (nativeZeroForm K g))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (hb : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K b))
    (hwf : kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a)
    (hwg : kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg g b) :
    kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg (f + g) (a + b) := by
  intro v
  have hfi := hp1_physical_pairings_integrable K hnu z0 A hA hreg f a hf ha v
  have hgi := hp1_physical_pairings_integrable K hnu z0 A hA hreg g b hg hb v
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let d : Complement K → HilbertSU2 :=
    fun p => (coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p
  change (∫ p, inner ℝ ((f + g) p) (d p) ∂patchedConeMeasure K nu) =
    -(∫ p, coloredCometric K nu z0 p ((a + b) p) (v.val.2 p)
      ∂patchedConeMeasure K nu)
  have hleft :
      (∫ p, inner ℝ ((f + g) p) (d p) ∂patchedConeMeasure K nu) =
      (∫ p, inner ℝ (f p) (d p) ∂patchedConeMeasure K nu) +
      (∫ p, inner ℝ (g p) (d p) ∂patchedConeMeasure K nu) := by
    simpa only [Pi.add_apply, inner_add_left] using integral_add hfi.1 hgi.1
  have hright :
      (∫ p, coloredCometric K nu z0 p ((a + b) p) (v.val.2 p)
        ∂patchedConeMeasure K nu) =
      (∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
        ∂patchedConeMeasure K nu) +
      (∫ p, coloredCometric K nu z0 p (b p) (v.val.2 p)
        ∂patchedConeMeasure K nu) := by
    calc
      _ = ∫ p, (coloredCometric K nu z0 p (a p) (v.val.2 p) +
          coloredCometric K nu z0 p (b p) (v.val.2 p))
          ∂patchedConeMeasure K nu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun p => by
          simp only [coloredCometric_frame K hnu.ne', Pi.add_apply,
            ContinuousLinearMap.add_apply, inner_add_left, Finset.sum_add_distrib])
      _ = _ := integral_add hfi.2 hgi.2
  rw [hleft, hright, hwf v, hwg v]
  ring

private theorem hp1_physical_weak_gradient_smul
    (c : ℝ) (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hw : kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a) :
    kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg (c • f) (c • a) := by
  intro v
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let d : Complement K → HilbertSU2 :=
    fun p => (coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p
  change (∫ p, inner ℝ ((c • f) p) (d p) ∂patchedConeMeasure K nu) =
    -(∫ p, coloredCometric K nu z0 p ((c • a) p) (v.val.2 p)
      ∂patchedConeMeasure K nu)
  have hleft :
      (∫ p, inner ℝ ((c • f) p) (d p) ∂patchedConeMeasure K nu) =
      c * ∫ p, inner ℝ (f p) (d p) ∂patchedConeMeasure K nu := by
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul]
  have hright :
      (∫ p, coloredCometric K nu z0 p ((c • a) p) (v.val.2 p)
        ∂patchedConeMeasure K nu) =
      c * ∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
        ∂patchedConeMeasure K nu := by
    calc
      _ = ∫ p, c * coloredCometric K nu z0 p (a p) (v.val.2 p)
          ∂patchedConeMeasure K nu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun p => by
          simp only [coloredCometric_frame K hnu.ne', Pi.smul_apply,
            ContinuousLinearMap.smul_apply, real_inner_smul_left, Finset.mul_sum])
      _ = _ := integral_const_mul c _
  rw [hleft, hright, hw v]
  ring

private theorem hp1_actual_weak_gradient_zero :
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg
      (0 : H K nu) (0 : H K nu) := by
  have hfZero : nativeZeroForm K (0 : Complement K → HilbertSU2) =
      (0 : NativeField K) := by
    funext p
    apply Prod.ext
    · change (0 : HilbertSU2) = 0
      rfl
    · apply ContinuousLinearMap.ext
      intro v
      change (0 : HilbertSU2) = 0
      rfl
  have haZero : kphi_scalar_native_oneform K
      (0 : ∀ p : Complement K, NativeOneForm K p) = (0 : NativeField K) := by
    funext p
    apply Prod.ext
    · change (0 : HilbertSU2) = 0
      rfl
    · apply ContinuousLinearMap.ext
      intro v
      change (0 : HilbertSU2) = 0
      rfl
  have hf : NativeMemL2 K nu z0
      (nativeZeroForm K (0 : Complement K → HilbertSU2)) := by
    rw [hfZero]
    exact hp1_nativeMemL2_zero K nu z0
  have ha : NativeMemL2 K nu z0
      (kphi_scalar_native_oneform K (0 : ∀ p : Complement K, NativeOneForm K p)) := by
    rw [haZero]
    exact hp1_nativeMemL2_zero K nu z0
  refine ⟨0, 0, hf, ha, ?_, ?_, hp1_physical_weak_gradient_zero K hnu z0 A hA hreg⟩
  · simpa only [hfZero] using
      hp1_toH_zero K nu z0 (hp1_nativeMemL2_zero K nu z0)
  · simpa only [haZero] using
      hp1_toH_zero K nu z0 (hp1_nativeMemL2_zero K nu z0)

private theorem hp1_actual_weak_gradient_add {xi eta xi' eta' : H K nu}
    (hw : kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta)
    (hw' : kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi' eta') :
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg (xi + xi') (eta + eta') := by
  rcases hw with ⟨f, a, hf, ha, hfx, hae, hweak⟩
  rcases hw' with ⟨g, b, hg, hb, hgx, hbe, hweak'⟩
  have hfg : nativeZeroForm K (f + g) = nativeZeroForm K f + nativeZeroForm K g := by
    funext p
    simp only [nativeZeroForm, Pi.add_apply, Prod.mk_add_mk, zero_add]
  have hab : kphi_scalar_native_oneform K (a + b) =
      kphi_scalar_native_oneform K a + kphi_scalar_native_oneform K b := by
    funext p
    simp only [kphi_scalar_native_oneform, Pi.add_apply, Prod.mk_add_mk, zero_add]
  have hfgL2 : NativeMemL2 K nu z0 (nativeZeroForm K (f + g)) := by
    rw [hfg]
    exact hp1_nativeMemL2_add K nu z0 hf hg
  have habL2 : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (a + b)) := by
    rw [hab]
    exact hp1_nativeMemL2_add K nu z0 ha hb
  refine ⟨f + g, a + b, hfgL2, habL2, ?_, ?_,
    hp1_physical_weak_gradient_add K hnu z0 A hA hreg f g a b hf hg ha hb hweak hweak'⟩
  · calc
      _ = toH K nu z0 (nativeZeroForm K f) hf +
          toH K nu z0 (nativeZeroForm K g) hg := by
        simpa only [hfg] using
          hp1_toH_add K nu z0 (nativeZeroForm K f) (nativeZeroForm K g) hf hg
      _ = xi + xi' := by rw [hfx, hgx]
  · calc
      _ = toH K nu z0 (kphi_scalar_native_oneform K a) ha +
          toH K nu z0 (kphi_scalar_native_oneform K b) hb := by
        simpa only [hab] using
          hp1_toH_add K nu z0 (kphi_scalar_native_oneform K a)
            (kphi_scalar_native_oneform K b) ha hb
      _ = eta + eta' := by rw [hae, hbe]

private theorem hp1_actual_weak_gradient_smul (c : ℝ) {xi eta : H K nu}
    (hw : kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta) :
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg (c • xi) (c • eta) := by
  rcases hw with ⟨f, a, hf, ha, hfx, hae, hweak⟩
  have hcf : nativeZeroForm K (c • f) = c • nativeZeroForm K f := by
    funext p
    apply Prod.ext
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      change (0 : HilbertSU2) = c • (0 : HilbertSU2)
      rw [smul_zero]
  have hca : kphi_scalar_native_oneform K (c • a) = c • kphi_scalar_native_oneform K a := by
    funext p
    simp only [kphi_scalar_native_oneform, Pi.smul_apply, Prod.smul_mk, smul_zero]
  have hcfL2 : NativeMemL2 K nu z0 (nativeZeroForm K (c • f)) := by
    rw [hcf]
    exact hp1_nativeMemL2_smul K nu z0 c hf
  have hcaL2 : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (c • a)) := by
    rw [hca]
    exact hp1_nativeMemL2_smul K nu z0 c ha
  refine ⟨c • f, c • a, hcfL2, hcaL2, ?_, ?_,
    hp1_physical_weak_gradient_smul K hnu z0 A hA hreg c f a hweak⟩
  · calc
      _ = c • toH K nu z0 (nativeZeroForm K f) hf := by
        simpa only [hcf] using hp1_toH_smul K nu z0 c (nativeZeroForm K f) hf
      _ = c • xi := by rw [hfx]
  · calc
      _ = c • toH K nu z0 (kphi_scalar_native_oneform K a) ha := by
        simpa only [hca] using
          hp1_toH_smul K nu z0 c (kphi_scalar_native_oneform K a) ha
      _ = c • eta := by rw [hae]

private theorem hp1_actual_weak_gradient_scalarProjection {xi eta : H K nu}
    (hw : kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta) :
    scalarProjectionH K nu eta = 0 := by
  rcases hw with ⟨f, a, hf, ha, hfx, hae, hweak⟩
  rw [← hae, scalarProjectionH_toH]
  exact hp1_toH_zero K nu z0 _

/-- The literal output range of the same physical relation, with its proved real linearity. -/
private def hp1_actualGradientRange : Submodule ℝ (H K nu) where
  carrier := {eta | ∃ xi : H K nu,
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta}
  zero_mem' := ⟨0, hp1_actual_weak_gradient_zero K hnu z0 A hA hreg⟩
  add_mem' := by
    rintro eta eta' ⟨xi, hw⟩ ⟨xi', hw'⟩
    exact ⟨xi + xi', hp1_actual_weak_gradient_add K hnu z0 A hA hreg hw hw'⟩
  smul_mem' := by
    rintro c eta ⟨xi, hw⟩
    exact ⟨c • xi, hp1_actual_weak_gradient_smul K hnu z0 A hA hreg c hw⟩

private theorem hp1_actualGradientRange_carrier_rfl :
    (hp1_actualGradientRange K hnu z0 A hA hreg : Set (H K nu)) =
      {eta : H K nu | ∃ xi : H K nu,
        kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta} := rfl

/-- Ambient-H projection only. hclosed is the completed original public-d0 supplier
instantiated by Main for the same actual baseline/full/reference connection. -/
private theorem hp1_project_actualGradientRange
    (hclosed : IsClosed {eta : H K nu | ∃ xi : H K nu,
      kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta})
    (alpha : H K nu) (hAlpha : scalarProjectionH K nu alpha = 0) :
    ∃ xi h : H K nu,
      scalarProjectionH K nu h = 0 ∧
      kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi (alpha - h) ∧
      ∀ eta : H K nu,
        (∃ zeta : H K nu,
          kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg zeta eta) →
        inner ℝ h eta = 0 := by
  let E : Submodule ℝ (H K nu) := hp1_actualGradientRange K hnu z0 A hA hreg
  have hEclosed : IsClosed (E : Set (H K nu)) := hclosed
  letI : CompleteSpace E := hEclosed.completeSpace_coe
  let eta : H K nu := E.starProjection alpha
  have heta : eta ∈ E := E.starProjection_apply_mem alpha
  rcases heta with ⟨xi, hxi⟩
  have hPeta : scalarProjectionH K nu eta = 0 :=
    hp1_actual_weak_gradient_scalarProjection K hnu z0 A hA hreg hxi
  refine ⟨xi, alpha - eta, ?_, ?_, ?_⟩
  · rw [map_sub, hAlpha, hPeta, sub_self]
  · have heq : alpha - (alpha - eta) = eta := by abel
    simpa only [heq] using hxi
  · intro zeta hzeta
    exact E.starProjection_inner_eq_zero alpha zeta hzeta

end HP1Projection

section HP23Green

private theorem hp2_compactSupport_of_zero_imp
    {X F G : Type*} [TopologicalSpace X] [Zero F] [Zero G]
    (f : X → F) (g : X → G) (hf : HasCompactSupport f)
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g := by
  apply hf.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ isClosed_closure
  intro x hx
  apply subset_closure
  intro hfx
  exact hx (h x hfx)

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
include hnu

private theorem hp2_native_zero_of_coordinates
    (p : Complement K) (u : ExtendedFiber K p)
    (hu : fiberCoordinates K nu z0 p u = 0) : u = 0 := by
  calc
    u = fiberReconstruct K nu z0 p (fiberCoordinates K nu z0 p u) :=
      (fiberReconstruct_coordinates K hnu.ne' z0 p u).symm
    _ = 0 := by rw [hu]; simp [fiberReconstruct]

private theorem hp2_scalar_compact
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K u))) :
    HasCompactSupport (fun p => u.1 p) := by
  apply hp2_compactSupport_of_zero_imp _ _ hu
  intro p hp
  have hz := hp2_native_zero_of_coordinates K hnu z0 p (smoothNativeField K u p) hp
  have hs := congrArg Prod.fst hz
  change u.1 p = 0 at hs
  exact hs

private theorem hp2_oneform_eval_compact
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K u)))
    (X : (p : Complement K) → TangentSpace (𝓡 3) p) :
    HasCompactSupport (fun p => u.2 p (X p)) := by
  apply hp2_compactSupport_of_zero_imp _ _ hu
  intro p hp
  have hz := hp2_native_zero_of_coordinates K hnu z0 p (smoothNativeField K u p) hp
  have hs := congrArg (fun v : ExtendedFiber K p => v.2 (X p)) hz
  change u.2 p (X p) = 0 at hs
  exact hs

private theorem hp2_oneform_component_compact
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K u))) :
    HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), u.2))) := by
  apply hp2_compactSupport_of_zero_imp _ _ hu
  intro p hp
  have hz := hp2_native_zero_of_coordinates K hnu z0 p (smoothNativeField K u p) hp
  have hs := congrArg Prod.snd hz
  change u.2 p = 0 at hs
  simp [fieldCoordinates, smoothNativeField, fiberCoordinates, hs]

private theorem hp2_scalar_core_compact
    (sigma : ConeSmoothSection K HilbertSU2)
    (hsigma : HasCompactSupport (fun p => sigma p)) :
    HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K (sigma, (0 : ConeSmoothOneForm K HilbertSU2)))) := by
  apply hp2_compactSupport_of_zero_imp _ _ hsigma
  intro p hp
  simp [fieldCoordinates, smoothNativeField, fiberCoordinates, hp]

private theorem hp2_scalar_memL2
    (sigma : ConeSmoothSection K HilbertSU2)
    (hsigma : HasCompactSupport (fun p => sigma p)) :
    NativeMemL2 K nu z0 (nativeZeroForm K (fun p => sigma p)) := by
  have hfield :
      smoothNativeField K (sigma, (0 : ConeSmoothOneForm K HilbertSU2)) =
        nativeZeroForm K (fun p => sigma p) := by
    funext p
    change (sigma p, (0 : ConeSmoothOneForm K HilbertSU2) p) = (sigma p, 0)
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply]
  rw [← hfield]
  exact smoothNativeField_memL2 K hnu z0
    (sigma, (0 : ConeSmoothOneForm K HilbertSU2))
    (hp2_scalar_core_compact K hnu z0 sigma hsigma)

private theorem hp2_oneform_memL2
    (beta : ConeSmoothOneForm K HilbertSU2)
    (hbeta : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta)))) :
    NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => beta p)) := by
  have hfield :
      smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta) =
        kphi_scalar_native_oneform K (fun p => beta p) := by
    funext p
    change ((0 : ConeSmoothSection K HilbertSU2) p, beta p) = (0, beta p)
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply]
  rw [← hfield]
  exact smoothNativeField_memL2 K hnu z0
    ((0 : ConeSmoothSection K HilbertSU2), beta) hbeta

variable
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

private theorem hp2_gradient_core_compact
    (sigma : ConeSmoothSection K HilbertSU2)
    (hsigma : HasCompactSupport (fun p => sigma p)) :
    HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K
      ((0 : ConeSmoothSection K HilbertSU2),
        nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma))) := by
  let u : SmoothExtended K := (sigma, 0)
  have hu : HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K u)) :=
    hp2_scalar_core_compact K hnu z0 sigma hsigma
  have hc := nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z0 A hA hreg u hu
  change HasCompactSupport (fieldCoordinates K nu z0
    (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg u))) at hc
  apply hp2_compactSupport_of_zero_imp _ _ hc
  intro p hp
  have hz := hp2_native_zero_of_coordinates K hnu z0 p
    (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg u) p) hp
  dsimp only [u] at hz
  have hd := congrArg Prod.snd hz
  change (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (sigma, 0)).2 p = 0 at hd
  have hg := congrArg (fun w : SmoothExtended K => w.2 p)
    (nativeConeExtendedHessian_gauge K hnu.ne' z0 A hA hreg sigma)
  have hd0 : nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma p = 0 := by
    apply neg_eq_zero.mp
    simpa only [ContMDiffSection.coe_neg, Pi.neg_apply] using (hg.symm.trans hd)
  simp [fieldCoordinates, smoothNativeField, fiberCoordinates,
    ContMDiffSection.coe_zero, Pi.zero_apply, hd0]

private theorem hp2_curl_core_compact
    (beta : ConeSmoothOneForm K HilbertSU2)
    (hbeta : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta)))) :
    HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K
      ((0 : ConeSmoothSection K HilbertSU2),
        nativeSmoothHodgeD1 K hnu.ne' z0
          (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) beta))) := by
  let u : SmoothExtended K := (0, beta)
  have hc := nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z0 A hA hreg u hbeta
  have hp := hp2_oneform_component_compact K hnu z0
    (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg u) hc
  simpa only [u, nativeConeExtendedHessian, coneSmoothExtendedHessian_apply,
    map_zero, neg_zero, zero_add] using hp

private theorem hp2_divergence_compact
    (beta : ConeSmoothOneForm K HilbertSU2)
    (hbeta : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta)))) :
    HasCompactSupport (fun p =>
      coneSmoothCoordinateDivergence K hnu.ne' z0
        (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) beta p) := by
  have hc := nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z0 A hA hreg
    ((0 : ConeSmoothSection K HilbertSU2), beta) hbeta
  have hp := hp2_scalar_compact K hnu z0
    (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0, beta)) hc
  simpa only [nativeConeExtendedHessian, coneSmoothExtendedHessian_apply] using hp

private theorem hp2_scalar_pairing
    (f g : Complement K → HilbertSU2)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (hg : NativeMemL2 K nu z0 (nativeZeroForm K g)) :
    inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
      (toH K nu z0 (nativeZeroForm K g) hg) =
      ∫ p, inner ℝ (f p) (g p) ∂patchedConeMeasure K nu := by
  rw [toH_inner K hnu.ne' z0]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    change inner ℝ (f p) (g p) + coloredCometric K nu z0 p 0 0 =
      inner ℝ (f p) (g p)
    rw [coloredCometric_frame K hnu.ne' z0]
    simp)

private theorem hp2_oneform_pairing
    (a b : (p : Complement K) → NativeOneForm K p)
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (hb : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K b)) :
    inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
      (toH K nu z0 (kphi_scalar_native_oneform K b) hb) =
      ∫ p, nativeConeOneFormInner K nu z0 p (a p) (b p)
        ∂patchedConeMeasure K nu := by
  rw [toH_inner K hnu.ne' z0]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    change inner ℝ (0 : HilbertSU2) (0 : HilbertSU2) +
      coloredCometric K nu z0 p (a p) (b p) =
        nativeConeOneFormInner K nu z0 p (a p) (b p)
    rw [nativeConeOneFormInner_eq_coloredCometric K hnu.ne' z0]
    simp)

private theorem hp2_nativeInner_zero_right
    (p : Complement K) (a : NativeOneForm K p) :
    nativeConeOneFormInner K nu z0 p a 0 = 0 := by
  rw [nativeConeOneFormInner_eq_coloredCometric K hnu.ne' z0]
  rw [coloredCometric_frame K hnu.ne' z0]
  simp

private theorem hp2_compact_gradient_is_actual_weak
    (sigma : ConeSmoothSection K HilbertSU2)
    (hsigma : HasCompactSupport (fun p => sigma p))
    (hscalar : NativeMemL2 K nu z0 (nativeZeroForm K (fun p => sigma p)))
    (hgradient : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K
      (fun p => nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma p))) :
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg
      (toH K nu z0 (nativeZeroForm K (fun p => sigma p)) hscalar)
      (toH K nu z0 (kphi_scalar_native_oneform K
        (fun p => nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma p)) hgradient) := by
  refine ⟨(fun p => sigma p), _, hscalar, hgradient, rfl, rfl, ?_⟩
  intro v
  have hg := (nativeConeGaugeGreen_integral K hnu z0 A hA hreg sigma v.val.2 hsigma).2.2
  simp only [nativeConeOneFormInner_eq_coloredCometric K hnu.ne' z0] at hg
  change
    (∫ p, inner ℝ (sigma p)
      (coneSmoothCoordinateDivergence K hnu.ne' z0
        (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) v.val.2 p)
      ∂patchedConeMeasure K nu) =
    -(∫ p, coloredCometric K nu z0 p
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma p)
      (v.val.2 p) ∂patchedConeMeasure K nu)
  linarith

end HP23Green

/-!
CP138 Hilbert flat-complex bridge, Source-only draft.
Insert only inside the main canonical harmonic namespace/dictionary environment.
No imports, new provider, or Green/support helper is introduced here.
TC UNKNOWN: no Lean/parser/probe/Native/registration has run.
-/

/-- The original flat native complex transported through the genuine constant
coefficient equivalence toActual. Ordinary differentiability of each section
evaluation is obtained from the actual smooth section, not assumed publicly. -/
private theorem kphi_harmonic_hilbert_smoothD1_comp_smoothD0_of_flat
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (σ : ConeSmoothSection K HilbertSU2) :
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ) = 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let covH := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcovH := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  have hσOrd : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞
      (fun p : Complement K => σ p) := by
    intro p
    have hs :=
      (Bundle.contMDiffAt_section
        (F := HilbertSU2) (E := Bundle.Trivial (Complement K) HilbertSU2) p).1
        σ.contMDiff.contMDiffAt
    simpa [Bundle.Trivial.fiberBundle_trivializationAt'] using hs
  have hτOrd : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞
      (fun p : Complement K => toActual (σ p)) :=
    toActual.toContinuousLinearMap.contMDiff.comp hσOrd
  let τ : ConeSmoothSection K su2 :=
    ⟨fun p => toActual (σ p), by
      intro p
      apply (Bundle.contMDiffAt_section
        (F := su2) (E := Bundle.Trivial (Complement K) su2) p).2
      simpa [Bundle.Trivial.fiberBundle_trivializationAt'] using hτOrd.contMDiffAt⟩
  let αH : ConeSmoothOneForm K HilbertSU2 := nativeSmoothD0 covH hcovH σ
  have hActualZero := DFunLike.congr_fun
    (nativeOriginal_smoothD1_comp_smoothD0_of_flat K A hA hreg hflat) τ
  have hD0 := fun (p : Complement K) (u : TangentSpace (𝓡 3) p) =>
    hilbertNativeAdjointConnection_toActual (𝓡 3) A hA
      (fun q => σ q) p u ((hσOrd.mdifferentiable (by simp)) p)
  have hαH :=
    (nativeSmoothOneForm_evaluation_contMDiff αH).mdifferentiable (by simp)
  have hEval : ∀ (p : Complement K) (w : TangentSpace (𝓡 3) p),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2)
        (fun q => αH q (FiberBundle.extend E w q)) p := by
    intro p w
    have hw : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
        (fun q => (⟨q, FiberBundle.extend E w q⟩ :
          TangentBundle (𝓡 3) (Complement K))) p :=
      FiberBundle.mdifferentiableAt_extend (𝓡 3) E w
    have hsection := nativeOneForm_apply_mdifferentiableAt αH hαH hw
    have hs :=
      (mdifferentiableAt_section (𝓡 3)
        (F := HilbertSU2) (E := Bundle.Trivial (Complement K) HilbertSU2)
        (fun q => αH q (FiberBundle.extend E w q))).1 hsection
    simpa [Bundle.Trivial.fiberBundle_trivializationAt'] using hs
  change nativeSmoothD1 covH αH = 0
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  change nativeSmoothD1 covH αH p u w = 0
  have hz := congrArg (fun F => F p u w) hActualZero
  dsimp only [DFunLike.toCoeFun, LinearMap.instFunLike, ContinuousLinearMap.funLike,
    LinearMap.comp, nativeSmoothD1, nativeCovariantExteriorDerivative, TensorialAt.mkHom₂] at hz
  try simp only [@LinearMap.zero_apply, Pi.zero_apply, @ContinuousLinearMap.zero_apply] at hz
  change _ - _ - _ = (0 : su2) at hz
  dsimp (config := { instances := true }) only
    [nativeSmoothD0, τ, DFunLike.toCoeFun, LinearMap.instFunLike,
      ContMDiffSection.instDFunLike, ContinuousLinearMap.funLike] at hz
  have hfunW := funext
    (fun q : Complement K => hD0 q (FiberBundle.extend E w q))
  have hfunU := funext
    (fun q : Complement K => hD0 q (FiberBundle.extend E u q))
  have hBracket := hD0 p
    (VectorField.mlieBracket (𝓡 3)
      (FiberBundle.extend E u) (FiberBundle.extend E w) p)
  have hw := hilbertNativeAdjointConnection_toActual (𝓡 3) A hA
    (fun q => αH q (FiberBundle.extend E w q)) p
    (FiberBundle.extend E u p) (hEval p w)
  have hu := hilbertNativeAdjointConnection_toActual (𝓡 3) A hA
    (fun q => αH q (FiberBundle.extend E u q)) p
    (FiberBundle.extend E w p) (hEval p u)
  simp only [αH, covH, @nativeSmoothD0_apply, hfunW] at hw
  simp only [αH, covH, @nativeSmoothD0_apply, hfunU] at hu
  have hTransport := congrArg₂ (fun a b : su2 => a - b)
    (congrArg₂ (fun a b : su2 => a - b) hw hu) hBracket
  have hzero := hTransport.trans hz
  apply toActual.injective
  simpa only [αH, @nativeSmoothD0_apply, nativeSmoothD1_apply,
    nativeCovariantExteriorDerivative_apply_extend, FiberBundle.extend_apply_self,
    map_sub, map_zero] using hzero

/-!
CP138 HP3: three finite concrete Source-only consumers.
Insert after HP1_PROJECTION, HP23_GREEN and HILBERT_FLAT, before HP4.
Only the original native measure, Hilbert classes, covariant differential and
actual compact tests occur. No new provider or public Data. TC UNKNOWN.
-/

section HP3Curl

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
variable (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- For the actual compact beta, div_A(Curl_A beta) has zero native scalar
H-class. All compactness and L2 witnesses are constructed here. -/
private theorem hp3_divergence_curl_scalar_class_zero
    (hflat : ∀ p, complementCurvature K A p = 0)
    (beta : ConeSmoothOneForm K HilbertSU2)
    (hbeta : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta)))) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let Gamma := nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov beta
    let sigma := coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov Gamma
    let hGamma := hp2_curl_core_compact K hnu z0 A hA hreg beta hbeta
    let hsigma := hp2_divergence_compact K hnu z0 A hA hreg Gamma hGamma
    let hsigmaL2 := hp2_scalar_memL2 K hnu z0 sigma hsigma
    toH K nu z0 (nativeZeroForm K (fun p => sigma p)) hsigmaL2 = 0 := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let Gamma : ConeSmoothOneForm K HilbertSU2 :=
    nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov beta
  let sigma : ConeSmoothSection K HilbertSU2 :=
    coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov Gamma
  have hGamma : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), Gamma))) :=
    hp2_curl_core_compact K hnu z0 A hA hreg beta hbeta
  have hsigma : HasCompactSupport (fun p => sigma p) :=
    hp2_divergence_compact K hnu z0 A hA hreg Gamma hGamma
  have hsigmaL2 : NativeMemL2 K nu z0 (nativeZeroForm K (fun p => sigma p)) :=
    hp2_scalar_memL2 K hnu z0 sigma hsigma
  let S : H K nu := toH K nu z0 (nativeZeroForm K (fun p => sigma p)) hsigmaL2
  change S = 0
  let dsigma : ConeSmoothOneForm K HilbertSU2 := nativeSmoothD0 cov hcov sigma
  have hdsigma : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), dsigma))) :=
    hp2_gradient_core_compact K hnu z0 A hA hreg sigma hsigma
  have hflatD1 : nativeSmoothD1 cov dsigma = 0 :=
    kphi_harmonic_hilbert_smoothD1_comp_smoothD0_of_flat K A hA hreg hflat sigma
  have hCurlD : nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov dsigma = 0 := by
    apply ContMDiffSection.ext
    intro p
    change patchedConeHodgeTwo K nu z0 p (nativeSmoothD1 cov dsigma p) = 0
    have hp : nativeSmoothD1 cov dsigma p = 0 := congrFun hflatD1 p
    rw [hp]
    ext v
    simp only [patchedConeHodgeTwo_apply, ContinuousLinearMap.zero_apply,
      smul_zero, Finset.sum_const_zero]
  have hdsigmaCoords : ∀ i : Fin 3, HasCompactSupport
      (fun p => dsigma p (complementCoordinateFrame K z0 p (Pi.single i 1))) := by
    intro i
    exact hp2_oneform_eval_compact K hnu z0
      ((0 : ConeSmoothSection K HilbertSU2), dsigma) hdsigma
      (fun p => complementCoordinateFrame K z0 p (Pi.single i 1))
  have hcurl := nativeConeCurlGreen_integral K hnu z0 A hA hreg
    dsigma beta hdsigmaCoords
  have hcurlZero :
      (∫ p, nativeConeOneFormInner K nu z0 p (dsigma p) (Gamma p)
        ∂patchedConeMeasure K nu) = 0 := by
    calc
      _ = ∫ p, nativeConeOneFormInner K nu z0 p (beta p)
          (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov dsigma p)
          ∂patchedConeMeasure K nu := hcurl.2.2
      _ = ∫ _ : Complement K, (0 : ℝ) ∂patchedConeMeasure K nu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun p => by
          change nativeConeOneFormInner K nu z0 p (beta p)
            (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov dsigma p) = 0
          have hp : nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov dsigma p = 0 := by
            rw [hCurlD]
            rfl
          rw [hp]
          exact hp2_nativeInner_zero_right K hnu z0 p (beta p))
      _ = 0 := integral_zero (Complement K) ℝ
  have hgauge := nativeConeGaugeGreen_integral K hnu z0 A hA hreg
    sigma Gamma hsigma
  have hGaugeIdentity :
      (∫ p, nativeConeOneFormInner K nu z0 p (dsigma p) (Gamma p)
        ∂patchedConeMeasure K nu) =
      -(∫ p, inner ℝ (sigma p) (sigma p) ∂patchedConeMeasure K nu) :=
    hgauge.2.2
  have hsquareZero :
      (∫ p, inner ℝ (sigma p) (sigma p) ∂patchedConeMeasure K nu) = 0 := by
    rw [hcurlZero] at hGaugeIdentity
    exact neg_eq_zero.mp hGaugeIdentity.symm
  have hself : inner ℝ S S = 0 := by
    change inner ℝ
      (toH K nu z0 (nativeZeroForm K (fun p => sigma p)) hsigmaL2)
      (toH K nu z0 (nativeZeroForm K (fun p => sigma p)) hsigmaL2) = 0
    rw [hp2_scalar_pairing K hnu z0 (fun p => sigma p) (fun p => sigma p)
      hsigmaL2 hsigmaL2]
    exact hsquareZero
  exact inner_self_eq_zero.mp hself

/-- The actual weak gradient output annihilates the actual compact curl.
The zero divergence is consumed as an H-class, never as an unjustified
pointwise equality of arbitrary native representatives. -/
private theorem hp3_actual_weak_annihilates_compact_curl
    (hflat : ∀ p, complementCurvature K A p = 0)
    (xi eta : H K nu)
    (hweak : kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta)
    (beta : ConeSmoothOneForm K HilbertSU2)
    (hbeta : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta)))) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let Gamma := nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov beta
    let hGamma := hp2_curl_core_compact K hnu z0 A hA hreg beta hbeta
    let hGammaL2 := hp2_oneform_memL2 K hnu z0 Gamma hGamma
    inner ℝ eta
      (toH K nu z0 (kphi_scalar_native_oneform K (fun p => Gamma p)) hGammaL2) = 0 := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let Gamma : ConeSmoothOneForm K HilbertSU2 :=
    nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov beta
  let sigma : ConeSmoothSection K HilbertSU2 :=
    coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov Gamma
  have hGamma : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), Gamma))) :=
    hp2_curl_core_compact K hnu z0 A hA hreg beta hbeta
  have hGammaL2 : NativeMemL2 K nu z0
      (kphi_scalar_native_oneform K (fun p => Gamma p)) :=
    hp2_oneform_memL2 K hnu z0 Gamma hGamma
  have hsigma : HasCompactSupport (fun p => sigma p) :=
    hp2_divergence_compact K hnu z0 A hA hreg Gamma hGamma
  have hsigmaL2 : NativeMemL2 K nu z0 (nativeZeroForm K (fun p => sigma p)) :=
    hp2_scalar_memL2 K hnu z0 sigma hsigma
  have hsigmaZero := hp3_divergence_curl_scalar_class_zero K hnu z0 A hA hreg
    hflat beta hbeta
  change toH K nu z0 (nativeZeroForm K (fun p => sigma p)) hsigmaL2 = 0 at hsigmaZero
  change inner ℝ eta
    (toH K nu z0 (kphi_scalar_native_oneform K (fun p => Gamma p)) hGammaL2) = 0
  rcases hweak with ⟨f, a, hf, ha, hfx, hae, hphysical⟩
  have hfSigma :
      (∫ p, inner ℝ (f p) (sigma p) ∂patchedConeMeasure K nu) = 0 := by
    rw [← hp2_scalar_pairing K hnu z0 f (fun p => sigma p) hf hsigmaL2,
      hsigmaZero, inner_zero_right]
  let vGamma : compactSmoothCore K nu z0 :=
    ⟨((0 : ConeSmoothSection K HilbertSU2), Gamma), hGamma⟩
  have htest := hphysical vGamma
  change (∫ p, inner ℝ (f p) (sigma p) ∂patchedConeMeasure K nu) =
    -(∫ p, coloredCometric K nu z0 p (a p) (Gamma p) ∂patchedConeMeasure K nu) at htest
  have hEtaGamma :
      (∫ p, coloredCometric K nu z0 p (a p) (Gamma p)
        ∂patchedConeMeasure K nu) = 0 := by
    rw [hfSigma] at htest
    exact neg_eq_zero.mp htest.symm
  rw [← hae, hp2_oneform_pairing K hnu z0 a (fun p => Gamma p) ha hGammaL2]
  simpa only [nativeConeOneFormInner_eq_coloredCometric K hnu.ne' z0] using hEtaGamma

/-- Curl Green is used with compact first input beta and possibly noncompact
closed B as its second input. No compact support hypothesis is imposed on B. -/
private theorem hp3_closed_smooth_annihilates_compact_curl
    (B : ConeSmoothOneForm K HilbertSU2)
    (hclosed : nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) B = 0)
    (hB : NativeMemL2 K nu z0
      (kphi_scalar_native_oneform K (fun p => B p)))
    (beta : ConeSmoothOneForm K HilbertSU2)
    (hbeta : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), beta)))) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let Gamma := nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov beta
    let hGamma := hp2_curl_core_compact K hnu z0 A hA hreg beta hbeta
    let hGammaL2 := hp2_oneform_memL2 K hnu z0 Gamma hGamma
    inner ℝ
      (toH K nu z0 (kphi_scalar_native_oneform K (fun p => B p)) hB)
      (toH K nu z0 (kphi_scalar_native_oneform K (fun p => Gamma p)) hGammaL2) = 0 := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let Gamma : ConeSmoothOneForm K HilbertSU2 :=
    nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov beta
  have hGamma : HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K ((0 : ConeSmoothSection K HilbertSU2), Gamma))) :=
    hp2_curl_core_compact K hnu z0 A hA hreg beta hbeta
  have hGammaL2 : NativeMemL2 K nu z0
      (kphi_scalar_native_oneform K (fun p => Gamma p)) :=
    hp2_oneform_memL2 K hnu z0 Gamma hGamma
  change inner ℝ
    (toH K nu z0 (kphi_scalar_native_oneform K (fun p => B p)) hB)
    (toH K nu z0 (kphi_scalar_native_oneform K (fun p => Gamma p)) hGammaL2) = 0
  have hCurlB : nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov B = 0 := by
    apply ContMDiffSection.ext
    intro p
    change patchedConeHodgeTwo K nu z0 p (nativeSmoothD1 cov B p) = 0
    have hp : nativeSmoothD1 cov B p = 0 := congrFun hclosed p
    rw [hp]
    ext v
    simp only [patchedConeHodgeTwo_apply, ContinuousLinearMap.zero_apply,
      smul_zero, Finset.sum_const_zero]
  have hbetaCoords : ∀ i : Fin 3, HasCompactSupport
      (fun p => beta p (complementCoordinateFrame K z0 p (Pi.single i 1))) := by
    intro i
    exact hp2_oneform_eval_compact K hnu z0
      ((0 : ConeSmoothSection K HilbertSU2), beta) hbeta
      (fun p => complementCoordinateFrame K z0 p (Pi.single i 1))
  have hcurl := nativeConeCurlGreen_integral K hnu z0 A hA hreg beta B hbetaCoords
  have hAlphaGamma :
      (∫ p, nativeConeOneFormInner K nu z0 p (B p) (Gamma p)
        ∂patchedConeMeasure K nu) = 0 := by
    calc
      _ = ∫ p, nativeConeOneFormInner K nu z0 p (beta p)
          (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov B p)
          ∂patchedConeMeasure K nu := hcurl.2.2.symm
      _ = ∫ _ : Complement K, (0 : ℝ) ∂patchedConeMeasure K nu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun p => by
          change nativeConeOneFormInner K nu z0 p (beta p)
            (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov B p) = 0
          have hp : nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov B p = 0 := by
            rw [hCurlB]
            rfl
          rw [hp]
          exact hp2_nativeInner_zero_right K hnu z0 p (beta p))
      _ = 0 := integral_zero (Complement K) ℝ
  rw [hp2_oneform_pairing K hnu z0 (fun p => B p) (fun p => Gamma p) hB hGammaL2]
  exact hAlphaGamma

end HP3Curl

section HP4Combination

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)

include hnu in
private theorem hp4_nativeMemL2_sub
    {u v : NativeField K}
    (hu : NativeMemL2 K nu z0 u) (hv : NativeMemL2 K nu z0 v) :
    NativeMemL2 K nu z0 (u - v) := by
  change MemLp (hp1_nativeCoordinatesLinear K nu z0 (u - v)) 2
    (patchedConeMeasure K nu)
  rw [map_sub]
  exact hu.sub hv

private theorem hp4_toH_sub
    (u v : NativeField K)
    (hu : NativeMemL2 K nu z0 u) (hv : NativeMemL2 K nu z0 v) :
    toH K nu z0 (u - v) (hp4_nativeMemL2_sub K hnu z0 hu hv) =
      toH K nu z0 u hu - toH K nu z0 v hv := by
  apply Lp.ext
  filter_upwards [
    toH_ae K nu z0 (u - v) (hp4_nativeMemL2_sub K hnu z0 hu hv),
    Lp.coeFn_sub (toH K nu z0 u hu) (toH K nu z0 v hv),
    toH_ae K nu z0 u hu, toH_ae K nu z0 v hv] with p hp hsub hpu hpv
  rw [hp, hsub, Pi.sub_apply, hpu, hpv]
  exact congrFun ((hp1_nativeCoordinatesLinear K nu z0).map_sub u v) p

private theorem hp4_oneform_sub
    (a b : (p : Complement K) → NativeOneForm K p) :
    kphi_scalar_native_oneform K (a - b) =
      kphi_scalar_native_oneform K a - kphi_scalar_native_oneform K b := by
  funext p
  simp only [kphi_scalar_native_oneform, Pi.sub_apply, Prod.mk_sub_mk, sub_self]

variable
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- Only the original native Hessian's concrete (-d0 + curl) one-form component
is used. Each integral is integrable by the actual native L2 pairing theorem. -/
private theorem hp4_core_pairing_from_two_integrals
    (a : (p : Complement K) → NativeOneForm K p)
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (v : compactSmoothCore K nu z0)
    (hd : (∫ p, coloredCometric K nu z0 p (a p)
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) v.val.1 p)
      ∂patchedConeMeasure K nu) = 0)
    (hc : (∫ p, coloredCometric K nu z0 p (a p)
      (nativeSmoothHodgeD1 K hnu.ne' z0
        (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) v.val.2 p)
      ∂patchedConeMeasure K nu) = 0) :
    inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
      (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg v)) = 0 := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let ds := nativeSmoothD0 cov hcov v.val.1
  let cb := nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov v.val.2
  have hs := hp2_scalar_compact K hnu z0 v.val v.property
  have hb := hp2_oneform_component_compact K hnu z0 v.val v.property
  have hds := hp2_oneform_memL2 K hnu z0 ds
    (hp2_gradient_core_compact K hnu z0 A hA hreg v.val.1 hs)
  have hcb := hp2_oneform_memL2 K hnu z0 cb
    (hp2_curl_core_compact K hnu z0 A hA hreg v.val.2 hb)
  have hdi := native_pairing_integrable K hnu.ne' z0
    (kphi_scalar_native_oneform K a)
    (kphi_scalar_native_oneform K (fun p => ds p)) ha hds
  have hci := native_pairing_integrable K hnu.ne' z0
    (kphi_scalar_native_oneform K a)
    (kphi_scalar_native_oneform K (fun p => cb p)) ha hcb
  simp only [extendedInner, kphi_scalar_native_oneform, inner_zero_left, zero_add] at hdi hci
  change inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
    (toH K nu z0
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
      (compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property)) = 0
  rw [toH_inner K hnu.ne' z0]
  calc
    _ = ∫ p, (-coloredCometric K nu z0 p (a p) (ds p) +
        coloredCometric K nu z0 p (a p) (cb p)) ∂patchedConeMeasure K nu := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        simp only [extendedInner, kphi_scalar_native_oneform, smoothNativeField,
          nativeConeExtendedHessian, coneSmoothExtendedHessian_apply, inner_zero_left,
          zero_add, coloredCometric_frame K hnu.ne' z0,
          ContMDiffSection.coe_add, ContMDiffSection.coe_neg, Pi.add_apply, Pi.neg_apply,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
          inner_add_right, inner_neg_right, Finset.sum_add_distrib,
          Finset.sum_neg_distrib, ds, cb, cov, hcov])
    _ = -(∫ p, coloredCometric K nu z0 p (a p) (ds p) ∂patchedConeMeasure K nu) +
        (∫ p, coloredCometric K nu z0 p (a p) (cb p) ∂patchedConeMeasure K nu) := by
      simpa only [Pi.neg_apply, integral_neg] using integral_add hdi.neg hci
    _ = 0 := by
      change -(∫ p, coloredCometric K nu z0 p (a p)
        (nativeSmoothD0 cov hcov v.val.1 p) ∂patchedConeMeasure K nu) +
        (∫ p, coloredCometric K nu z0 p (a p)
        (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov v.val.2 p)
        ∂patchedConeMeasure K nu) = 0
      rw [hd, hc]
      simp

end HP4Combination


/-!
CP138 HP4: source-only draft for insertion in the original harmonic namespace.
The surrounding main Source supplies the already selected canonical dictionaries
and the contract's opens. This fragment contains no imports or new provider.
TC UNKNOWN: no Lean/parser/probe/native/registration has run for this fragment.
-/

/-- Extend the actual compact-Hessian zero pairing through its original graph
closure, then use the same actual minimal realization's self-adjoint equality.
The compact-pairing premise is the internal output of HP2--HP3; it is not a new
input to the public harmonic theorem. No ambient L2 density is substituted for
density of the original compact graph. -/
private theorem kphi_harmonic_core_pairing_to_minimal_graph
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hSA :
      (minimalHessian K hnu z0 A hA hreg).adjoint =
        minimalHessian K hnu z0 A hA hreg)
    (h : H K nu)
    (hpair : ∀ v : compactSmoothCore K nu z0,
      inner ℝ h
        (compactCoreToH K z0 hnu
          (compactCoreHessian K z0 hnu A hA hreg v)) = 0) :
    (h, (0 : H K nu)) ∈ (minimalHessian K hnu z0 A hA hreg).graph := by
  let T : H K nu →ₗ.[ℝ] H K nu := minimalHessian K hnu z0 A hA hreg
  let Z : Set (H K nu × H K nu) := {p | inner ℝ h p.2 = 0}
  have hZ : IsClosed Z := by
    exact isClosed_eq (continuous_const.inner continuous_snd) continuous_const
  have hcompact : compactHessianGraph K hnu z0 A hA hreg ⊆ Z := by
    rintro p ⟨v, hv, rfl⟩
    change inner ℝ h
      (compactCoreToH K z0 hnu
        (compactCoreHessian K z0 hnu A hA hreg ⟨v, hv⟩)) = 0
    exact hpair ⟨v, hv⟩
  have hclosedPairing :
      closure (compactHessianGraph K hnu z0 A hA hreg) ⊆ Z :=
    closure_minimal hcompact hZ
  have hgraphPairing :
      ∀ p ∈ (T.graph : Set (H K nu × H K nu)), inner ℝ h p.2 = 0 := by
    intro p hp
    have hpClosure :
        p ∈ closure (compactHessianGraph K hnu z0 A hA hreg) := by
      change p ∈ closedCompactHessianGraph K hnu z0 A hA hreg
      rw [← minimalHessian_graph K hnu z0 A hA hreg]
      exact hp
    exact hclosedPairing hpClosure
  have hSA_T : T.adjoint = T := hSA
  have hself : IsSelfAdjoint T :=
    LinearPMap.isSelfAdjoint_def.mpr hSA_T
  have hdense : Dense (T.domain : Set (H K nu)) := hself.dense_domain
  have hAdjointPairing :
      ∀ x : T.domain, inner ℝ (0 : H K nu) (x : H K nu) =
        inner ℝ h (T x) := by
    intro x
    have hz := hgraphPairing ((x : H K nu), T x) (T.mem_graph x)
    simpa using hz.symm
  have hAdjointDomain : h ∈ T.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := T) h ⟨0, hAdjointPairing⟩
  have hAdjointValue : T.adjoint ⟨h, hAdjointDomain⟩ = (0 : H K nu) :=
    LinearPMap.adjoint_apply_eq hdense ⟨h, hAdjointDomain⟩ hAdjointPairing
  have hAdjointGraph : (h, (0 : H K nu)) ∈ T.adjoint.graph :=
    (LinearPMap.mem_graph_iff T.adjoint).2
      ⟨⟨h, hAdjointDomain⟩, rfl, hAdjointValue⟩
  have hMinimalGraph : (h, (0 : H K nu)) ∈ T.graph := by
    simpa only [hSA_T] using hAdjointGraph
  exact hMinimalGraph

/-- One actual connection. The closed range and self-adjoint equality here are
the two already supplied consequences of the original public Spatial input;
the public wrapper below supplies them for exactly the three original forms. -/
private theorem kphi_harmonic_project_one
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (hSA : (minimalHessian K hnu z0 A hA hreg).adjoint =
      minimalHessian K hnu z0 A hA hreg)
    (hclosedRange : IsClosed {eta : H K nu | ∃ xi : H K nu,
      kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta})
    (B : ConeSmoothOneForm K HilbertSU2)
    (hclosed : nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) B = 0)
    (hB : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => B p))) :
    let alpha := toH K nu z0 (kphi_scalar_native_oneform K (fun p => B p)) hB
    ∃ xi h : H K nu,
      scalarProjectionH K nu h = 0 ∧
      kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi (alpha - h) ∧
      (h, (0 : H K nu)) ∈ (minimalHessian K hnu z0 A hA hreg).graph := by
  let alpha := toH K nu z0 (kphi_scalar_native_oneform K (fun p => B p)) hB
  change ∃ xi h : H K nu, scalarProjectionH K nu h = 0 ∧
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi (alpha - h) ∧
    (h, (0 : H K nu)) ∈ (minimalHessian K hnu z0 A hA hreg).graph
  have hAlpha : scalarProjectionH K nu alpha = 0 := by
    dsimp only [alpha]
    rw [scalarProjectionH_toH]
    change toH K nu z0 (0 : NativeField K) _ = 0
    exact hp1_toH_zero K nu z0 _
  rcases hp1_project_actualGradientRange K hnu z0 A hA hreg
    hclosedRange alpha hAlpha with ⟨xi, h, hP, hweak, horth⟩
  have hweakRep := hweak
  rcases hweakRep with ⟨f, a, hf, ha, hfx, hae, hphysical⟩
  let b : (p : Complement K) → NativeOneForm K p := fun p => B p - a p
  have hb : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K b) := by
    change NativeMemL2 K nu z0
      (kphi_scalar_native_oneform K ((fun p => B p) - a))
    rw [hp4_oneform_sub K]
    exact hp4_nativeMemL2_sub K hnu z0 hB ha
  have hrep : toH K nu z0 (kphi_scalar_native_oneform K b) hb = h := by
    calc
      _ = toH K nu z0 (kphi_scalar_native_oneform K (fun p => B p)) hB -
          toH K nu z0 (kphi_scalar_native_oneform K a) ha := by
        have hfield : kphi_scalar_native_oneform K b =
            kphi_scalar_native_oneform K (fun p => B p) -
              kphi_scalar_native_oneform K a := by
          change kphi_scalar_native_oneform K ((fun p => B p) - a) =
            kphi_scalar_native_oneform K (fun p => B p) -
              kphi_scalar_native_oneform K a
          exact hp4_oneform_sub K (fun p => B p) a
        simpa only [← hfield] using
          hp4_toH_sub K hnu z0
            (kphi_scalar_native_oneform K (fun p => B p))
            (kphi_scalar_native_oneform K a) hB ha
      _ = h := by
        rw [hae]
        change alpha - (alpha - h) = h
        abel
  have hgraph : (h, (0 : H K nu)) ∈
      (minimalHessian K hnu z0 A hA hreg).graph := by
    apply kphi_harmonic_core_pairing_to_minimal_graph K hnu z0 A hA hreg hSA h
    intro v
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let ds := nativeSmoothD0 cov hcov v.val.1
    let cb := nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov v.val.2
    have hs := hp2_scalar_compact K hnu z0 v.val v.property
    have hbeta := hp2_oneform_component_compact K hnu z0 v.val v.property
    have hsL2 := hp2_scalar_memL2 K hnu z0 v.val.1 hs
    have hds := hp2_oneform_memL2 K hnu z0 ds
      (hp2_gradient_core_compact K hnu z0 A hA hreg v.val.1 hs)
    have hcb := hp2_oneform_memL2 K hnu z0 cb
      (hp2_curl_core_compact K hnu z0 A hA hreg v.val.2 hbeta)
    have hdPair : inner ℝ h
        (toH K nu z0 (kphi_scalar_native_oneform K (fun p => ds p)) hds) = 0 := by
      apply horth
      exact ⟨toH K nu z0 (nativeZeroForm K (fun p => v.val.1 p)) hsL2,
        hp2_compact_gradient_is_actual_weak K hnu z0 A hA hreg v.val.1 hs hsL2 hds⟩
    have hcAlpha := hp3_closed_smooth_annihilates_compact_curl
      K hnu z0 A hA hreg B hclosed hB v.val.2 hbeta
    have hcEta := hp3_actual_weak_annihilates_compact_curl
      K hnu z0 A hA hreg hflat xi (alpha - h) hweak v.val.2 hbeta
    change inner ℝ alpha
      (toH K nu z0 (kphi_scalar_native_oneform K (fun p => cb p)) hcb) = 0 at hcAlpha
    change inner ℝ (alpha - h)
      (toH K nu z0 (kphi_scalar_native_oneform K (fun p => cb p)) hcb) = 0 at hcEta
    have hcPair : inner ℝ h
        (toH K nu z0 (kphi_scalar_native_oneform K (fun p => cb p)) hcb) = 0 := by
      have heq : h = alpha - (alpha - h) := by abel
      rw [heq, inner_sub_left, hcAlpha, hcEta, sub_self]
    have hdIntegral : (∫ p, coloredCometric K nu z0 p (b p) (ds p)
        ∂patchedConeMeasure K nu) = 0 := by
      rw [← hrep, hp2_oneform_pairing K hnu z0 b (fun p => ds p) hb hds] at hdPair
      simpa only [nativeConeOneFormInner_eq_coloredCometric K hnu.ne' z0] using hdPair
    have hcIntegral : (∫ p, coloredCometric K nu z0 p (b p) (cb p)
        ∂patchedConeMeasure K nu) = 0 := by
      rw [← hrep, hp2_oneform_pairing K hnu z0 b (fun p => cb p) hb hcb] at hcPair
      simpa only [nativeConeOneFormInner_eq_coloredCometric K hnu.ne' z0] using hcPair
    have hv := hp4_core_pairing_from_two_integrals K hnu z0 A hA hreg b hb v
      hdIntegral hcIntegral
    simpa only [hrep] using hv
  exact ⟨xi, h, hP, hweak, hgraph⟩

theorem kphi_original_harmonic_projection :
∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (hSpatial : SpatialClosureAt m hm nu hnu) (z0 : Circle),
  (∀ (B : ConeSmoothOneForm (targetRepresentative m) HilbertSU2)
      (hclosed : nativeSmoothD1
        (hilbertNativeAdjointConnection (𝓡 3) ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2)) B = 0)
      (hB : NativeMemL2 (targetRepresentative m) (nu : ℝ) z0
        (kphi_scalar_native_oneform (targetRepresentative m) (fun p => B p))),
    let alpha := toH (targetRepresentative m) (nu : ℝ) z0
      (kphi_scalar_native_oneform (targetRepresentative m) (fun p => B p)) hB
    ∃ xi h : H (targetRepresentative m) (nu : ℝ),
      scalarProjectionH (targetRepresentative m) (nu : ℝ) h = 0 ∧
      kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
        ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth) xi (alpha - h) ∧
      (h, (0 : H (targetRepresentative m) (nu : ℝ))) ∈ (BaselineAt m hm nu hnu z0).graph) ∧
  ∀ lambda : birthTargetResidueInterval m,
    birthTargetLowerResidue m < lambda.val →
      (∀ (B : ConeSmoothOneForm (targetRepresentative m) HilbertSU2)
      (hclosed : nativeSmoothD1
        (hilbertNativeAdjointConnection (𝓡 3) (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)) B = 0)
      (hB : NativeMemL2 (targetRepresentative m) (nu : ℝ) z0
        (kphi_scalar_native_oneform (targetRepresentative m) (fun p => B p))),
    let alpha := toH (targetRepresentative m) (nu : ℝ) z0
      (kphi_scalar_native_oneform (targetRepresentative m) (fun p => B p)) hB
    ∃ xi h : H (targetRepresentative m) (nu : ℝ),
      scalarProjectionH (targetRepresentative m) (nu : ℝ) h = 0 ∧
      kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
        (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda) xi (alpha - h) ∧
      (h, (0 : H (targetRepresentative m) (nu : ℝ))) ∈ (MinimalAt m hm nu hnu z0 lambda).graph) ∧
      (∀ (B : ConeSmoothOneForm (targetRepresentative m) HilbertSU2)
      (hclosed : nativeSmoothD1
        (hilbertNativeAdjointConnection (𝓡 3) (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)) B = 0)
      (hB : NativeMemL2 (targetRepresentative m) (nu : ℝ) z0
        (kphi_scalar_native_oneform (targetRepresentative m) (fun p => B p))),
    let alpha := toH (targetRepresentative m) (nu : ℝ) z0
      (kphi_scalar_native_oneform (targetRepresentative m) (fun p => B p)) hB
    ∃ xi h : H (targetRepresentative m) (nu : ℝ),
      scalarProjectionH (targetRepresentative m) (nu : ℝ) h = 0 ∧
      kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
        (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val) xi (alpha - h) ∧
      (h, (0 : H (targetRepresentative m) (nu : ℝ))) ∈ (ReferenceAt m hm nu hnu z0 lambda).graph) := by
  intro m hm nu hnu hSpatial z0
  have hrange :=
    KnotHolonomy.ProofExecution20261021.Task0608OriginalD0ClosedRange.kphi_original_d0_range_closed
      m hm nu hnu hSpatial z0
  constructor
  · intro B hclosed hB
    exact kphi_harmonic_project_one
      (targetRepresentative m) hnu z0
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2
      (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (hSpatial z0).2.2.1 hrange.1 B hclosed hB
  · intro lambda hlambda
    constructor
    · intro B hclosed hB
      exact kphi_harmonic_project_one
        (targetRepresentative m) hnu z0
        (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
        ((hSpatial z0).2.2.2.2 lambda).2.2.1
        (hrange.2 lambda hlambda).1 B hclosed hB
    · intro B hclosed hB
      exact kphi_harmonic_project_one
        (targetRepresentative m) hnu z0
        (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetReferenceForm_flat m hm lambda.val)
        ((hSpatial z0).2.2.2.2 lambda).2.2.2
        (hrange.2 lambda hlambda).2 B hclosed hB

end KnotHolonomy.ProofExecution20261021.Task0608OriginalHarmonicProjection
