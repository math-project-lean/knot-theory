import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.ProofExecution20261021.SourcePhysicalDifferentialTransport
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertGauge
import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity
import KnotHolonomy.Dots.Development.SingularAnalysis.ExtendedColorGauge
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphDomain
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeSelfAdjoint
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Variable gauge transport for the original fixed three-dimensional native compact core.
The action uses the original patched cone measure and the original trace-Hilbert fibers.
The graph endpoint is the closure of the original compact Hessian graph. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Manifold MeasureTheory Bundle FiberBundle NormedSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development
open SphereIntegration ManifoldConnections GaugeGeometry ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence (birthPhaseAngle)
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.ProofExecution20261021
open SourceMarkedFamilyAlignment
open ChernSimonsFunctional SourcePhysicalDifferentialTransport
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261021.SourceNativeCollarGaugeTransport

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNativeCollarGaugeTransport.LAST.txt" "NG:01:VARIABLE_L2_NOT_PASS")
  Lean.logInfo "NG:01:VARIABLE_L2_NOT_PASS"

abbrev Gauge := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge

variable {K : Representative}

private def inverseGauge (G : Gauge K) : Gauge K :=
  KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv G

private theorem extendedGauge_inv_left (g : SU2) (u : RealForm) :
    extendedGauge g⁻¹ (extendedGauge g u) = u := by
  rw [← extendedGauge_mul, inv_mul_cancel, extendedGauge_one]

private theorem extendedGauge_inv_right (g : SU2) (u : RealForm) :
    extendedGauge g (extendedGauge g⁻¹ u) = u := by
  rw [← extendedGauge_mul, mul_inv_cancel, extendedGauge_one]

private def coefficientGauge (G : Gauge K) (p : Complement K) :
    RealForm →L[ℝ] RealForm :=
  (extendedGauge (G.val p)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem coefficientGauge_contMDiff (G : Gauge K) :
    ContMDiff (𝓡 3) 𝓘(ℝ, RealForm →L[ℝ] RealForm) ∞ (coefficientGauge G) := by
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ
  letI : FiniteDimensional ℝ HilbertSU2 :=
    FiniteDimensional.of_injective e₂.toLinearEquiv.toLinearMap e₂.injective
  let e₄ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)
  letI : FiniteDimensional ℝ RealForm :=
    FiniteDimensional.of_injective e₄.toLinearEquiv.toLinearMap e₄.injective
  apply (contMDiff_clm_apply_iff (I := 𝓡 3)).mpr
  intro w
  have he : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 4 → HilbertSU2) ∞
      (fun p => fun i => gaugeIsometry (G.val p) (w i)) := by
    apply contMDiff_pi_space.mpr
    intro i
    exact hilbertGauge_contMDiff (𝓡 3) G.val (fun _ => w i) G.property contMDiff_const
  apply (e₄.symm.contDiff.comp_contMDiff he).congr
  intro p
  apply PiLp.ext
  intro i
  rfl

private theorem coefficientGauge_memLp (nu : ℝ) (G : Gauge K)
    {f : Complement K → RealForm} (hf : MemLp f 2 (patchedConeMeasure K nu)) :
    MemLp (fun p => extendedGauge (G.val p) (f p)) 2 (patchedConeMeasure K nu) := by
  have hG : AEStronglyMeasurable (coefficientGauge G) (patchedConeMeasure K nu) :=
    (coefficientGauge_contMDiff G).continuous.aestronglyMeasurable
  have h := (ContinuousLinearMap.apply ℝ RealForm).aestronglyMeasurable_comp₂
    hf.aestronglyMeasurable hG
  refine hf.congr_norm ?_ (Filter.Eventually.of_forall fun p => (extendedGauge_norm _ _).symm)
  simpa only [ContinuousLinearMap.apply_apply, coefficientGauge, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h

private def l2GaugeMap (nu : ℝ) (G : Gauge K) (u : H K nu) : H K nu :=
  (coefficientGauge_memLp nu G (Lp.memLp u)).toLp (fun p => extendedGauge (G.val p) (u p))

private theorem l2GaugeMap_ae (nu : ℝ) (G : Gauge K) (u : H K nu) :
    (l2GaugeMap nu G u : Complement K → RealForm) =ᵐ[patchedConeMeasure K nu]
      fun p => extendedGauge (G.val p) (u p) :=
  (coefficientGauge_memLp nu G (Lp.memLp u)).coeFn_toLp

/-- The literal pointwise adjoint action on the original L² classes. -/
def l2Gauge (nu : ℝ) (G : Gauge K) : H K nu ≃ₗᵢ[ℝ] H K nu where
  toLinearEquiv :=
    { toFun := l2GaugeMap nu G
      invFun := l2GaugeMap nu (inverseGauge G)
      left_inv := by
        intro u
        apply Lp.ext
        filter_upwards [l2GaugeMap_ae nu G u,
          l2GaugeMap_ae nu (inverseGauge G) (l2GaugeMap nu G u)] with p hp hq
        rw [hq, hp]
        exact extendedGauge_inv_left (G.val p) (u p)
      right_inv := by
        intro u
        apply Lp.ext
        filter_upwards [l2GaugeMap_ae nu (inverseGauge G) u,
          l2GaugeMap_ae nu G (l2GaugeMap nu (inverseGauge G) u)] with p hp hq
        rw [hq, hp]
        exact extendedGauge_inv_right (G.val p) (u p)
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [l2GaugeMap_ae nu G (u + v), Lp.coeFn_add u v,
          l2GaugeMap_ae nu G u, l2GaugeMap_ae nu G v,
          Lp.coeFn_add (l2GaugeMap nu G u) (l2GaugeMap nu G v)] with p h₁ h₂ h₃ h₄ h₅
        change (u + v) p = u p + v p at h₂
        change (l2GaugeMap nu G u + l2GaugeMap nu G v) p =
          l2GaugeMap nu G u p + l2GaugeMap nu G v p at h₅
        rw [h₁, h₂, h₅, h₃, h₄, map_add]
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [l2GaugeMap_ae nu G (c • u), Lp.coeFn_smul c u,
          l2GaugeMap_ae nu G u, Lp.coeFn_smul c (l2GaugeMap nu G u)] with p h₁ h₂ h₃ h₄
        change (c • u) p = c • u p at h₂
        change (c • l2GaugeMap nu G u) p = c • l2GaugeMap nu G u p at h₄
        rw [h₁, h₂, h₄, h₃, map_smul] }
  norm_map' := by
    intro u
    have he : ∀ᵐ p ∂patchedConeMeasure K nu, ‖l2GaugeMap nu G u p‖ = ‖u p‖ := by
      filter_upwards [l2GaugeMap_ae nu G u] with p hp
      rw [hp, extendedGauge_norm]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

theorem l2Gauge_toLp (nu : ℝ) (G : Gauge K) (u : H K nu) :
    ∃ h : MemLp (fun p => extendedGauge (G.val p) (u p)) 2 (patchedConeMeasure K nu),
      l2Gauge nu G u = h.toLp (fun p => extendedGauge (G.val p) (u p)) :=
  ⟨coefficientGauge_memLp nu G (Lp.memLp u), rfl⟩

theorem l2Gauge_ae (nu : ℝ) (G : Gauge K) (u : H K nu) :
    (l2Gauge nu G u : Complement K → RealForm) =ᵐ[patchedConeMeasure K nu]
      fun p => extendedGauge (G.val p) (u p) :=
  l2GaugeMap_ae nu G u

theorem l2Gauge_symm_ae (nu : ℝ) (G : Gauge K) (u : H K nu) :
    ((l2Gauge nu G).symm u : Complement K → RealForm) =ᵐ[patchedConeMeasure K nu]
      fun p => extendedGauge (G.val p)⁻¹ (u p) :=
  l2GaugeMap_ae nu (inverseGauge G) u

theorem l2Gauge_add (nu : ℝ) (G : Gauge K) (u v : H K nu) :
    l2Gauge nu G (u + v) = l2Gauge nu G u + l2Gauge nu G v := map_add _ _ _

theorem l2Gauge_smul (nu : ℝ) (G : Gauge K) (c : ℝ) (u : H K nu) :
    l2Gauge nu G (c • u) = c • l2Gauge nu G u := map_smul _ _ _

theorem l2Gauge_norm (nu : ℝ) (G : Gauge K) (u : H K nu) :
    ‖l2Gauge nu G u‖ = ‖u‖ := (l2Gauge nu G).norm_map u

theorem l2Gauge_slot_ae (nu : ℝ) (G : Gauge K) (u : H K nu) (i : Fin 4) :
    (fun p => l2Gauge nu G u p i) =ᵐ[patchedConeMeasure K nu]
      fun p => gaugeIsometry (G.val p) (u p i) := by
  filter_upwards [l2Gauge_ae nu G u] with p hp
  exact (congrArg (fun w : RealForm => w i) hp).trans (extendedGauge_apply _ _ i)

/-- The actual fiberwise action on the original scalar and tangent covector. -/
def nativeGauge (G : Gauge K) (u : NativeField K) : NativeField K :=
  fun p => (gaugeIsometry (G.val p) (u p).1,
    (gaugeIsometry (G.val p)).toContinuousLinearEquiv.toContinuousLinearMap.comp (u p).2)

theorem nativeGauge_apply (G : Gauge K) (u : NativeField K) (p : Complement K) :
    nativeGauge G u p = (gaugeIsometry (G.val p) (u p).1,
      (gaugeIsometry (G.val p)).toContinuousLinearEquiv.toContinuousLinearMap.comp (u p).2) := rfl

theorem nativeGauge_coordinates (nu : ℝ) (z₀ : Circle) (G : Gauge K) (u : NativeField K) :
    fieldCoordinates K nu z₀ (nativeGauge G u) =
      fun p => extendedGauge (G.val p) (fieldCoordinates K nu z₀ u p) := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem nativeGauge_memL2 (nu : ℝ) (z₀ : Circle) (G : Gauge K) (u : NativeField K)
    (hu : NativeMemL2 K nu z₀ u) : NativeMemL2 K nu z₀ (nativeGauge G u) := by
  unfold NativeMemL2
  rw [nativeGauge_coordinates]
  exact coefficientGauge_memLp nu G hu

theorem l2Gauge_toH (nu : ℝ) (z₀ : Circle) (G : Gauge K) (u : NativeField K)
    (hu : NativeMemL2 K nu z₀ u) :
    l2Gauge nu G (toH K nu z₀ u hu) =
      toH K nu z₀ (nativeGauge G u) (nativeGauge_memL2 nu z₀ G u hu) := by
  apply Lp.ext
  filter_upwards [l2Gauge_ae nu G (toH K nu z₀ u hu), toH_ae K nu z₀ u hu,
    toH_ae K nu z₀ (nativeGauge G u) (nativeGauge_memL2 nu z₀ G u hu)] with p hp hq hr
  change l2Gauge nu G (toH K nu z₀ u hu) p = extendedGauge (G.val p) (toH K nu z₀ u hu p) at hp
  change toH K nu z₀ u hu p = fieldCoordinates K nu z₀ u p at hq
  change toH K nu z₀ (nativeGauge G u) (nativeGauge_memL2 nu z₀ G u hu) p =
    fieldCoordinates K nu z₀ (nativeGauge G u) p at hr
  rw [hp, hq, hr, nativeGauge_coordinates]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeCollarGaugeTransport.LAST.txt" "NG:02:SMOOTH_COMPACT_CORE_NOT_PASS")
  Lean.logInfo "NG:02:SMOOTH_COMPACT_CORE_NOT_PASS"

/-- Scalar action in the original trace-Hilbert coefficient. -/
def gaugeScalar (G : Gauge K) (s : ConeSmoothSection K HilbertSU2) :
    ConeSmoothSection K HilbertSU2 :=
  ⟨fun p => gaugeIsometry (G.val p) (s p),
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
      (hilbertGauge_contMDiff (𝓡 3) G.val s G.property
        ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 s).mp s.contMDiff))⟩

theorem gaugeScalar_apply (G : Gauge K) (s : ConeSmoothSection K HilbertSU2)
    (p : Complement K) : gaugeScalar G s p = gaugeIsometry (G.val p) (s p) := rfl

/-- The base tangent argument stays in its original tangent space. -/
def gaugeOneForm (G : Gauge K) (a : ConeSmoothOneForm K HilbertSU2) :
    ConeSmoothOneForm K HilbertSU2 := by
  refine ⟨fun p => (gaugeIsometry (G.val p)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (a p), ?_⟩
  apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
  have ha : ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff a z)).2
  exact hilbertGauge_contMDiff (𝓡 3).tangent (fun z : TangentBundle (𝓡 3) (Complement K) => G.val z.proj)
    (fun z => a z.proj z.2) (G.property.comp (Bundle.contMDiff_proj (TangentSpace (𝓡 3)))) ha

theorem gaugeOneForm_apply (G : Gauge K) (a : ConeSmoothOneForm K HilbertSU2)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    gaugeOneForm G a p v = gaugeIsometry (G.val p) (a p v) := rfl

private theorem gaugeIsometry_inv_left (g : SU2) (u : HilbertSU2) :
    gaugeIsometry g⁻¹ (gaugeIsometry g u) = u := (gaugeIsometry g).symm_apply_apply u

private theorem gaugeIsometry_inv_right (g : SU2) (u : HilbertSU2) :
    gaugeIsometry g (gaugeIsometry g⁻¹ u) = u := (gaugeIsometry g).apply_symm_apply u

def smoothGaugeAction (G : Gauge K) : SmoothExtended K ≃ₗ[ℝ] SmoothExtended K where
  toFun u := (gaugeScalar G u.1, gaugeOneForm G u.2)
  invFun u := (gaugeScalar (inverseGauge G) u.1, gaugeOneForm (inverseGauge G) u.2)
  left_inv u := by
    apply Prod.ext
    · apply ContMDiffSection.ext
      intro p
      exact gaugeIsometry_inv_left (G.val p) (u.1 p)
    · apply ContMDiffSection.ext
      intro p
      apply ContinuousLinearMap.ext
      intro v
      exact gaugeIsometry_inv_left (G.val p) (u.2 p v)
  right_inv u := by
    apply Prod.ext
    · apply ContMDiffSection.ext
      intro p
      exact gaugeIsometry_inv_right (G.val p) (u.1 p)
    · apply ContMDiffSection.ext
      intro p
      apply ContinuousLinearMap.ext
      intro v
      exact gaugeIsometry_inv_right (G.val p) (u.2 p v)
  map_add' u v := by
    apply Prod.ext
    · apply ContMDiffSection.ext
      intro p
      exact map_add (gaugeIsometry (G.val p)) (u.1 p) (v.1 p)
    · apply ContMDiffSection.ext
      intro p
      apply ContinuousLinearMap.ext
      intro w
      exact map_add (gaugeIsometry (G.val p)) (u.2 p w) (v.2 p w)
  map_smul' c u := by
    apply Prod.ext
    · apply ContMDiffSection.ext
      intro p
      exact map_smul (gaugeIsometry (G.val p)) c (u.1 p)
    · apply ContMDiffSection.ext
      intro p
      apply ContinuousLinearMap.ext
      intro w
      exact map_smul (gaugeIsometry (G.val p)) c (u.2 p w)

theorem smoothGaugeAction_apply (G : Gauge K) (u : SmoothExtended K) :
    smoothGaugeAction G u = (gaugeScalar G u.1, gaugeOneForm G u.2) := rfl

theorem smoothGaugeAction_native (G : Gauge K) (u : SmoothExtended K) :
    smoothNativeField K (smoothGaugeAction G u) = nativeGauge G (smoothNativeField K u) := rfl

theorem smoothGaugeAction_support (nu : ℝ) (z₀ : Circle) (G : Gauge K) (u : SmoothExtended K) :
    Function.support (fieldCoordinates K nu z₀ (smoothNativeField K (smoothGaugeAction G u))) =
      Function.support (fieldCoordinates K nu z₀ (smoothNativeField K u)) := by
  rw [smoothGaugeAction_native, nativeGauge_coordinates]
  ext p
  simp only [Function.mem_support]
  apply not_congr
  constructor
  · intro hp
    apply (extendedGauge (G.val p)).injective
    exact hp.trans ((extendedGauge (G.val p)).map_zero).symm
  · intro hp
    rw [hp, map_zero]

private theorem smoothGaugeAction_compact (nu : ℝ) (z₀ : Circle) (G : Gauge K)
    (u : SmoothExtended K) (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (smoothGaugeAction G u))) := by
  rw [hasCompactSupport_def, smoothGaugeAction_support]
  exact hasCompactSupport_def.mp hu

def compactGaugeAction (nu : ℝ) (z₀ : Circle) (G : Gauge K) :
    compactSmoothCore K nu z₀ ≃ₗ[ℝ] compactSmoothCore K nu z₀ where
  toFun u := ⟨smoothGaugeAction G u.val, smoothGaugeAction_compact nu z₀ G u.val u.property⟩
  invFun u := ⟨(smoothGaugeAction G).symm u.val,
    smoothGaugeAction_compact nu z₀ (inverseGauge G) u.val u.property⟩
  left_inv u := Subtype.ext ((smoothGaugeAction G).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((smoothGaugeAction G).apply_symm_apply u.val)
  map_add' u v := Subtype.ext (map_add (smoothGaugeAction G).toLinearMap u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (smoothGaugeAction G).toLinearMap c u.val)

theorem compactGaugeAction_val (nu : ℝ) (z₀ : Circle) (G : Gauge K)
    (u : compactSmoothCore K nu z₀) :
    (compactGaugeAction nu z₀ G u).val = smoothGaugeAction G u.val := rfl

theorem compactGaugeAction_toH {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) (G : Gauge K)
    (u : compactSmoothCore K nu z₀) :
    compactCoreToH K z₀ hnu (compactGaugeAction nu z₀ G u) =
      l2Gauge nu G (compactCoreToH K z₀ hnu u) := by
  exact (l2Gauge_toH nu z₀ G (smoothNativeField K u.val)
    (smoothNativeField_memL2 K hnu z₀ u.val u.property)).symm

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeCollarGaugeTransport.LAST.txt" "NG:03:NATIVE_DIFFERENTIALS_NOT_PASS")
  Lean.logInfo "NG:03:NATIVE_DIFFERENTIALS_NOT_PASS"

/-- The existing smooth gauge action read in the SmoothForm carrier. -/
def gaugeForm (A : SmoothForm K) (G : Gauge K) : SmoothForm K :=
  let B := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act G
    ⟨A.form, A.mem_su2, A.smooth⟩
  ⟨B.val, B.property.1, B.property.2⟩

theorem gaugeForm_form (A : SmoothForm K) (G : Gauge K) :
    (gaugeForm A G).form = manifoldGaugeTransform (𝓡 3) A.form G.val := rfl

private theorem connection_gauge_at (A : SmoothForm K) (G : Gauge K)
    (s : Complement K → HilbertSU2) (p : Complement K) (v : TangentSpace (𝓡 3) p)
    (hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) s p) :
    nativeConnection (gaugeForm A G) (fun q => gaugeIsometry (G.val q) (s q)) p v =
      gaugeIsometry (G.val p) (nativeConnection A s p v) :=
  hilbertNativeAdjointConnection_gauge_covariance (𝓡 3) A.form A.mem_su2 G.val
    (G.property.mdifferentiable (by simp)) s p v hs

theorem nativeD0_gauge (A : SmoothForm K) (G : Gauge K) (s : ConeSmoothSection K HilbertSU2) :
    nativeD0 (gaugeForm A G) (gaugeScalar G s) = gaugeOneForm G (nativeD0 A s) := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) (fun q => s q) p :=
    ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 s).mp s.contMDiff).mdifferentiableAt (by simp)
  exact connection_gauge_at A G s p v hs

theorem nativeD1_gauge (A : SmoothForm K) (G : Gauge K) (a : ConeSmoothOneForm K HilbertSU2)
    (p : Complement K) (u v : TangentSpace (𝓡 3) p) :
    nativeD1 (gaugeForm A G) (gaugeOneForm G a) p u v =
      gaugeIsometry (G.val p) (nativeD1 A a p u v) := by
  let E := EuclideanSpace ℝ (Fin 3)
  have ha := (nativeSmoothOneForm_evaluation_contMDiff a).mdifferentiable (by simp)
  have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) (fun q => a q (extend E u q)) p :=
    (mdifferentiableAt_trivial_section_iff (𝓡 3) HilbertSU2 _ p).mp
      (nativeOneForm_apply_mdifferentiableAt a ha (mdifferentiableAt_extend (𝓡 3) E u))
  have hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) (fun q => a q (extend E v q)) p :=
    (mdifferentiableAt_trivial_section_iff (𝓡 3) HilbertSU2 _ p).mp
      (nativeOneForm_apply_mdifferentiableAt a ha (mdifferentiableAt_extend (𝓡 3) E v))
  simp only [nativeD1, nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply_extend,
    gaugeOneForm_apply]
  rw [connection_gauge_at A G (fun q => a q (extend E v q)) p u hv,
      connection_gauge_at A G (fun q => a q (extend E u q)) p v hu]
  simp only [map_sub, E]

theorem nativeStarD1_gauge {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (a : ConeSmoothOneForm K HilbertSU2) :
    nativeSmoothHodgeD1 K hnu z₀ (nativeConnection (gaugeForm A G))
      (nativeConnection_contMDiff (gaugeForm A G)) (gaugeOneForm G a) =
    gaugeOneForm G (nativeSmoothHodgeD1 K hnu z₀ (nativeConnection A)
      (nativeConnection_contMDiff A) a) := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  simp only [gaugeOneForm_apply, nativeSmoothHodgeD1_apply, patchedConeHodgeTwo_apply,
    map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show nativeSmoothD1 (nativeConnection (gaugeForm A G)) (gaugeOneForm G a) p
      (patchedConeFrame K nu z₀ p (coneHodgeFirst i)) (patchedConeFrame K nu z₀ p (coneHodgeSecond i)) =
      gaugeIsometry (G.val p) (nativeSmoothD1 (nativeConnection A) a p
        (patchedConeFrame K nu z₀ p (coneHodgeFirst i))
        (patchedConeFrame K nu z₀ p (coneHodgeSecond i))) from nativeD1_gauge A G a p _ _]

theorem nativeDivergence_gauge {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (a : ConeSmoothOneForm K HilbertSU2) :
    coneSmoothCoordinateDivergence K hnu z₀ (nativeConnection (gaugeForm A G))
      (nativeConnection_contMDiff (gaugeForm A G)) (gaugeOneForm G a) =
    gaugeScalar G (coneSmoothCoordinateDivergence K hnu z₀ (nativeConnection A)
      (nativeConnection_contMDiff A) a) := by
  apply ContMDiffSection.ext
  intro p
  rw [coneSmoothCoordinateDivergence_apply, gaugeScalar_apply, coneSmoothCoordinateDivergence_apply,
    map_smul, map_sum]
  apply congrArg (fun w : HilbertSU2 => (nativeConeCoordinateDensity K nu z₀ p)⁻¹ • w)
  apply Finset.sum_congr rfl
  intro i _
  let s : ConeSmoothSection K HilbertSU2 :=
    coneSmoothSectionMultiply K (nativeConeCoordinateDensity K nu z₀)
      (nativeConeCoordinateDensity_contMDiff K hnu z₀)
      (coneSmoothOneFormEvaluate K (fun q => nativeConeRaisedCoordinate K nu z₀ q i)
        (nativeConeRaisedCoordinate_contMDiff K hnu z₀ i) a)
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) (fun q => s q) p :=
    ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 s).mp s.contMDiff).mdifferentiableAt (by simp)
  have hfun : (fun q => nativeConeCoordinateDensity K nu z₀ q •
      gaugeOneForm G a q (nativeConeRaisedCoordinate K nu z₀ q i)) =
      fun q => gaugeIsometry (G.val q) (s q) := by
    funext q
    change nativeConeCoordinateDensity K nu z₀ q •
      gaugeIsometry (G.val q) (a q (nativeConeRaisedCoordinate K nu z₀ q i)) =
      gaugeIsometry (G.val q) (nativeConeCoordinateDensity K nu z₀ q •
        a q (nativeConeRaisedCoordinate K nu z₀ q i))
    exact (map_smul (gaugeIsometry (G.val q)) _ _).symm
  rw [hfun]
  exact connection_gauge_at A G s p _ hs

theorem nativeHessian_gauge {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (u : SmoothExtended K) :
    nativeConeExtendedHessian K hnu z₀ (gaugeForm A G).form (gaugeForm A G).mem_su2
      (gaugeForm A G).smooth (smoothGaugeAction G u) =
    smoothGaugeAction G (nativeConeExtendedHessian K hnu z₀ A.form A.mem_su2 A.smooth u) := by
  change coneSmoothExtendedHessian K hnu z₀ (nativeConnection (gaugeForm A G))
      (nativeConnection_contMDiff (gaugeForm A G)) (smoothGaugeAction G u) =
    smoothGaugeAction G (coneSmoothExtendedHessian K hnu z₀ (nativeConnection A)
      (nativeConnection_contMDiff A) u)
  rw [coneSmoothExtendedHessian_apply, coneSmoothExtendedHessian_apply]
  apply Prod.ext
  · exact nativeDivergence_gauge hnu z₀ A G u.2
  · change -nativeD0 (gaugeForm A G) (gaugeScalar G u.1) +
      nativeSmoothHodgeD1 K hnu z₀ (nativeConnection (gaugeForm A G))
        (nativeConnection_contMDiff (gaugeForm A G)) (gaugeOneForm G u.2) =
      gaugeOneForm G (-nativeD0 A u.1 + nativeSmoothHodgeD1 K hnu z₀ (nativeConnection A)
        (nativeConnection_contMDiff A) u.2)
    rw [nativeD0_gauge, nativeStarD1_gauge]
    apply ContMDiffSection.ext
    intro p
    apply ContinuousLinearMap.ext
    intro v
    let a := nativeD0 A u.1
    let b := nativeSmoothHodgeD1 K hnu z₀ (nativeConnection A) (nativeConnection_contMDiff A) u.2
    change -gaugeIsometry (G.val p) (a p v) + gaugeIsometry (G.val p) (b p v) =
      gaugeIsometry (G.val p) (-(a p v) + b p v)
    rw [map_add, map_neg]

theorem compactHessian_gauge {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (u : compactSmoothCore K nu z₀) :
    compactCoreHessian K z₀ hnu (gaugeForm A G).form (gaugeForm A G).mem_su2
      (gaugeForm A G).smooth (compactGaugeAction nu z₀ G u) =
    compactGaugeAction nu z₀ G (compactCoreHessian K z₀ hnu A.form A.mem_su2 A.smooth u) :=
  Subtype.ext (nativeHessian_gauge hnu.ne' z₀ A G u.val)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeCollarGaugeTransport.LAST.txt" "NG:04:ACTUAL_GRAPHS_NOT_PASS")
  Lean.logInfo "NG:04:ACTUAL_GRAPHS_NOT_PASS"

private def pairGauge (nu : ℝ) (G : Gauge K) : H K nu × H K nu ≃ₜ H K nu × H K nu :=
  (l2Gauge nu G).toHomeomorph.prodCongr (l2Gauge nu G).toHomeomorph

private theorem compactGraph_gauge {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (x : H K nu × H K nu) :
    x ∈ compactHessianGraphSubmodule K z₀ hnu A.form A.mem_su2 A.smooth ↔
    pairGauge nu G x ∈ compactHessianGraphSubmodule K z₀ hnu (gaugeForm A G).form
      (gaugeForm A G).mem_su2 (gaugeForm A G).smooth := by
  let B := gaugeForm A G
  let J := compactCoreToH K z₀ hnu
  let T := compactGaugeAction nu z₀ G
  let DA := compactCoreHessian K z₀ hnu A.form A.mem_su2 A.smooth
  let DB := compactCoreHessian K z₀ hnu B.form B.mem_su2 B.smooth
  have hp (u : compactSmoothCore K nu z₀) :
      (J (T u), J (DB (T u))) = pairGauge nu G (J u, J (DA u)) := by
    apply Prod.ext
    · exact compactGaugeAction_toH hnu z₀ G u
    · change J (DB (T u)) = l2Gauge nu G (J (DA u))
      have h := compactHessian_gauge hnu z₀ A G u
      change DB (T u) = T (DA u) at h
      rw [h]
      exact compactGaugeAction_toH hnu z₀ G (DA u)
  change (∃ u : compactSmoothCore K nu z₀, (J u, J (DA u)) = x) ↔
    (∃ v : compactSmoothCore K nu z₀, (J v, J (DB v)) = pairGauge nu G x)
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨T u, hp u⟩
  · rintro ⟨v, hv⟩
    let u := T.symm v
    have hu : T u = v := T.apply_symm_apply v
    refine ⟨u, (pairGauge nu G).injective ?_⟩
    exact (hp u).symm.trans
      ((congrArg (fun w : compactSmoothCore K nu z₀ => (J w, J (DB w))) hu).trans hv)

theorem minimalGraph_gauge {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (x : H K nu × H K nu) :
    x ∈ (minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
    (l2Gauge nu G x.1, l2Gauge nu G x.2) ∈
      (minimalHessian K hnu z₀ (gaugeForm A G).form (gaugeForm A G).mem_su2
        (gaugeForm A G).smooth).graph := by
  let B := gaugeForm A G
  let e := pairGauge nu G
  let CA := compactHessianGraphSubmodule K z₀ hnu A.form A.mem_su2 A.smooth
  let CB := compactHessianGraphSubmodule K z₀ hnu B.form B.mem_su2 B.smooth
  have himage : e '' (CA : Set (H K nu × H K nu)) = (CB : Set (H K nu × H K nu)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (compactGraph_gauge hnu z₀ A G z).mp hz
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      apply (compactGraph_gauge hnu z₀ A G (e.symm y)).mpr
      change e (e.symm y) ∈ CB
      rwa [e.apply_symm_apply]
  have hclosure : e '' closure (CA : Set (H K nu × H K nu)) =
      closure (CB : Set (H K nu × H K nu)) := by
    rw [e.image_closure, himage]
  rw [minimalHessian_graph_submodule, minimalHessian_graph_submodule]
  change x ∈ (CA.topologicalClosure : Set (H K nu × H K nu)) ↔
    e x ∈ (CB.topologicalClosure : Set (H K nu × H K nu))
  rw [Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe, ← hclosure]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact (e.injective he) ▸ hy

private theorem mem_nativeWeakHessianGraph_iff_compact {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (x : H K nu × H K nu) :
    x ∈ nativeWeakHessianGraph K hnu z₀ A.form A.mem_su2 A.smooth ↔
    ∀ u : compactSmoothCore K nu z₀,
      ⟪x.2, compactCoreToH K z₀ hnu u⟫_ℝ =
      ⟪x.1, compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A.form A.mem_su2 A.smooth u)⟫_ℝ := by
  constructor
  · intro hx u
    exact hx u.val u.property
  · intro hx u hu
    exact hx ⟨u, hu⟩

private theorem weakTests_gauge {V C : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : V ≃ₗᵢ[ℝ] V) (T : C ≃ C) (J : C → V) (DA DB : C → C)
    (hJ : ∀ u, J (T u) = U (J u)) (hD : ∀ u, DB (T u) = T (DA u)) (x y : V) :
    (∀ u : C, ⟪y, J u⟫_ℝ = ⟪x, J (DA u)⟫_ℝ) ↔
      (∀ v : C, ⟪U y, J v⟫_ℝ = ⟪U x, J (DB v)⟫_ℝ) := by
  have htest (u : C) : (⟪U y, J (T u)⟫_ℝ = ⟪U x, J (DB (T u))⟫_ℝ) ↔
      (⟪y, J u⟫_ℝ = ⟪x, J (DA u)⟫_ℝ) := by
    rw [hD u, hJ u, hJ (DA u), U.inner_map_map, U.inner_map_map]
  constructor
  · intro h v
    let u := T.symm v
    have hu : T u = v := T.apply_symm_apply v
    have hv := (htest u).mpr (h u)
    rwa [hu] at hv
  · intro h u
    exact (htest u).mp (h (T u))

theorem maximalGraph_gauge {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (x : H K nu × H K nu) :
    x ∈ (maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
    (l2Gauge nu G x.1, l2Gauge nu G x.2) ∈
      (maximalHessian K hnu z₀ (gaugeForm A G).form (gaugeForm A G).mem_su2
        (gaugeForm A G).smooth).graph := by
  let B := gaugeForm A G
  let U := l2Gauge nu G
  let T := compactGaugeAction nu z₀ G
  let J := compactCoreToH K z₀ hnu
  let DA := compactCoreHessian K z₀ hnu A.form A.mem_su2 A.smooth
  let DB := compactCoreHessian K z₀ hnu B.form B.mem_su2 B.smooth
  change x ∈ ((maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth).graph : Set (H K nu × H K nu)) ↔
    (U x.1, U x.2) ∈ ((maximalHessian K hnu z₀ B.form B.mem_su2 B.smooth).graph : Set (H K nu × H K nu))
  rw [maximalHessian_graph, maximalHessian_graph, mem_nativeWeakHessianGraph_iff_compact hnu z₀ A,
    mem_nativeWeakHessianGraph_iff_compact hnu z₀ B]
  change (∀ u : compactSmoothCore K nu z₀, ⟪x.2, J u⟫_ℝ = ⟪x.1, J (DA u)⟫_ℝ) ↔
    (∀ v : compactSmoothCore K nu z₀, ⟪U x.2, J v⟫_ℝ = ⟪U x.1, J (DB v)⟫_ℝ)
  have hJ (u : compactSmoothCore K nu z₀) : J (T u) = U (J u) :=
    compactGaugeAction_toH hnu z₀ G u
  have hD (u : compactSmoothCore K nu z₀) : DB (T u) = T (DA u) :=
    compactHessian_gauge hnu z₀ A G u
  exact weakTests_gauge U T.toEquiv J DA DB hJ hD x.1 x.2

theorem ordinaryAdjointGraph_gauge {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (x : H K nu × H K nu) :
    x ∈ (minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth).adjoint.graph ↔
    (l2Gauge nu G x.1, l2Gauge nu G x.2) ∈
      (minimalHessian K hnu z₀ (gaugeForm A G).form (gaugeForm A G).mem_su2
        (gaugeForm A G).smooth).adjoint.graph := by
  rw [native_minimalHessian_adjoint_eq_maximal, native_minimalHessian_adjoint_eq_maximal]
  exact maximalGraph_gauge hnu z₀ A G x

/-- Isometry in the literal original maximum graph norm. -/
def minimalGraphGauge {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) (A : SmoothForm K) (G : Gauge K) :
    NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain K hnu z₀ (gaugeForm A G).form (gaugeForm A G).mem_su2 (gaugeForm A G).smooth where
  toLinearEquiv :=
    { toFun := fun x => ⟨(l2Gauge nu G x.val.1, l2Gauge nu G x.val.2),
        (minimalGraph_gauge hnu z₀ A G x.val).mp x.property⟩
      invFun := fun y => ⟨((l2Gauge nu G).symm y.val.1, (l2Gauge nu G).symm y.val.2), by
        apply (minimalGraph_gauge hnu z₀ A G _).mpr
        have he : (l2Gauge nu G ((l2Gauge nu G).symm y.val.1),
            l2Gauge nu G ((l2Gauge nu G).symm y.val.2)) = y.val :=
          Prod.ext ((l2Gauge nu G).apply_symm_apply _) ((l2Gauge nu G).apply_symm_apply _)
        rw [he]
        exact y.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact Prod.ext ((l2Gauge nu G).symm_apply_apply _) ((l2Gauge nu G).symm_apply_apply _)
      right_inv := by
        intro y
        apply Subtype.ext
        exact Prod.ext ((l2Gauge nu G).apply_symm_apply _) ((l2Gauge nu G).apply_symm_apply _)
      map_add' := by
        intro x y
        apply Subtype.ext
        exact Prod.ext (map_add (l2Gauge nu G) x.val.1 y.val.1)
          (map_add (l2Gauge nu G) x.val.2 y.val.2)
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact Prod.ext (map_smul (l2Gauge nu G) c x.val.1)
          (map_smul (l2Gauge nu G) c x.val.2) }
  norm_map' := by
    intro x
    change max ‖l2Gauge nu G x.val.1‖ ‖l2Gauge nu G x.val.2‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [l2Gauge_norm, l2Gauge_norm]

theorem minimalGraphGauge_pair {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (x : NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth) :
    (minimalGraphGauge hnu z₀ A G x).val = (l2Gauge nu G x.val.1, l2Gauge nu G x.val.2) := rfl

theorem minimalGraphGauge_value {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (x : NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth) :
    nativeGraphValue K hnu z₀ (gaugeForm A G).form (gaugeForm A G).mem_su2
      (gaugeForm A G).smooth (minimalGraphGauge hnu z₀ A G x) =
    l2Gauge nu G (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth x) := rfl

theorem minimalGraphGauge_output {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (x : NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth) :
    nativeGraphOutput K hnu z₀ (gaugeForm A G).form (gaugeForm A G).mem_su2
      (gaugeForm A G).smooth (minimalGraphGauge hnu z₀ A G x) =
    l2Gauge nu G (nativeGraphOutput K hnu z₀ A.form A.mem_su2 A.smooth x) := rfl

theorem minimalGraphGauge_norm {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (x : NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth) :
    ‖minimalGraphGauge hnu z₀ A G x‖ = max ‖nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth x‖
      ‖nativeGraphOutput K hnu z₀ A.form A.mem_su2 A.smooth x‖ :=
  ((minimalGraphGauge hnu z₀ A G).norm_map x).trans
    (norm_nativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth x)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeCollarGaugeTransport.LAST.txt" "NG:05:LITERAL_SOURCE_FAMILIES_NOT_PASS")
  Lean.logInfo "NG:05:LITERAL_SOURCE_FAMILIES_NOT_PASS"

private theorem referenceBeta_smooth (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    SourceOriginalCollarGaugeNormalization.BetaSmooth (targetReferenceBeta m hm omega) :=
  (targetReferenceBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const)

private theorem fullBeta_smooth (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    SourceOriginalCollarGaugeNormalization.BetaSmooth (targetFullNativeBeta m hm t) :=
  (targetFullNativeBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const)

private theorem familyBeta_smooth (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) :
    SourceOriginalCollarGaugeNormalization.BetaSmooth (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau) := by
  have hR := referenceBeta_smooth m hm lambda.val
  have hA := targetFullResidueBeta_contMDiff m hm lambda
  unfold SourceOriginalCollarGaugeNormalization.BetaSmooth at hR ⊢
  have h := hR.add ((contMDiff_const (c := 1 - chi tau)).mul (hA.sub hR))
  apply h.congr
  intro z
  rfl

def referenceGauge (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : Gauge (sourceRepresentative m) :=
  SourceOriginalCollarGaugeNormalization.smoothGauge m hm omega
    (targetReferenceBeta m hm omega) (referenceBeta_smooth m hm omega)

theorem referenceGauge_function (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    (referenceGauge m hm omega).val =
      SourceOriginalCollarGaugeNormalization.gaugeFunction m hm omega (targetReferenceBeta m hm omega) := rfl

theorem referenceGauge_form (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    gaugeForm (SourceNFScalarReadbackV2.sourceReferenceAF m hm omega) (referenceGauge m hm omega) =
      SourceOriginalCollarGaugeNormalization.referenceB m hm omega := rfl

theorem referenceGraph_transport (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceReferenceAF m hm omega
    let B := SourceOriginalCollarGaugeNormalization.referenceB m hm omega
    let U := l2Gauge nu (referenceGauge m hm omega)
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
      (U x.1, U x.2) ∈ (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).graph) ∧
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (maximalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
      (U x.1, U x.2) ∈ (maximalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).graph) ∧
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).adjoint.graph ↔
      (U x.1, U x.2) ∈ (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).adjoint.graph) := by
  let A := SourceNFScalarReadbackV2.sourceReferenceAF m hm omega
  let G := referenceGauge m hm omega
  exact ⟨minimalGraph_gauge hnu z₀ A G, maximalGraph_gauge hnu z₀ A G,
    ordinaryAdjointGraph_gauge hnu z₀ A G⟩

def referenceMinimalGraphGauge (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceReferenceAF m hm omega
    let B := SourceOriginalCollarGaugeNormalization.referenceB m hm omega
    NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth :=
  minimalGraphGauge hnu z₀ (SourceNFScalarReadbackV2.sourceReferenceAF m hm omega) (referenceGauge m hm omega)

theorem referenceMinimalGraphGauge_pair (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceReferenceAF m hm omega
    let U := l2Gauge nu (referenceGauge m hm omega)
    ∀ x : NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth,
      (referenceMinimalGraphGauge m hm omega hnu z₀ x).val = (U x.val.1, U x.val.2) :=
  fun _ => rfl

def fullNativeGauge (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) : Gauge (sourceRepresentative m) :=
  SourceOriginalCollarGaugeNormalization.smoothGauge m hm (birthPhaseAngle m t.val / (2 * Real.pi))
    (targetFullNativeBeta m hm t) (fullBeta_smooth m hm t)

theorem fullNativeGauge_function (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    (fullNativeGauge m hm t).val =
      SourceOriginalCollarGaugeNormalization.gaugeFunction m hm (birthPhaseAngle m t.val / (2 * Real.pi)) (targetFullNativeBeta m hm t) := rfl

theorem fullNativeGauge_form (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    gaugeForm (SourceNFScalarReadbackV2.sourceFullNativeAF m hm t) (fullNativeGauge m hm t) =
      SourceOriginalCollarGaugeNormalization.fullNativeB m hm t := rfl

theorem fullNativeGraph_transport (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceFullNativeAF m hm t
    let B := SourceOriginalCollarGaugeNormalization.fullNativeB m hm t
    let U := l2Gauge nu (fullNativeGauge m hm t)
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
      (U x.1, U x.2) ∈ (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).graph) ∧
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (maximalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
      (U x.1, U x.2) ∈ (maximalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).graph) ∧
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).adjoint.graph ↔
      (U x.1, U x.2) ∈ (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).adjoint.graph) := by
  let A := SourceNFScalarReadbackV2.sourceFullNativeAF m hm t
  let G := fullNativeGauge m hm t
  exact ⟨minimalGraph_gauge hnu z₀ A G, maximalGraph_gauge hnu z₀ A G,
    ordinaryAdjointGraph_gauge hnu z₀ A G⟩

def fullNativeMinimalGraphGauge (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceFullNativeAF m hm t
    let B := SourceOriginalCollarGaugeNormalization.fullNativeB m hm t
    NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth :=
  minimalGraphGauge hnu z₀ (SourceNFScalarReadbackV2.sourceFullNativeAF m hm t) (fullNativeGauge m hm t)

theorem fullNativeMinimalGraphGauge_pair (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceFullNativeAF m hm t
    let U := l2Gauge nu (fullNativeGauge m hm t)
    ∀ x : NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth,
      (fullNativeMinimalGraphGauge m hm t hnu z₀ x).val = (U x.val.1, U x.val.2) :=
  fun _ => rfl

def residueGauge (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) : Gauge (sourceRepresentative m) :=
  SourceOriginalCollarGaugeNormalization.smoothGauge m hm lambda.val
    (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda)) (targetFullResidueBeta_contMDiff m hm lambda)

theorem residueGauge_function (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    (residueGauge m hm lambda).val =
      SourceOriginalCollarGaugeNormalization.gaugeFunction m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda)) := rfl

theorem residueGauge_form (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    gaugeForm (SourceNFScalarReadbackV2.sourceResidueAF m hm lambda) (residueGauge m hm lambda) =
      SourceOriginalCollarGaugeNormalization.residueB m hm lambda := rfl

theorem residueGraph_transport (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceResidueAF m hm lambda
    let B := SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    let U := l2Gauge nu (residueGauge m hm lambda)
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
      (U x.1, U x.2) ∈ (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).graph) ∧
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (maximalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
      (U x.1, U x.2) ∈ (maximalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).graph) ∧
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).adjoint.graph ↔
      (U x.1, U x.2) ∈ (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).adjoint.graph) := by
  let A := SourceNFScalarReadbackV2.sourceResidueAF m hm lambda
  let G := residueGauge m hm lambda
  exact ⟨minimalGraph_gauge hnu z₀ A G, maximalGraph_gauge hnu z₀ A G,
    ordinaryAdjointGraph_gauge hnu z₀ A G⟩

def residueMinimalGraphGauge (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceResidueAF m hm lambda
    let B := SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth :=
  minimalGraphGauge hnu z₀ (SourceNFScalarReadbackV2.sourceResidueAF m hm lambda) (residueGauge m hm lambda)

theorem residueMinimalGraphGauge_pair (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceNFScalarReadbackV2.sourceResidueAF m hm lambda
    let U := l2Gauge nu (residueGauge m hm lambda)
    ∀ x : NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth,
      (residueMinimalGraphGauge m hm lambda hnu z₀ x).val = (U x.val.1, U x.val.2) :=
  fun _ => rfl

def familyGauge (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) : Gauge (sourceRepresentative m) :=
  SourceOriginalCollarGaugeNormalization.smoothGauge m hm lambda.val
    (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau) (familyBeta_smooth m hm lambda chi tau)

theorem familyGauge_function (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) :
    (familyGauge m hm lambda chi tau).val =
      SourceOriginalCollarGaugeNormalization.gaugeFunction m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau) := rfl

theorem familyGauge_form (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) :
    gaugeForm (SourceMarkedFamilyAlignment.fixedFamily m hm lambda chi tau) (familyGauge m hm lambda chi tau) =
      SourceOriginalCollarGaugeNormalization.familyB m hm lambda chi tau := rfl

theorem familyGraph_transport (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceMarkedFamilyAlignment.fixedFamily m hm lambda chi tau
    let B := SourceOriginalCollarGaugeNormalization.familyB m hm lambda chi tau
    let U := l2Gauge nu (familyGauge m hm lambda chi tau)
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
      (U x.1, U x.2) ∈ (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).graph) ∧
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (maximalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).graph ↔
      (U x.1, U x.2) ∈ (maximalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).graph) ∧
    (∀ x : H (sourceRepresentative m) nu × H (sourceRepresentative m) nu,
      x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth).adjoint.graph ↔
      (U x.1, U x.2) ∈ (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).adjoint.graph) := by
  let A := SourceMarkedFamilyAlignment.fixedFamily m hm lambda chi tau
  let G := familyGauge m hm lambda chi tau
  exact ⟨minimalGraph_gauge hnu z₀ A G, maximalGraph_gauge hnu z₀ A G,
    ordinaryAdjointGraph_gauge hnu z₀ A G⟩

def familyMinimalGraphGauge (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceMarkedFamilyAlignment.fixedFamily m hm lambda chi tau
    let B := SourceOriginalCollarGaugeNormalization.familyB m hm lambda chi tau
    NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth :=
  minimalGraphGauge hnu z₀ (SourceMarkedFamilyAlignment.fixedFamily m hm lambda chi tau) (familyGauge m hm lambda chi tau)

theorem familyMinimalGraphGauge_pair (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    let A := SourceMarkedFamilyAlignment.fixedFamily m hm lambda chi tau
    let U := l2Gauge nu (familyGauge m hm lambda chi tau)
    ∀ x : NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth,
      (familyMinimalGraphGauge m hm lambda chi tau hnu z₀ x).val = (U x.val.1, U x.val.2) :=
  fun _ => rfl

/- Exact whole types of the new Data. -/
#check (@Gauge :
  Representative → Type)
#check (@l2Gauge :
  ∀ {K : Representative} (nu : ℝ) (G : Gauge K),
    H K nu ≃ₗᵢ[ℝ] H K nu)
#check (@nativeGauge :
  ∀ {K : Representative} (G : Gauge K) (u : NativeField K),
    NativeField K)
#check (@gaugeScalar :
  ∀ {K : Representative} (G : Gauge K) (s : ConeSmoothSection K HilbertSU2),
    ConeSmoothSection K HilbertSU2)
#check (@gaugeOneForm :
  ∀ {K : Representative} (G : Gauge K) (a : ConeSmoothOneForm K HilbertSU2),
    ConeSmoothOneForm K HilbertSU2)
#check (@smoothGaugeAction :
  ∀ {K : Representative} (G : Gauge K),
    SmoothExtended K ≃ₗ[ℝ] SmoothExtended K)
#check (@compactGaugeAction :
  ∀ {K : Representative} (nu : ℝ) (z₀ : Circle) (G : Gauge K),
    compactSmoothCore K nu z₀ ≃ₗ[ℝ] compactSmoothCore K nu z₀)
#check (@gaugeForm :
  ∀ {K : Representative} (A : SmoothForm K) (G : Gauge K),
    SmoothForm K)
#check (@minimalGraphGauge :
  ∀ {K : Representative} {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) (A : SmoothForm K) (G : Gauge K),
    NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain K hnu z₀ (gaugeForm A G).form (gaugeForm A G).mem_su2 (gaugeForm A G).smooth)
#check (@referenceGauge :
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ),
    Gauge (sourceRepresentative m))
#check (@referenceMinimalGraphGauge :
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle),
    let A := SourceNFScalarReadbackV2.sourceReferenceAF m hm omega
    let B := SourceOriginalCollarGaugeNormalization.referenceB m hm omega
    NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth)
#check (@fullNativeGauge :
  ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm),
    Gauge (sourceRepresentative m))
#check (@fullNativeMinimalGraphGauge :
  ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle),
    let A := SourceNFScalarReadbackV2.sourceFullNativeAF m hm t
    let B := SourceOriginalCollarGaugeNormalization.fullNativeB m hm t
    NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth)
#check (@residueGauge :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m),
    Gauge (sourceRepresentative m))
#check (@residueMinimalGraphGauge :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle),
    let A := SourceNFScalarReadbackV2.sourceResidueAF m hm lambda
    let B := SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth)
#check (@familyGauge :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ),
    Gauge (sourceRepresentative m))
#check (@familyMinimalGraphGauge :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle),
    let A := SourceMarkedFamilyAlignment.fixedFamily m hm lambda chi tau
    let B := SourceOriginalCollarGaugeNormalization.familyB m hm lambda chi tau
    NativeGraphDomain (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth ≃ₗᵢ[ℝ]
      NativeGraphDomain (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeCollarGaugeTransport.LAST.txt" "NG:06:SOURCE_EOF_NOT_PASS")
  Lean.logInfo "NG:06:SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.SourceNativeCollarGaugeTransport
