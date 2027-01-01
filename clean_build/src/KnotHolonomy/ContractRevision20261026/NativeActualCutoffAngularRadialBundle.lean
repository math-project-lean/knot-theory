import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSupportBundle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Exact two-body assembly of the actual cutoff-angular form and the actual
same-Q radial deformation. Every original post-import byte, namespace,
proof body, 68 public guards and two default resource scopes is retained.
The external project parent is the actual genuine support66 source003.
This is ONE fresh owner candidate. No standalone component or wrapper alias
is installed or credited. Original creation-time comments remain intact;
the assembly state supplies the actual parent/diagnostic status.

The arbitrary E transport, Hermitian rank-one projection, actual reduction,
joint Raw, Euler/intersection and full original contract remain separate.
-/

/- Frozen original body 01: KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm -/
section

/-!
An actual cutoff and angular one-form for the SAME G, quotient, realization,
final normal charts, and corrected plus-sign connection.  The cutoff is an
actual smooth real bump with inner radius rho/4 and outer radius rho/2, where
rho is the actual uniform radius already constructed from the compact middle
and both original noncompact ends.  No new normal realization or end radius
is chosen.  The original contract quantifies this cutoff; it does not supply
a declaration named `cutoffRadial`.

The arbitrary chart-index choice below is eliminated by the ACTUAL overlap
identity.  Joint regularity is proved on the tangent bundle.  The ambient
support closure is controlled by the ACTUAL closed disk image, before any
normal reduction is constructed.  No E reduction, Raw record, Thom/Euler
identity, or intersection theorem is asserted here.

Active research candidate.  The support66 import is awaiting qualification
when this source is written.  No native execution or completion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeNormalAngularCartan NativeConeMetricNormalBounds
open NativeLiteralConePositiveTensor NativeLiteralConeLocalMetric
open NativeOriginalEndMetricCutoff NativeGivenGeometryChartConeMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalSmoothInverse NativeActualRelativeGaugedNormalCharts
open NativeActualRelativeNormalRadius NativeActualUniformNormalSupport
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualPreferredConeOverlap
open NativeActualStrongInnerEndAmbientNeighborhood NativeActualFinalConeMetricData

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularCutoffBump,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularCutoff,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularCutoff_contDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularCutoff_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularCutoff_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularCutoff_nonzero_lt,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularCutoff_properties,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularModelCovector,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularModelCovector_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularModelCovector_contDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularAmbientCovector,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularAmbientCovector_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularAmbientCovector_overlap,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularAmbientCovector_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularChartForm,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularChartForm_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularChartForm_overlap,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularChartForm_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_eq_chart,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_eq_zero_of_no_chart,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualPreferredChart_ambientRadius,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularChartForm_eq_zero_of_cutoff,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_nonzero_mem,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularClosedHalfDisk_subset_openDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularAmbientSupport,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularAmbientSupport_subset,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularAmbientSupport_closure_subset_closedDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularAmbientSupport_closure_subset_openDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularAmbientSupport_closure_subset_core,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_zero_off_closedDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_zero_off_openDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_coefficients_contDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_finalChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_metricData,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularNeighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularNeighborhood_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularNeighborhood_subset_finalCharts,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularNeighborhood_closure_subset_core,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualAngularNeighborhood_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_zero_off_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm.actualCutoffAngularForm_support_closure
  ] do
    if env.contains name then
      throwError "Actual cutoff-angular declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm

variable {K : Representative} {d : ImmersedDisk K}

/-- A specific scalar bump from the already constructed actual radius. -/
def actualAngularCutoffBump (G : Geometry d) : ContDiffBump (0 : ℝ) where
  rIn := actualUniformNormalRadius G / 4
  rOut := actualUniformNormalRadius G / 2
  rIn_pos := div_pos (actualUniformNormalRadius_properties G).1 (by norm_num)
  rIn_lt_rOut := by linarith [(actualUniformNormalRadius_properties G).1]

def actualAngularCutoff (G : Geometry d) : ℝ → ℝ := actualAngularCutoffBump G

theorem actualAngularCutoff_contDiff (G : Geometry d) :
    ContDiff ℝ ∞ (actualAngularCutoff G) :=
  (actualAngularCutoffBump G).contDiff

theorem actualAngularCutoff_one (G : Geometry d) (x : ℝ)
    (hx : 0 ≤ x) (hxr : x ≤ actualUniformNormalRadius G / 4) :
    actualAngularCutoff G x = 1 := by
  apply (actualAngularCutoffBump G).one_of_mem_closedBall
  change dist x 0 ≤ actualUniformNormalRadius G / 4
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx] using hxr

theorem actualAngularCutoff_zero (G : Geometry d) (x : ℝ)
    (hx : actualUniformNormalRadius G / 2 ≤ x) : actualAngularCutoff G x = 0 := by
  apply (actualAngularCutoffBump G).zero_of_le_dist
  change actualUniformNormalRadius G / 2 ≤ dist x 0
  have hx0 : 0 ≤ x := (half_pos (actualUniformNormalRadius_properties G).1).le.trans hx
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx0] using hx

theorem actualAngularCutoff_nonzero_lt (G : Geometry d) (x : ℝ)
    (hx : actualAngularCutoff G x ≠ 0) : x < actualUniformNormalRadius G / 2 := by
  by_contra h
  exact hx (actualAngularCutoff_zero G x (le_of_not_gt h))

theorem actualAngularCutoff_properties (G : Geometry d) :
    ContDiff ℝ ∞ (actualAngularCutoff G) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 ≤ x → x ≤ r → actualAngularCutoff G x = 1) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, r ≤ x → actualAngularCutoff G x = 0) := by
  refine ⟨actualAngularCutoff_contDiff G, ?_, ?_⟩
  · exact ⟨actualUniformNormalRadius G / 4,
      div_pos (actualUniformNormalRadius_properties G).1 (by norm_num),
      actualAngularCutoff_one G⟩
  · exact ⟨actualUniformNormalRadius G / 2,
      half_pos (actualUniformNormalRadius_properties G).1, actualAngularCutoff_zero G⟩

/-- The literal original angular covector and the actual corrected connection. -/
def actualAngularModelCovector (G : Geometry d) (s : Surface d) (z : Model 4) :
    Model 4 →L[ℝ] ℝ :=
  actualAngularCutoff G (normalRadius z) •
    literalConnectionAngularCovector (actualRelativeConnectionWholeModel G s) z

theorem actualAngularModelCovector_apply (G : Geometry d) (s : Surface d)
    (z v : Model 4) :
    actualAngularModelCovector G s z v = actualAngularCutoff G (normalRadius z) *
      (angularCoefficient z v +
        actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v)) := by
  change actualAngularCutoff G (normalRadius z) *
    literalConnectionAngularCovector (actualRelativeConnectionWholeModel G s) z v = _
  rw [literalConnectionAngularCovector_apply]

/-- Joint point/vector smoothness is proved from the literal off-axis formula. -/
theorem actualAngularModelCovector_contDiffAt (G : Geometry d) (s : Surface d)
    (z v : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 =>
      actualAngularModelCovector G s p.1 p.2) (z, v) := by
  have hzc (i : Fin 4) : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => p.1 i) (z, v) :=
    ((coordinateProjection i).contDiff.comp contDiff_fst).contDiffAt
  have hvc (i : Fin 4) : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => p.2 i) (z, v) :=
    ((coordinateProjection i).contDiff.comp contDiff_snd).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => (p.1 2)^2 + (p.1 3)^2) (z, v) :=
    ((hzc 2).pow 2).add ((hzc 3).pow 2)
  have hR : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => normalRadius p.1) (z, v) :=
    hd.sqrt (normal_square_ne_zero z hz)
  have ht : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => angularCoefficient p.1 p.2) (z, v) :=
    (((hzc 2).mul (hvc 3)).sub ((hzc 3).mul (hvc 2))).div hd
      (normal_square_ne_zero z hz)
  have hX : ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => baseCoordinates p.1) := by
    simpa only [Function.comp_def, baseProjection_apply] using
      baseProjection.contDiff.comp
        (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Model 4 × Model 4 → Model 4))
  have hV : ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => baseCoordinates p.2) := by
    simpa only [Function.comp_def, baseProjection_apply] using
      baseProjection.contDiff.comp
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Model 4 × Model 4 → Model 4))
  have hc : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 =>
      actualRelativeConnectionWholeModel G s (baseCoordinates p.1) (baseCoordinates p.2))
      (z, v) :=
    (((actualRelativeConnectionWholeModel_contDiff G s).comp hX).clm_apply hV).contDiffAt
  have h := ((actualAngularCutoff_contDiff G).contDiffAt.comp (z, v) hR).mul (ht.add hc)
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun p => actualAngularModelCovector_apply G s p.1 p.2)

/-- The original ambient tangent is pulled back by the actual inverse chart derivative. -/
def actualAngularAmbientCovector (G : Geometry d) (s : Surface d) (x : Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) x →L[ℝ] ℝ := by
  letI := G.ambientCharts
  exact (actualAngularModelCovector G s
    ((actualPreferredRestrictedNormalChart G s).chart.symm x)).comp
      (actualPreferredConeInverseDerivative G s x)

theorem actualAngularAmbientCovector_apply (G : Geometry d) (s : Surface d) (x : Ambient d) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) x,
      actualAngularAmbientCovector G s x v =
        actualAngularModelCovector G s
          ((actualPreferredRestrictedNormalChart G s).chart.symm x)
          (actualPreferredConeInverseDerivative G s x v) := by
  letI := G.ambientCharts
  intro v
  rfl

/-- Exact choice independence uses the genuine full-derivative overlap law. -/
theorem actualAngularAmbientCovector_overlap (G : Geometry d) (s t : Surface d)
    (x : Ambient d)
    (hs : x ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
    (ht : x ∈ (actualPreferredRestrictedNormalChart G t).chart.target)
    (hn : x ∉ range (surfaceMap d)) :
    letI := G.ambientCharts
    actualAngularAmbientCovector G t x = actualAngularAmbientCovector G s x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualPreferredRestrictedNormalChart G s
  let D := actualPreferredRestrictedNormalChart G t
  let F := actualPreferredConeTransition G s t
  let z := C.chart.symm x
  have hz : z ∈ C.chart.source := C.chart.map_target hs
  have hzt : C.chart z ∈ D.chart.target := by rwa [C.chart.right_inv hs]
  have hFz : F z = D.chart.symm x := by
    change D.chart.symm (C.chart (C.chart.symm x)) = D.chart.symm x
    rw [C.chart.right_inv hs]
  have hnonzero : ¬ (z 2 = 0 ∧ z 3 = 0) := by
    intro h
    have hp := (C.surface_iff z hz).mpr h
    rw [C.chart.right_inv hs] at hp
    exact hn hp
  ext v
  rw [actualAngularAmbientCovector_apply, actualAngularAmbientCovector_apply,
    actualAngularModelCovector_apply, actualAngularModelCovector_apply,
    actualPreferredConeInverseDerivative_transition G s t x hs ht v, ← hFz]
  exact actualPreferredCone_cutoff_angular_overlap G (actualAngularCutoff G) s t z
    hz hzt hnonzero (actualPreferredConeInverseDerivative G s x v)

/-- Actual ambient joint smoothness follows from the smooth inverse-chart tangent map. -/
theorem actualAngularAmbientCovector_contMDiffAt (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : TangentBundle (𝓡 4) (Ambient d))
      (_hq : q.proj ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
      (_hn : q.proj ∉ range (surfaceMap d)),
      ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞
        (fun v : TangentBundle (𝓡 4) (Ambient d) =>
          actualAngularAmbientCovector G s v.proj v.2) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q hq hn
  let C := actualPreferredRestrictedNormalChart G s
  let U := C.chart.target
  let f := C.chart.symm
  have hU : IsOpen U := C.chart.open_target
  have hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ f U := C.smooth_inverse
  have hproj : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun v : TangentBundle (𝓡 4) (Ambient d) => v.proj) := contMDiff_proj _
  have hTU : IsOpen {v : TangentBundle (𝓡 4) (Ambient d) | v.proj ∈ U} :=
    hU.preimage hproj.continuous
  have hT : ContMDiffAt (𝓡 4).tangent (𝓘(ℝ, Model 4)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, Model 4) f) q := by
    have hTW := ((hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn)
      q hq).contMDiffAt (hTU.mem_nhds hq)
    apply hTW.congr_of_eventuallyEq
    filter_upwards [hTU.mem_nhds hq] with v hv
    have hfv : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) f v.proj :=
      ((hf v.proj hv).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hU.mem_nhds hv)
    exact (tangentMapWithin_eq_tangentMap (I := 𝓡 4) (I' := 𝓘(ℝ, Model 4))
      (f := f) (s := U) (p := v) (hU.uniqueMDiffOn v.proj hv) hfv).symm
  have hx : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun v : TangentBundle (𝓡 4) (Ambient d) => f v.proj) q :=
    (hf.contMDiffAt (hU.mem_nhds hq)).comp q (hproj q)
  have hv : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun v : TangentBundle (𝓡 4) (Ambient d) =>
        actualPreferredConeInverseDerivative G s v.proj v.2) q :=
    (contMDiff_snd_tangentBundle_modelSpace (Model 4) 𝓘(ℝ, Model 4) (n := ∞)).contMDiffAt.comp q hT
  have hnonzero : ¬ (f q.proj 2 = 0 ∧ f q.proj 3 = 0) := by
    intro h
    have hp := (C.surface_iff (f q.proj) (C.chart.map_target hq)).mpr h
    rw [C.chart.right_inv hq] at hp
    exact hn hp
  have h := (actualAngularModelCovector_contDiffAt G s (f q.proj)
    (actualPreferredConeInverseDerivative G s q.proj q.2) hnonzero).contMDiffAt.comp q
      (hx.prodMk_space hv)
  have hfun :
      (fun v : TangentBundle (𝓡 4) (Ambient d) =>
        actualAngularAmbientCovector G s v.proj v.2) =
      (fun v : TangentBundle (𝓡 4) (Ambient d) =>
        actualAngularModelCovector G s
          ((actualPreferredRestrictedNormalChart G s).chart.symm v.proj)
          (actualPreferredConeInverseDerivative G s v.proj v.2)) := by
    funext v
    exact actualAngularAmbientCovector_apply G s v.proj v.2
  rw [hfun]
  exact h

/-- Pull back through the ORIGINAL complement inclusion, without a new tangent norm. -/
def actualAngularChartForm (G : Geometry d) (s : Surface d) (q : Complement G) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) q →L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualAngularAmbientCovector G s q.val).comp
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q)

theorem actualAngularChartForm_apply (G : Geometry d) (s : Surface d) (q : Complement G) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualAngularChartForm G s q v = actualAngularModelCovector G s
        ((actualPreferredRestrictedNormalChart G s).chart.symm q.val)
        (actualPreferredConeInverseDerivative G s q.val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rfl

theorem actualAngularChartForm_overlap (G : Geometry d) (s t : Surface d)
    (q : Complement G)
    (hs : q.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
    (ht : q.val ∈ (actualPreferredRestrictedNormalChart G t).chart.target) :
    letI := G.ambientCharts
    actualAngularChartForm G t q = actualAngularChartForm G s q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  unfold actualAngularChartForm
  rw [actualAngularAmbientCovector_overlap G s t q.val hs ht q.property]

theorem actualAngularChartForm_contMDiffAt (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : TangentBundle (𝓡 4) (Complement G))
      (_hq : q.proj.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target),
      ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞
        (fun v : TangentBundle (𝓡 4) (Complement G) =>
          actualAngularChartForm G s v.proj v.2) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q hq
  have hinc : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : Complement G → Ambient d) :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)
  have hT := hinc.contMDiff_tangentMap (m := ∞) (by simp)
  have h := (actualAngularAmbientCovector_contMDiffAt G s
    (tangentMap (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q)
    hq q.proj.property).comp q hT.contMDiffAt
  exact h

/-- A concrete global form: choose an actual covering chart where one exists,
and use zero elsewhere. Choice-independence and smoothness are proved below. -/
def actualCutoffAngularForm (G : Geometry d) (q : Complement G) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) q →L[ℝ] ℝ := by
  classical
  letI := G.ambientCharts
  exact if h : ∃ s : Surface d,
      q.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target then
    actualAngularChartForm G (Classical.choose h) q else 0

theorem actualCutoffAngularForm_eq_chart (G : Geometry d) (s : Surface d)
    (q : Complement G)
    (hq : q.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target) :
    letI := G.ambientCharts
    actualCutoffAngularForm G q = actualAngularChartForm G s q := by
  classical
  letI := G.ambientCharts
  have h : ∃ t : Surface d,
      q.val ∈ (actualPreferredRestrictedNormalChart G t).chart.target := ⟨s, hq⟩
  unfold actualCutoffAngularForm
  rw [dif_pos h]
  exact actualAngularChartForm_overlap G s (Classical.choose h) q hq (Classical.choose_spec h)

theorem actualCutoffAngularForm_eq_zero_of_no_chart (G : Geometry d) (q : Complement G)
    (hq : ¬ ∃ s : Surface d,
      q.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target) :
    letI := G.ambientCharts
    actualCutoffAngularForm G q = 0 := by
  classical
  letI := G.ambientCharts
  unfold actualCutoffAngularForm
  rw [dif_neg hq]

/-- On the actual target, the unchanged chart radius is the same intrinsic radius. -/
theorem actualPreferredChart_ambientRadius (G : Geometry d) (s : Surface d)
    (x : Ambient d) (hx : x ∈ (actualPreferredRestrictedNormalChart G s).chart.target) :
    actualAmbientNormalRadius G x =
      normalRadius ((actualPreferredRestrictedNormalChart G s).chart.symm x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let C := actualPreferredRestrictedNormalChart G s
  let z := C.chart.symm x
  have hz : z ∈ (actualRelativeGaugedNormalChart G s).chart.source :=
    ((actualPreferredRestrictedNormalChart_source G s z).mp (C.chart.map_target hx)).1
  have h := actualAmbientNormalRadius_chart G s z hz
  change actualAmbientNormalRadius G (C.chart z) = normalRadius z at h
  rwa [C.chart.right_inv hx] at h

theorem actualAngularChartForm_eq_zero_of_cutoff (G : Geometry d) (s : Surface d)
    (q : Complement G)
    (hchi : actualAngularCutoff G
      (normalRadius ((actualPreferredRestrictedNormalChart G s).chart.symm q.val)) = 0) :
    letI := G.ambientCharts
    actualAngularChartForm G s q = 0 := by
  letI := G.ambientCharts
  ext v
  have h := actualAngularChartForm_apply G s q v
  rw [actualAngularModelCovector_apply, hchi, zero_mul] at h
  exact h

/-- Every nonzero value lies in the actual open disk of radius rho/2. -/
theorem actualCutoffAngularForm_nonzero_mem (G : Geometry d) (q : Complement G) :
    letI := G.ambientCharts
    actualCutoffAngularForm G q ≠ 0 →
      q.val ∈ actualNormalOpenDiskImage G (actualUniformNormalRadius G / 2) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hne
  have hex : ∃ s : Surface d,
      q.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target := by
    by_contra h
    exact hne (actualCutoffAngularForm_eq_zero_of_no_chart G q h)
  obtain ⟨s, hs⟩ := hex
  have hchi : actualAngularCutoff G
      (normalRadius ((actualPreferredRestrictedNormalChart G s).chart.symm q.val)) ≠ 0 := by
    intro h
    exact hne ((actualCutoffAngularForm_eq_chart G s q hs).trans
      (actualAngularChartForm_eq_zero_of_cutoff G s q h))
  refine ⟨actualPreferredRestrictedNormalChart_target_subset_realization G s hs, ?_⟩
  change actualAmbientNormalRadius G q.val < actualUniformNormalRadius G / 2
  rw [actualPreferredChart_ambientRadius G s q.val hs]
  exact actualAngularCutoff_nonzero_lt G _ hchi

/-- The actual closed outer cutoff disk lies inside the actual open rho disk. -/
theorem actualAngularClosedHalfDisk_subset_openDisk (G : Geometry d) :
    actualNormalClosedDiskImage G (actualUniformNormalRadius G / 2) ⊆
      actualNormalOpenDiskImage G (actualUniformNormalRadius G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hr := (actualUniformNormalRadius_properties G).1
  have hhalf : actualUniformNormalRadius G / 2 ≤ actualUniformNormalRadius G := by linarith
  rintro x ⟨q, hq, rfl⟩
  have hsource := (actualNormalClosedDisk_subset_strongNormalCore G _ hhalf hq).1
  refine ⟨(actualRelativeNormalHomeomorph G).map_source hsource, ?_⟩
  change actualAmbientNormalRadius G (actualRelativeNormalHomeomorph G q) <
    actualUniformNormalRadius G
  rw [actualAmbientNormalRadius_realization G q hsource]
  exact lt_of_le_of_lt hq (half_lt_self hr)

/-- The ambient image of the actual nonzero section, not a claimed compact support. -/
def actualCutoffAngularAmbientSupport (G : Geometry d) : Set (Ambient d) := by
  letI := G.ambientCharts
  exact (Subtype.val : Complement G → Ambient d) '' {q | actualCutoffAngularForm G q ≠ 0}

theorem actualCutoffAngularAmbientSupport_subset (G : Geometry d) :
    actualCutoffAngularAmbientSupport G ⊆
      actualNormalOpenDiskImage G (actualUniformNormalRadius G / 2) := by
  letI := G.ambientCharts
  rintro x ⟨q, hq, rfl⟩
  exact actualCutoffAngularForm_nonzero_mem G q hq

theorem actualCutoffAngularAmbientSupport_closure_subset_closedDisk (G : Geometry d) :
    closure (actualCutoffAngularAmbientSupport G) ⊆
      actualNormalClosedDiskImage G (actualUniformNormalRadius G / 2) := by
  have hr := (actualUniformNormalRadius_properties G).1
  apply closure_minimal
  · exact (actualCutoffAngularAmbientSupport_subset G).trans
      (actualNormalOpenDiskImage_subset_closedImage G _)
  · exact actualNormalClosedDiskImage_isClosed G _ (by linarith)

theorem actualCutoffAngularAmbientSupport_closure_subset_openDisk (G : Geometry d) :
    closure (actualCutoffAngularAmbientSupport G) ⊆
      actualNormalOpenDiskImage G (actualUniformNormalRadius G) :=
  (actualCutoffAngularAmbientSupport_closure_subset_closedDisk G).trans
    (actualAngularClosedHalfDisk_subset_openDisk G)

theorem actualCutoffAngularAmbientSupport_closure_subset_core (G : Geometry d) :
    closure (actualCutoffAngularAmbientSupport G) ⊆
      (actualStrongInnerEndAmbientCore G : Set (Ambient d)) := by
  have hr := (actualUniformNormalRadius_properties G).1
  exact (actualCutoffAngularAmbientSupport_closure_subset_closedDisk G).trans
    (actualNormalClosedDiskImage_subset_strongAmbientCore G _ (by linarith))

theorem actualCutoffAngularForm_zero_off_closedDisk (G : Geometry d) (q : Complement G)
    (hq : q.val ∉ actualNormalClosedDiskImage G (actualUniformNormalRadius G / 2)) :
    letI := G.ambientCharts
    actualCutoffAngularForm G q = 0 := by
  letI := G.ambientCharts
  by_contra h
  exact hq ((actualNormalOpenDiskImage_subset_closedImage G _)
    (actualCutoffAngularForm_nonzero_mem G q h))

theorem actualCutoffAngularForm_zero_off_openDisk (G : Geometry d) (q : Complement G)
    (hq : q.val ∉ actualNormalOpenDiskImage G (actualUniformNormalRadius G)) :
    letI := G.ambientCharts
    actualCutoffAngularForm G q = 0 := by
  letI := G.ambientCharts
  apply actualCutoffAngularForm_zero_off_closedDisk G q
  exact fun h => hq (actualAngularClosedHalfDisk_subset_openDisk G h)

/-- Full joint smoothness, including across the outside of the realization.
There the actual closed support disk supplies an open zero neighborhood. -/
theorem actualCutoffAngularForm_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun v : TangentBundle (𝓡 4) (Complement G) =>
        actualCutoffAngularForm G v.proj v.2) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q
  have hc : Continuous (fun v : TangentBundle (𝓡 4) (Complement G) => v.proj.val) :=
    continuous_subtype_val.comp
      (FiberBundle.continuous_proj (Model 4)
        (TangentSpace (𝓡 4) : Complement G → Type _))
  by_cases hq : q.proj.val ∈ actualNormalClosedDiskImage G (actualUniformNormalRadius G / 2)
  · have htarget := (actualAngularClosedHalfDisk_subset_openDisk G hq).1
    obtain ⟨s, hs⟩ := actualPreferredRestrictedNormalChart_cover_realization G q.proj.val htarget
    have hnear := hc.continuousAt.eventually
      ((actualPreferredRestrictedNormalChart G s).chart.open_target.mem_nhds hs)
    apply (actualAngularChartForm_contMDiffAt G s q hs).congr_of_eventuallyEq
    filter_upwards [hnear] with v hv
    exact congrArg (fun A : TangentSpace (𝓡 4) v.proj →L[ℝ] ℝ => A v.2)
      (actualCutoffAngularForm_eq_chart G s v.proj hv)
  · have hr := (actualUniformNormalRadius_properties G).1
    have hclosed := actualNormalClosedDiskImage_isClosed G (actualUniformNormalRadius G / 2)
      (by linarith)
    have hnear := hc.continuousAt.eventually (hclosed.isOpen_compl.mem_nhds hq)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hnear] with v hv
    exact congrArg (fun A : TangentSpace (𝓡 4) v.proj →L[ℝ] ℝ => A v.2)
      (actualCutoffAngularForm_zero_off_closedDisk G v.proj hv)

/-- The original local coefficient regularity follows from joint smoothness. -/
theorem actualCutoffAngularForm_coefficients_contDiffOn (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : Complement G) (i : Fin 4),
      ContDiffOn ℝ ∞
        (fun x : Model 4 => actualCutoffAngularForm G ((extChartAt (𝓡 4) q).symm x)
          (chartFrame q x i)) (extChartAt (𝓡 4) q).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q i
  exact ((actualCutoffAngularForm_contMDiff G).comp_contMDiffOn
    (BoundaryConeMetric.chartPushVector_contMDiffOn q
      (EuclideanSpace.basisFun (Fin 4) ℝ i))).contDiffOn

/-- Literal original formula in every FINAL metric chart and on every original
off-axis chart vector, not only on radial vectors or selected centers. -/
theorem actualCutoffAngularForm_finalChart (G : Geometry d) (s : Surface d)
    (z : Model 4) (hz : z ∈ (actualFinalNormalChart G s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4) :
    actualCutoffAngularForm G (normalChartPoint G (actualFinalNormalChart G s) z hz hn)
      (normalChartVector G (actualFinalNormalChart G s) z hz hn v) =
      actualAngularCutoff G (normalRadius z) *
        (angularCoefficient z v +
          actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualFinalNormalChart G s
  let q := normalChartPoint G C z hz hn
  have hq : q.val ∈ C.chart.target := C.chart.map_source hz
  have hpreferred := actualFinalNormalChart_target_subset_preferred G s hq
  rw [actualCutoffAngularForm_eq_chart G s q hpreferred, actualAngularChartForm_apply,
    actualFinalChart_inverseDerivative_inclusion G s q hq]
  change actualAngularModelCovector G s (originalChartCoordinates G C q)
    (originalChartCoordinateDerivative G C q (normalChartVector G C z hz hn v)) = _
  rw [originalChartCoordinateDerivative_normalChartVector,
    originalChartCoordinates_normalChartPoint, actualAngularModelCovector_apply]

/-- The SAME literal MetricData as the joint cone/product construction. -/
theorem actualCutoffAngularForm_metricData (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (s : Surface d) (z : Model 4)
    (hz : z ∈ ((actualInnerConeMetricData G nu hnu).normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4) :
    actualCutoffAngularForm G
      (normalChartPoint G ((actualInnerConeMetricData G nu hnu).normalCharts s) z hz hn)
      (normalChartVector G ((actualInnerConeMetricData G nu hnu).normalCharts s) z hz hn v) =
      actualAngularCutoff G (normalRadius z) *
        (angularCoefficient z v +
          (actualInnerConeMetricData G nu hnu).normalConnections s
            (baseCoordinates z) (baseCoordinates v)) :=
  actualCutoffAngularForm_finalChart G s z hz hn v

/-- An actual open ambient neighborhood for this form. No reduction on E is assumed. -/
def actualAngularNeighborhood (G : Geometry d) : TopologicalSpace.Opens (Ambient d) :=
  ⟨actualNormalOpenDiskImage G (actualUniformNormalRadius G),
    actualNormalOpenDiskImage_isOpen G _⟩

theorem actualAngularNeighborhood_surface (G : Geometry d) :
    range (surfaceMap d) ⊆ (actualAngularNeighborhood G : Set (Ambient d)) :=
  actualNormalOpenDiskImage_surface_subset G _ (actualUniformNormalRadius_properties G).1

theorem actualAngularNeighborhood_subset_finalCharts (G : Geometry d) :
    (actualAngularNeighborhood G : Set (Ambient d)) ⊆
      ⋃ s : Surface d, (actualFinalNormalChart G s).chart.target := by
  intro x hx
  have hcore := actualNormalClosedDiskImage_subset_strongAmbientCore G
    (actualUniformNormalRadius G) le_rfl (actualNormalOpenDiskImage_subset_closedImage G _ hx)
  obtain ⟨s, hs⟩ := actualFinalNormalChart_cover_core G x hcore
  exact mem_iUnion.mpr ⟨s, hs⟩

theorem actualAngularNeighborhood_closure_subset_core (G : Geometry d) :
    closure (actualAngularNeighborhood G : Set (Ambient d)) ⊆
      (actualStrongInnerEndAmbientCore G : Set (Ambient d)) :=
  actualNormalOpenDiskImage_closure_subset_strongAmbientCore G _ le_rfl

/-- Both original ends are retained with all their original nonnegative times,
including zero; only the explicit support-neighborhood bound is used here. -/
theorem actualAngularNeighborhood_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime)
    (v : KnotHolonomy.Family.KnotNormalTwoFrame.E2)
    (hv : ‖v‖ < actualUniformNormalRadius G) :
    originalEndWithZero d side (KnotHolonomy.Family.KnotTubeMap.tubeMap
      (endKnot (K := K) side) (c, v), t) ∈ actualAngularNeighborhood G :=
  actualNormalOpenDiskImage_originalEnd_mem G side c t v _ hv le_rfl

theorem actualCutoffAngularForm_zero_off_neighborhood (G : Geometry d) (q : Complement G)
    (hq : q.val ∉ actualAngularNeighborhood G) :
    letI := G.ambientCharts
    actualCutoffAngularForm G q = 0 :=
  actualCutoffAngularForm_zero_off_openDisk G q hq

theorem actualCutoffAngularForm_support_closure (G : Geometry d) :
    closure (actualCutoffAngularAmbientSupport G) ⊆
      (actualAngularNeighborhood G : Set (Ambient d)) :=
  actualCutoffAngularAmbientSupport_closure_subset_openDisk G

end KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularForm
end

end

/- Frozen original body 02: KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation -/
section

/-!
Actual radial deformation inside the SAME intrinsic normal disk and the SAME
F_L realization. Scalar multiplication is the original fiber operation on Q.
The radius is the original explicit relative-metric radius; no new quotient
norm is installed. Joint smoothness is obtained in the genuine bundle atlas.

The actual open neighborhood is exactly actualAngularNeighborhood G. The
closed unit time interval is used only as the deformation parameter; the
original end time is untouched, including zero. Original full-radius end
identities are also retained for the ambient radial map. There is no E-fiber
transport, arbitrary-E projection, reduction, Raw, or Euler conclusion.
Unexecuted candidate with an unqualified angular43 parent at authoring time.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalMetric NativeActualRelativeNormalRadius
open NativeActualRelativeNormalEndAgreement NativeActualWholeSeamQuotientLift
open NativeActualRelativeNormalSmoothInverse NativeActualUniformNormalSupport
open NativeActualCutoffAngularForm

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap_proj,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap_zeroSection,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap_radiusSquared,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap_radius,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualNormalScalarMap_originalEndParameter,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualRadialAmbientMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualRadialAmbientMap_mem_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualRadialAmbientMap_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualRadialAmbientMap_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualRadialAmbientMap_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualRadialAmbientMap_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualRadialAmbientMap_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularSurfacePoint,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularRadialRetraction,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularRadialRetraction_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularRadialRetraction_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularRadialDeformation,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularRadialDeformation_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularRadialDeformation_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularRadialDeformation_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation.actualAngularRadialDeformation_surface
  ] do
    if env.contains name then
      throwError "Actual same-quotient radial declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation

variable {K : Representative} {d : ImmersedDisk K}
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "IRN" => (ModelWithCorners.prod 𝓘(ℝ) IN)
local notation "IRA" => (ModelWithCorners.prod 𝓘(ℝ) (𝓡 4))
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- Literal scalar multiplication on the original varying quotient fiber. -/
def actualNormalScalarMap (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ℝ × ActualNormalTotalSpace G → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun z => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2)
    z.2.proj (z.1 • z.2.snd)

theorem actualNormalScalarMap_proj (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : ℝ) (q : ActualNormalTotalSpace G), (actualNormalScalarMap G (a, q)).proj = q.proj := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro a q
  rfl

theorem actualNormalScalarMap_one (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalTotalSpace G, actualNormalScalarMap G (1, q) = q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rintro ⟨p, v⟩
  change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p ((1 : ℝ) • v) = _
  rw [one_smul]

theorem actualNormalScalarMap_zero (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalTotalSpace G, actualNormalScalarMap G (0, q) =
      zeroSection (Model 2) (ActualNormalQuotient G) q.proj := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q
  change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj ((0 : ℝ) • q.snd) = _
  rw [zero_smul]
  rfl

theorem actualNormalScalarMap_zeroSection (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : ℝ) (p : Surface d),
      actualNormalScalarMap G (a, zeroSection (Model 2) (ActualNormalQuotient G) p) =
        zeroSection (Model 2) (ActualNormalQuotient G) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro a p
  change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p (a • (0 : ActualNormalQuotient G p)) = _
  rw [smul_zero]
  rfl

/-- Joint scalar/total-space regularity, proved in the actual moving-base bundle atlas. -/
theorem actualNormalScalarMap_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff IRN IN ∞ (actualNormalScalarMap G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z₀
  let e := trivializationAt (Model 2) (ActualNormalQuotient G) z₀.2.proj
  have hq : ContMDiffAt IRN IN ∞
      (Prod.snd : ℝ × ActualNormalTotalSpace G → ActualNormalTotalSpace G) z₀ := contMDiffAt_snd
  have hb := (Bundle.contMDiffAt_totalSpace.mp hq).1
  have hv := (Bundle.contMDiffAt_totalSpace.mp hq).2
  apply (Bundle.contMDiffAt_totalSpace (IB := 𝓡 2) (IM := IRN)
    (f := actualNormalScalarMap G) (x₀ := z₀)).mpr
  refine ⟨hb, ?_⟩
  change ContMDiffAt IRN 𝓘(ℝ, Model 2) ∞
    (fun z : ℝ × ActualNormalTotalSpace G => (e (actualNormalScalarMap G z)).2) z₀
  have ha : ContMDiffAt IRN 𝓘(ℝ) ∞
      (Prod.fst : ℝ × ActualNormalTotalSpace G → ℝ) z₀ := contMDiffAt_fst
  have h := ha.smul hv
  apply h.congr_of_eventuallyEq
  have hnear := hb.continuousAt.eventually
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀.2.proj))
  filter_upwards [hnear] with z hz
  exact (e.linear ℝ hz).map_smul z.1 z.2.snd

theorem actualNormalScalarMap_radiusSquared (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : ℝ) (q : ActualNormalTotalSpace G),
      actualRelativeNormalRadiusSquared G (actualNormalScalarMap G (a, q)) =
        a ^ 2 * actualRelativeNormalRadiusSquared G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro a q
  change actualRelativeNormalMetric G q.proj (a • q.snd) (a • q.snd) =
    a ^ 2 * actualRelativeNormalMetric G q.proj q.snd q.snd
  simp only [map_smul, smul_apply, smul_eq_mul]
  change a * (a * actualRelativeNormalMetric G q.proj q.snd q.snd) =
    a ^ 2 * actualRelativeNormalMetric G q.proj q.snd q.snd
  ring

theorem actualNormalScalarMap_radius (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : ℝ) (q : ActualNormalTotalSpace G),
      actualRelativeNormalRadius G (actualNormalScalarMap G (a, q)) =
        |a| * actualRelativeNormalRadius G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro a q
  change Real.sqrt (actualRelativeNormalRadiusSquared G (actualNormalScalarMap G (a, q))) =
    |a| * Real.sqrt (actualRelativeNormalRadiusSquared G q)
  rw [actualNormalScalarMap_radiusSquared, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- Original quotient parameter equality, with the same original base and vector scaling. -/
theorem actualNormalScalarMap_originalEndParameter (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (a : ℝ) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualNormalScalarMap G (a, originalEndQuotientParameter G side c t v) =
      originalEndQuotientParameter G side c t (a • v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2)
      (originalEndSurfacePoint d side c t)
      (a • wholeSeamNormalQuotientMap G side (originalEndSurfacePoint d side c t) v) =
    TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2)
      (originalEndSurfacePoint d side c t)
      (wholeSeamNormalQuotientMap G side (originalEndSurfacePoint d side c t) (a • v))
  rw [map_smul]

/-- Ambient radial map formed from the SAME literal F_L homeomorphism. -/
def actualRadialAmbientMap (G : Geometry d) : ℝ × Ambient d → Ambient d := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact fun z => actualRelativeNormalHomeomorph G
    (actualNormalScalarMap G (z.1, (actualRelativeNormalHomeomorph G).symm z.2))

/-- The actual uniform disk remains invariant for every scalar in [0,1]. -/
theorem actualRadialAmbientMap_mem_neighborhood (G : Geometry d) (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (x : Ambient d) (hx : x ∈ actualAngularNeighborhood G) :
    actualRadialAmbientMap G (a, x) ∈ actualAngularNeighborhood G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let E := actualRelativeNormalHomeomorph G
  let q := E.symm x
  have hxt : x ∈ E.target := hx.1
  have hqr : actualRelativeNormalRadius G q < actualUniformNormalRadius G := hx.2
  have hr : actualRelativeNormalRadius G (actualNormalScalarMap G (a, q)) <
      actualUniformNormalRadius G := by
    rw [actualNormalScalarMap_radius, abs_of_nonneg ha.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (actualRelativeNormalRadius_nonneg G q) ha.2) hqr
  have hsource := (actualNormalClosedDisk_subset_strongNormalCore G
    (actualUniformNormalRadius G) le_rfl hr.le).1
  refine ⟨E.map_source hsource, ?_⟩
  change actualAmbientNormalRadius G (E (actualNormalScalarMap G (a, q))) <
    actualUniformNormalRadius G
  rw [actualAmbientNormalRadius_realization G _ hsource]
  exact hr

/-- Smoothness at the entire closed scalar interval includes both endpoints.
The actual source is open, so the full derivative is retained there. -/
theorem actualRadialAmbientMap_contMDiffAt (G : Geometry d) (z : ℝ × Ambient d)
    (ha : z.1 ∈ Icc (0 : ℝ) 1) (hx : z.2 ∈ actualAngularNeighborhood G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffAt IRA (𝓡 4) ∞ (actualRadialAmbientMap G) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let E := actualRelativeNormalHomeomorph G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hxt : z.2 ∈ E.target := hx.1
  have hi : ContMDiffAt IRA IN ∞ (fun w : ℝ × Ambient d => E.symm w.2) z :=
    (hinv.contMDiffAt (E.open_target.mem_nhds hxt)).comp z contMDiffAt_snd
  have hp : ContMDiffAt IRA IN ∞ (fun w : ℝ × Ambient d =>
      actualNormalScalarMap G (w.1, E.symm w.2)) z :=
    (actualNormalScalarMap_contMDiff G).contMDiffAt.comp z (contMDiffAt_fst.prodMk hi)
  have hr : actualRelativeNormalRadius G (actualNormalScalarMap G (z.1, E.symm z.2)) <
      actualUniformNormalRadius G := by
    rw [actualNormalScalarMap_radius, abs_of_nonneg ha.1]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (actualRelativeNormalRadius_nonneg G (E.symm z.2)) ha.2) hx.2
  have hs := (actualNormalClosedDisk_subset_strongNormalCore G
    (actualUniformNormalRadius G) le_rfl hr.le).1
  exact (hsm.contMDiffAt (E.open_source.mem_nhds hs)).comp z hp

theorem actualRadialAmbientMap_one (G : Geometry d) (x : Ambient d)
    (hx : x ∈ actualAngularNeighborhood G) : actualRadialAmbientMap G (1, x) = x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change actualRelativeNormalHomeomorph G
    (actualNormalScalarMap G (1, (actualRelativeNormalHomeomorph G).symm x)) = x
  rw [actualNormalScalarMap_one]
  exact (actualRelativeNormalHomeomorph G).right_inv hx.1

theorem actualRadialAmbientMap_zero (G : Geometry d) (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualRadialAmbientMap G (0, x) =
      surfaceMap d ((actualRelativeNormalHomeomorph G).symm x).proj := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  change actualRelativeNormalHomeomorph G
    (actualNormalScalarMap G (0, (actualRelativeNormalHomeomorph G).symm x)) = _
  rw [actualNormalScalarMap_zero]
  exact (hzero _).2

theorem actualRadialAmbientMap_surface (G : Geometry d) (a : ℝ) (p : Surface d) :
    actualRadialAmbientMap G (a, surfaceMap d p) = surfaceMap d p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have he : (actualRelativeNormalHomeomorph G).symm (surfaceMap d p) =
      zeroSection (Model 2) (ActualNormalQuotient G) p := by
    rw [← (hzero p).2]
    exact (actualRelativeNormalHomeomorph G).left_inv (hzero p).1
  change actualRelativeNormalHomeomorph G
    (actualNormalScalarMap G (a, (actualRelativeNormalHomeomorph G).symm (surfaceMap d p))) = _
  rw [he, actualNormalScalarMap_zeroSection]
  exact (hzero p).2

/-- Full ORIGINAL open end radius and every ORIGINAL EndTime, including zero.
This identity does not replace the original tube by the smaller support disk. -/
theorem actualRadialAmbientMap_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    actualRadialAmbientMap G
      (a, originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) =
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, a • v), t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hav : ‖a • v‖ < tubeRadius (endKnot (K := K) side) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ha.2) hv
  obtain ⟨hsource, hpoint⟩ := hend side c t v hv
  have he : (actualRelativeNormalHomeomorph G).symm
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) =
        originalEndQuotientParameter G side c t v := by
    rw [← hpoint]
    exact (actualRelativeNormalHomeomorph G).left_inv hsource
  change actualRelativeNormalHomeomorph G (actualNormalScalarMap G
    (a, (actualRelativeNormalHomeomorph G).symm
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)))) = _
  rw [he, actualNormalScalarMap_originalEndParameter]
  exact (hend side c t (a • v) hav).2

/-- The literal original surface point in the actual angular neighborhood. -/
def actualAngularSurfacePoint (G : Geometry d) (p : Surface d) : actualAngularNeighborhood G :=
  ⟨surfaceMap d p, actualAngularNeighborhood_surface G ⟨p, rfl⟩⟩

/-- Actual base retraction obtained by taking the SAME normal inverse and projection. -/
def actualAngularRadialRetraction (G : Geometry d) :
    actualAngularNeighborhood G → Surface d := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact fun x => ((actualRelativeNormalHomeomorph G).symm x.val).proj

theorem actualAngularRadialRetraction_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff (𝓡 4) (𝓡 2) ∞ (actualAngularRadialRetraction G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  intro x
  let E := actualRelativeNormalHomeomorph G
  have hx : x.val ∈ E.target := x.property.1
  have hi : ContMDiffAt (𝓡 4) IN ∞
      (fun y : actualAngularNeighborhood G => E.symm y.val) x :=
    (hinv.contMDiffAt (E.open_target.mem_nhds hx)).comp x
      ((contMDiff_subtype_val (I := 𝓡 4) (U := actualAngularNeighborhood G) (n := ∞)) x)
  exact (contMDiff_proj (F := Model 2) (E := ActualNormalQuotient G)
    (IB := 𝓡 2) (n := ∞)).contMDiffAt.comp x hi

theorem actualAngularRadialRetraction_surface (G : Geometry d) (p : Surface d) :
    actualAngularRadialRetraction G (actualAngularSurfacePoint G p) = p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  change ((actualRelativeNormalHomeomorph G).symm (surfaceMap d p)).proj = p
  rw [← (hzero p).2, (actualRelativeNormalHomeomorph G).left_inv (hzero p).1]
  rfl

/-- A concrete deformation in the actual original neighborhood. The scalar
is 1-t, so time zero is the identity and time one is the original surface. -/
def actualAngularRadialDeformation (G : Geometry d) :
    ClosedAnnulusTime × actualAngularNeighborhood G → actualAngularNeighborhood G :=
  fun z => ⟨actualRadialAmbientMap G (1 - (z.1 : ℝ), z.2.val),
    actualRadialAmbientMap_mem_neighborhood G (1 - (z.1 : ℝ))
      ⟨sub_nonneg.mpr z.1.property.2, sub_le_self _ z.1.property.1⟩ z.2.val z.2.property⟩

theorem actualAngularRadialDeformation_continuous (G : Geometry d) :
    Continuous (actualAngularRadialDeformation G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hp : Continuous (fun z : ClosedAnnulusTime × actualAngularNeighborhood G =>
      (1 - (z.1 : ℝ), z.2.val)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ContinuousAt.comp
    (f := fun w : ClosedAnnulusTime × actualAngularNeighborhood G =>
      (1 - (w.1 : ℝ), w.2.val))
    (g := actualRadialAmbientMap G) (x := z)
    (actualRadialAmbientMap_contMDiffAt G (1 - (z.1 : ℝ), z.2.val)
      ⟨sub_nonneg.mpr z.1.property.2, sub_le_self _ z.1.property.1⟩ z.2.property).continuousAt
    hp.continuousAt

theorem actualAngularRadialDeformation_zero (G : Geometry d)
    (x : actualAngularNeighborhood G) :
    actualAngularRadialDeformation G (closedAnnulusTimeZero, x) = x := by
  apply Subtype.ext
  change actualRadialAmbientMap G (1 - (0 : ℝ), x.val) = x.val
  rw [sub_zero]
  exact actualRadialAmbientMap_one G x.val x.property

theorem actualAngularRadialDeformation_one (G : Geometry d)
    (x : actualAngularNeighborhood G) :
    actualAngularRadialDeformation G (closedAnnulusTimeOne, x) =
      actualAngularSurfacePoint G (actualAngularRadialRetraction G x) := by
  apply Subtype.ext
  change actualRadialAmbientMap G (1 - (1 : ℝ), x.val) =
    surfaceMap d (actualAngularRadialRetraction G x)
  rw [sub_self]
  exact actualRadialAmbientMap_zero G x.val

theorem actualAngularRadialDeformation_surface (G : Geometry d)
    (t : ClosedAnnulusTime) (p : Surface d) :
    actualAngularRadialDeformation G (t, actualAngularSurfacePoint G p) =
      actualAngularSurfacePoint G p := by
  apply Subtype.ext
  exact actualRadialAmbientMap_surface G (1 - (t : ℝ)) p

end KnotHolonomy.ContractRevision20261026.NativeActualAngularRadialDeformation
end

end

