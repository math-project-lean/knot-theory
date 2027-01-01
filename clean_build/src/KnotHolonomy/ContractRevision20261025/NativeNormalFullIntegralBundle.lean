import KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition
import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
import KnotHolonomy.ContractRevision20261025.NativeNormalBoundaryBundle
import KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Exact three-body normal-analysis owner candidate. Original bodies and public
names are unchanged; only internal imports and anonymous isolation boundaries
are adjusted. The original hP remains explicit in full SurfaceIntegrable.
Cutoff covariance retains its genuine fiber-linear/base-germ hypotheses.
No joint Raw, positive-normal convention, Euler value or full03.06 completion
is asserted. Full native qualification and adoption are pending.
-/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeNormalCutoffCovariance -/
section

/-!
Local covariance of the ORIGINAL cutoff angular coefficient.

The original positive normal transition and its connection law imply that
dtheta + a is invariant under the corresponding fiber-linear normal model.
The same geodesic radius is preserved, so an arbitrary common radial cutoff
is preserved too. The final theorem uses the ACTUAL chart transition and the
ACTUAL derivative-defined normal/base transitions of the given completion.
Its two explicit neighborhood identities are the local tubular-atlas model
conditions; they are not asserted for arbitrary adapted charts.

No global angular form, AngularModelCondition, GeometryConditions, global
atlas construction, compatible-connection existence or desired gluing
conclusion is assumed. This proves a local overlap supplier only. It leaves
the construction of those local model germs, global descent, smoothness,
support/zero extension and the joint same-G/E/S contract open.

Source draft only: no Lean/native execution or qualification is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions

namespace KnotHolonomy.ContractRevision20261025.NativeNormalCutoffCovariance
open NativePositiveNormalTransition NativeNormalAngularCartan NativeCanonicalEndChart

/-- The original positively oriented angular coefficient on the actual normal
plane. Its denominator is the squared geodesic normal norm. -/
def normalAngular (w xi : Model 2) : ℝ := normalArea w xi / ‖w‖ ^ 2

/-- Reuse the already verified identification of the original normal radius.
No new normal coordinate or cone cover is chosen. -/
theorem normalRadius_eq_normalProjection_norm (z : Model 4) :
    normalRadius z = ‖normalProjection z‖ := by
  rw [original_normalProjection_eq]
  exact original_normalRadius_eq_norm z

theorem angularCoefficient_eq_normalAngular (z v : Model 4) :
    angularCoefficient z v = normalAngular (normalProjection z) (normalProjection v) := by
  unfold normalAngular
  rw [original_normalProjection_eq z, original_normalProjection_eq v]
  have hs := EuclideanSpace.real_norm_sq_eq (endNormalCoordinates z)
  simp only [Fin.sum_univ_two] at hs
  change ‖endNormalCoordinates z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 at hs
  rw [hs]
  rfl

/-- The exact sign in the original left-action connection law determines the
vertical drift. In particular the target coefficient is SUBTRACTED here. -/
theorem vertical_drift_of_connection_law
    (g : Model 2 →L[ℝ] Model 2) (hg : PositiveOrthogonal g)
    (w drift : Model 2) (sourceCoeff targetCoeff : ℝ)
    (hlaw : drift + targetCoeff • normalQuarterTurn (g w) =
      sourceCoeff • g (normalQuarterTurn w)) :
    drift = (sourceCoeff - targetCoeff) • g (normalQuarterTurn w) := by
  have h := hlaw
  rw [← positive_commutes_quarterTurn g hg w] at h
  rw [sub_smul]
  exact (eq_sub_iff_add_eq).mpr h

/-- The normal radial numerator is unchanged by the connection's angular
drift. This is useful independently for the original cone metric's dr term. -/
theorem radial_numerator_covariance
    (g : Model 2 →L[ℝ] Model 2) (hg : PositiveOrthogonal g)
    (w xi drift : Model 2) (sourceCoeff targetCoeff : ℝ)
    (hlaw : drift + targetCoeff • normalQuarterTurn (g w) =
      sourceCoeff • g (normalQuarterTurn w)) :
    inner ℝ (g w) (drift + g xi) = inner ℝ w xi := by
  rw [vertical_drift_of_connection_law g hg w drift sourceCoeff targetCoeff hlaw]
  simp only [inner_add_right, inner_smul_right, hg.1, quarterTurn_orthogonal,
    mul_zero, zero_add]

/-- The extra angular numerator is precisely (a_source-a_target)*r^2.
It is derived from the genuine connection law, not assumed as covariance. -/
theorem angular_numerator_covariance
    (g : Model 2 →L[ℝ] Model 2) (hg : PositiveOrthogonal g)
    (w xi drift : Model 2) (sourceCoeff targetCoeff : ℝ)
    (hlaw : drift + targetCoeff • normalQuarterTurn (g w) =
      sourceCoeff • g (normalQuarterTurn w)) :
    normalArea (g w) (drift + g xi) =
      (sourceCoeff - targetCoeff) * ‖w‖ ^ 2 + normalArea w xi := by
  have hd := vertical_drift_of_connection_law g hg w drift sourceCoeff targetCoeff hlaw
  calc
    normalArea (g w) (drift + g xi) =
        inner ℝ (g (normalQuarterTurn w))
          ((sourceCoeff - targetCoeff) • g (normalQuarterTurn w) + g xi) := by
      simp only [normalArea_eq_quarterTurn_inner, hd,
        ← positive_commutes_quarterTurn g hg w]
    _ = (sourceCoeff - targetCoeff) *
          inner ℝ (normalQuarterTurn w) (normalQuarterTurn w) +
        inner ℝ (normalQuarterTurn w) xi := by
      simp only [inner_add_right, inner_smul_right, hg.1]
    _ = (sourceCoeff - targetCoeff) * ‖w‖ ^ 2 + normalArea w xi := by
      rw [quarterTurn_inner, real_inner_self_eq_norm_sq,
        ← normalArea_eq_quarterTurn_inner]

/-- Off-axis covariance of dtheta+a with the original positive sign of a.
No smoothness or global object is needed for this pointwise consequence. -/
theorem angular_connection_covariance
    (g : Model 2 →L[ℝ] Model 2) (hg : PositiveOrthogonal g)
    (w xi drift : Model 2) (hw : w ≠ 0) (sourceCoeff targetCoeff : ℝ)
    (hlaw : drift + targetCoeff • normalQuarterTurn (g w) =
      sourceCoeff • g (normalQuarterTurn w)) :
    normalAngular (g w) (drift + g xi) + targetCoeff =
      normalAngular w xi + sourceCoeff := by
  unfold normalAngular
  rw [positive_norm g hg w,
    angular_numerator_covariance g hg w xi drift sourceCoeff targetCoeff hlaw]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp [hn] <;> ring

/-- Any SAME radial cutoff is compatible, since the original positive
orthogonal transition preserves the geodesic radius. -/
theorem cutoff_angular_connection_covariance
    (chi : ℝ → ℝ) (g : Model 2 →L[ℝ] Model 2) (hg : PositiveOrthogonal g)
    (w xi drift : Model 2) (hw : w ≠ 0) (sourceCoeff targetCoeff : ℝ)
    (hlaw : drift + targetCoeff • normalQuarterTurn (g w) =
      sourceCoeff • g (normalQuarterTurn w)) :
    chi ‖g w‖ * (normalAngular (g w) (drift + g xi) + targetCoeff) =
      chi ‖w‖ * (normalAngular w xi + sourceCoeff) := by
  rw [positive_norm g hg w,
    angular_connection_covariance g hg w xi drift hw sourceCoeff targetCoeff hlaw]

/-- A true neighborhood identity supplies the base derivative. The derivative
identity is proved by the chain rule, not included as an extra premise. -/
theorem base_derivative_of_germ
    (F : Model 4 → Model 4) (b : Model 2 → Model 2) (z v : Model 4)
    (hF : DifferentiableAt ℝ F z) (hb : DifferentiableAt ℝ b (baseCoordinates z))
    (hbase : (fun y => baseCoordinates (F y)) =ᶠ[𝓝 z]
      (fun y => b (baseCoordinates y))) :
    baseCoordinates (fderiv ℝ F z v) =
      fderiv ℝ b (baseCoordinates z) (baseCoordinates v) := by
  have hleft := (base_hasFDerivAt (F z)).comp z hF.hasFDerivAt
  have hright := hb.hasFDerivAt.comp z (base_hasFDerivAt z)
  simp only [Function.comp_def] at hleft hright
  have h := congrArg (fun L : Model 4 →L[ℝ] Model 2 => L v) hbase.fderiv_eq
  rw [hleft.fderiv, hright.fderiv] at h
  simpa only [ContinuousLinearMap.comp_apply, baseProjection_apply] using h

/-- The same actual fiber-linear germ supplies both terms of the normal
derivative, including the essential dg term. -/
theorem normal_derivative_of_germ
    (F : Model 4 → Model 4) (g : Model 2 → Model 2 →L[ℝ] Model 2) (z v : Model 4)
    (hF : DifferentiableAt ℝ F z) (hg : DifferentiableAt ℝ g (baseCoordinates z))
    (hnormal : (fun y => normalProjection (F y)) =ᶠ[𝓝 z]
      (fun y => g (baseCoordinates y) (normalProjection y))) :
    normalProjection (fderiv ℝ F z v) =
      (fderiv ℝ g (baseCoordinates z) (baseCoordinates v)) (normalProjection z) +
        g (baseCoordinates z) (normalProjection v) := by
  have hleft : HasFDerivAt (fun y => normalProjection (F y))
      (normalProjection.comp (fderiv ℝ F z)) z :=
    normalProjection.hasFDerivAt.comp z hF.hasFDerivAt
  have hgcomp := hg.hasFDerivAt.comp z (base_hasFDerivAt z)
  have hright := hgcomp.clm_apply normalProjection.hasFDerivAt
  simp only [Function.comp_def] at hright
  have h := congrArg (fun L : Model 4 →L[ℝ] Model 2 => L v) hnormal.fderiv_eq
  rw [hleft.fderiv, hright.fderiv] at h
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    baseProjection_apply, add_comm] using h

/-- Local model covariance in the literal original Model4 coefficient.
The hypotheses are structural base/fiber germs and the genuine local
connection transformation law. They contain no eta or desired covariance. -/
theorem local_cutoff_covariance
    (chi : ℝ → ℝ) (aC aD : Model 2 → Model 2 →L[ℝ] ℝ)
    (F : Model 4 → Model 4) (b : Model 2 → Model 2)
    (g : Model 2 → Model 2 →L[ℝ] Model 2) (z v : Model 4)
    (hn : normalProjection z ≠ 0)
    (hF : DifferentiableAt ℝ F z) (hb : DifferentiableAt ℝ b (baseCoordinates z))
    (hg : DifferentiableAt ℝ g (baseCoordinates z))
    (hpositive : PositiveOrthogonal (g (baseCoordinates z)))
    (hlaw : ∀ u w : Model 2,
      (fderiv ℝ g (baseCoordinates z) u) w +
        (aD (b (baseCoordinates z)) (fderiv ℝ b (baseCoordinates z) u)) •
          normalQuarterTurn (g (baseCoordinates z) w) =
        (aC (baseCoordinates z) u) • g (baseCoordinates z) (normalQuarterTurn w))
    (hbase : (fun y => baseCoordinates (F y)) =ᶠ[𝓝 z]
      (fun y => b (baseCoordinates y)))
    (hnormal : (fun y => normalProjection (F y)) =ᶠ[𝓝 z]
      (fun y => g (baseCoordinates y) (normalProjection y))) :
    chi (normalRadius (F z)) *
      (angularCoefficient (F z) (fderiv ℝ F z v) +
        aD (baseCoordinates (F z)) (baseCoordinates (fderiv ℝ F z v))) =
    chi (normalRadius z) *
      (angularCoefficient z v + aC (baseCoordinates z) (baseCoordinates v)) := by
  have hbp := hbase.eq_of_nhds
  have hnp := hnormal.eq_of_nhds
  have hdb := base_derivative_of_germ F b z v hF hb hbase
  have hdn := normal_derivative_of_germ F g z v hF hg hnormal
  rw [normalRadius_eq_normalProjection_norm, normalRadius_eq_normalProjection_norm,
    angularCoefficient_eq_normalAngular, angularCoefficient_eq_normalAngular,
    hbp, hdb, hnp, hdn]
  exact cutoff_angular_connection_covariance chi (g (baseCoordinates z)) hpositive
    (normalProjection z) (normalProjection v)
    ((fderiv ℝ g (baseCoordinates z) (baseCoordinates v)) (normalProjection z)) hn
    (aC (baseCoordinates z) (baseCoordinates v))
    (aD (b (baseCoordinates z)) (fderiv ℝ b (baseCoordinates z) (baseCoordinates v)))
    (hlaw (baseCoordinates v) (normalProjection z))

variable {K : Representative} {d : ImmersedDisk K}

/-- A local overlap supplier for the last clause of the ORIGINAL
ASDReference.AngularModelCondition, on the SAME metric-data charts and
connections. F, b and g are literally the original actual transitions.

The two germ hypotheses express a chosen tubular atlas's fiber-linear local
model. This theorem neither proves those hypotheses for arbitrary adapted
charts nor constructs the original NormalConnectionCompatibility predicate.
It also does not construct a global angular form or a joint metric/reduction.
-/
theorem actual_chart_cutoff_covariance
    (G : Completion.Geometry d) (D : MetricData G)
    (hD : NormalConnectionCompatibility G D) (chi : ℝ → ℝ)
    (s t : Completion.Surface d) (z v : Model 4)
    (hz : z ∈ (D.normalCharts s).chart.source)
    (hy : (D.normalCharts s).chart z ∈ (D.normalCharts t).chart.target)
    (hx : axisCoordinates (baseCoordinates z) ∈ (D.normalCharts s).chart.source)
    (haxis : (D.normalCharts s).chart (axisCoordinates (baseCoordinates z)) ∈
      (D.normalCharts t).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (hbase : (fun y => baseCoordinates
        ((D.normalCharts t).chart.symm ((D.normalCharts s).chart y))) =ᶠ[𝓝 z]
      (fun y => baseTransition G (D.normalCharts s) (D.normalCharts t) (baseCoordinates y)))
    (hnormal : (fun y => normalProjection
        ((D.normalCharts t).chart.symm ((D.normalCharts s).chart y))) =ᶠ[𝓝 z]
      (fun y => normalTransition G (D.normalCharts s) (D.normalCharts t)
        (baseCoordinates y) (normalProjection y))) :
    let F := fun y : Model 4 => (D.normalCharts t).chart.symm ((D.normalCharts s).chart y)
    chi (normalRadius (F z)) *
      (angularCoefficient (F z) (fderiv ℝ F z v) +
        D.normalConnections t (baseCoordinates (F z)) (baseCoordinates (fderiv ℝ F z v))) =
    chi (normalRadius z) *
      (angularCoefficient z v + D.normalConnections s (baseCoordinates z) (baseCoordinates v)) := by
  dsimp only
  have hnonzero : normalProjection z ≠ 0 := by
    rw [original_normalProjection_eq]
    exact fun h => hn ((endNormalCoordinates_zero_iff z).mp h)
  have hF := (NativeNormalCurvatureTensor.chartTransition_smoothAt G
    (D.normalCharts s) (D.normalCharts t) z hz hy).differentiableAt (by simp)
  have hb := (NativeNormalCurvatureTensor.baseTransition_smoothAt G
    (D.normalCharts s) (D.normalCharts t) (baseCoordinates z) hx haxis).differentiableAt (by simp)
  have hg := (NativeNormalCurvatureTensor.normalTransition_smoothAt G
    (D.normalCharts s) (D.normalCharts t) (baseCoordinates z) hx haxis).differentiableAt (by simp)
  exact local_cutoff_covariance chi (D.normalConnections s) (D.normalConnections t)
    (fun y : Model 4 => (D.normalCharts t).chart.symm ((D.normalCharts s).chart y))
    (baseTransition G (D.normalCharts s) (D.normalCharts t))
    (normalTransition G (D.normalCharts s) (D.normalCharts t)) z v
    hnonzero hF hb hg (hD s t (baseCoordinates z) hx haxis).1
    (hD s t (baseCoordinates z) hx haxis).2 hbase hnormal

end KnotHolonomy.ContractRevision20261025.NativeNormalCutoffCovariance

end -- close original EOF noncomputable section

end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeNormalCutoffCovariance -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndCurvatureZero -/
section

/-!
The actual chosen curvature two-form vanishes at the original surface-end
point at time > 1.  The same given Raw, original surface point, original
normal chart and actual canonical end chart are retained throughout.

Only the already proved original local-connection tail curvature is used.
The chosen global form is definitionally the chart form centered at this
same point, so no positive-normal-convention premise is needed for this
pointwise statement.  Intrinsic overlap, smoothness, full-end integrability
and a joint Raw construction remain separate obligations.

Candidate source only; native SOURCE and all-owned audit are pending.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalEndCurvatureZero
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureGluing
open KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndFixedChartCoordinates
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalCurvatureTail

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The original actual curvature two-form is zero at every original end
point in the given product tail, without choosing an orientation sign. -/
theorem actualNormalCurvature_surfaceEndPoint_eq_zero_on_tail
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (side : Bool) (z : Model 2) (ht : 1 < z 1) :
    actualNormalCurvature S (surfaceEndPoint (d := d) side z) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hz : 0 < z 1 := lt_trans zero_lt_one ht
  let s := surfaceEndPoint (d := d) side z
  let c := Circle.exp (z 0)
  let t : Completion.PositiveTime := ⟨z 1, hz⟩
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let x := baseCoordinates (C.chart.symm (originalEndTube (d := d) side z 0))
  have hD : originalEndTube (d := d) side z 0 ∈ D.chart.target := by
    rw [originalEndTube_zero]
    exact hS.metric.2.1.1 s
  have hC : originalEndTube (d := d) side z 0 ∈ C.chart.target := by
    rw [← endTube_eq_originalEndTube side z 0 hz, endTube_zero]
    exact uniformEndNormalChart_covers S.completion side c t
  have haxis : C.chart.symm (originalEndTube (d := d) side z 0) =
      axisCoordinates x := originalEndTube_inverse_axis S.completion C side z hC
  have hx : axisCoordinates x ∈ C.chart.source := by
    rw [← haxis]
    exact C.chart.map_target hC
  have hp : C.chart (axisCoordinates x) = originalEndTube (d := d) side z 0 := by
    rw [← haxis]
    exact C.chart.right_inv hC
  have hy : C.chart (axisCoordinates x) ∈ D.chart.target := by
    rw [hp]
    exact hD
  have htime : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t
      (axisCoordinates x)).2.val := by
    have he := uniformEnd_original_zero_source_recovery S.completion side c t z hz hC
    change model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x) =
      ((Circle.exp (z 0), 0), (⟨z 1, hz⟩ : Completion.PositiveTime)) at he
    rw [he]
    exact ht
  have hb : baseTransition S.completion C D x = normalChartBase S s s := by
    change baseCoordinates (D.chart.symm (C.chart (axisCoordinates x))) =
      baseCoordinates (D.chart.symm (Completion.surfaceMap d s))
    rw [hp, originalEndTube_zero]
  change chartCurvature S s s = 0
  ext v
  rw [chartCurvature_apply]
  change localNormalCurvature (S.metricData.normalConnections s) (normalChartBase S s s)
    (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) s (v 0))
    (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) s (v 1)) = 0
  rw [← hb]
  exact fixedOriginalChart_normal_curvature_zero_on_tail S hS s side c t x _ _ hx hy htime

end KnotHolonomy.ContractRevision20261025.NativeOriginalEndCurvatureZero

end

end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndCurvatureZero -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability -/
section

/-!
Full original SurfaceIntegrable for the same actual normal curvature, under
the original GeometryConditions and PositiveNormalConvention. The latter
is retained explicitly; this file does not construct a joint Raw or its
positive normal convention. The finite core is the inherited proved core.
For each original end, the actual seam extends the unsigned curvature
density smoothly across time zero; the original orientation sign is read
at time one, using its proved positive-time invariance. The genuine tail
curvature vanishes for time > 1. No integrability, Euler value, winding,
or preferred boundary correction is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open NativeNormalCurvatureTensor NativeNormalCurvatureGluing
open NativeNormalSurfaceCoreIntegrability NativeOriginalEndOrientationDensity
open NativeOriginalEndCurvatureZero
open KnotHolonomy.Dots.Development.FlatCorrespondence

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

def extendedSeamTime (z : Model 2) : Completion.SeamTime d :=
  ⟨max (z 1) (-globalCollarWidth d / 2), by
    change -globalCollarWidth d < max (z 1) (-globalCollarWidth d / 2)
    have hw := (globalCollarWidth_properties d).1
    have hm := le_max_right (z 1) (-globalCollarWidth d / 2)
    linarith⟩

def originalSurfaceSeam (side : Bool) : Circle × Completion.SeamTime d → Completion.Surface d :=
  if side then Completion.outerSurfaceSeam d else Completion.innerSurfaceSeam d

def extendedSurfaceEndPoint (side : Bool) (z : Model 2) : Completion.Surface d :=
  originalSurfaceSeam side (Circle.exp (z 0), extendedSeamTime z)

theorem originalSurfaceSeam_smooth (G : Completion.Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ (originalSurfaceSeam (d := d) side) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  cases side
  · exact G.innerSurfaceSeam_immersion.contMDiff
  · exact G.outerSurfaceSeam_immersion.contMDiff

theorem extendedSurfaceEndPoint_smoothAt (G : Completion.Geometry d)
    (side : Bool) (z : Model 2) (hz : -globalCollarWidth d / 2 < z 1) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ (extendedSurfaceEndPoint (d := d) side) z := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hnear : ∀ᶠ y : Model 2 in 𝓝 z, -globalCollarWidth d / 2 < y 1 :=
    (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mem_nhds hz
  have hτeq : (Subtype.val ∘ extendedSeamTime (d := d)) =ᶠ[𝓝 z]
      (fun y : Model 2 => y 1) := by
    filter_upwards [hnear] with y hy
    exact max_eq_left hy.le
  have h1 : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun y : Model 2 => y 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contMDiff.contMDiffAt
  have hτ : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ (extendedSeamTime (d := d)) z :=
    (ContMDiffAt.subtypeVal_comp_iff (Completion.seamTimeOpen d)
      (extendedSeamTime (d := d)) z).mp (h1.congr_of_eventuallyEq hτeq)
  have h0 : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun y : Model 2 => y 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contMDiff.contMDiffAt
  have hc : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 1) ∞
      (fun y : Model 2 => Circle.exp (y 0)) z := contMDiff_circleExp.contMDiffAt.comp z h0
  exact (originalSurfaceSeam_smooth G side).contMDiffAt.comp z (hc.prodMk hτ)

theorem extendedSurfaceEndPoint_eq_original (side : Bool) (z : Model 2)
    (hz : 0 < z 1) :
    extendedSurfaceEndPoint (d := d) side z = surfaceEndPoint (d := d) side z := by
  have hw := (globalCollarWidth_properties d).1
  have hclamp : max (z 1) (-globalCollarWidth d / 2) = z 1 := max_eq_left (by linarith)
  cases side <;> simp [extendedSurfaceEndPoint, originalSurfaceSeam, extendedSeamTime,
    Completion.innerSurfaceSeam, Completion.outerSurfaceSeam, surfaceEndPoint,
    hclamp, not_le.mpr hz, max_eq_left hz.le]

theorem extendedSurfaceEndPoint_eventuallyEq_original (side : Bool) (z : Model 2)
    (hz : 0 < z 1) :
    extendedSurfaceEndPoint (d := d) side =ᶠ[𝓝 z] surfaceEndPoint (d := d) side := by
  filter_upwards [(isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mem_nhds hz] with y hy
  exact extendedSurfaceEndPoint_eq_original side y hy

def curvaturePullbackDensity (S : ASDSetup.Raw.{u} d nu omega)
    (f : Model 2 → Completion.Surface d) (z : Model 2) : ℝ := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  exact actualNormalCurvature S (f z)
    (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) f z (EuclideanSpace.basisFun (Fin 2) ℝ i))

def normalPullbackBase (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (f : Model 2 → Completion.Surface d) : Model 2 → Model 2 := normalChartBase S s ∘ f

def normalPullbackChartDensity (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (f : Model 2 → Completion.Surface d) (z : Model 2) : ℝ :=
  localNormalCurvature (S.metricData.normalConnections s) (normalPullbackBase S s f z)
    (fderiv ℝ (normalPullbackBase S s f) z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (fderiv ℝ (normalPullbackBase S s f) z (EuclideanSpace.basisFun (Fin 2) ℝ 1))

theorem curvaturePullbackDensity_eq_chart (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ (f : Model 2 → Completion.Surface d) (s : Completion.Surface d) (z : Model 2),
      ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ f z →
      Completion.surfaceMap d (f z) ∈ (S.metricData.normalCharts s).chart.target →
      curvaturePullbackDensity S f z = normalPullbackChartDensity S s f z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro f s z hf hp
  have hD : fderiv ℝ (normalPullbackBase S s f) z =
      (mfderiv (𝓡 2) 𝓘(ℝ, Model 2) (normalChartBase S s) (f z)).comp
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) f z) := by
    calc
      fderiv ℝ (normalPullbackBase S s f) z =
          mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) (normalPullbackBase S s f) z := by
        apply ContinuousLinearMap.ext
        intro v
        rw [mfderiv_eq_fderiv]
        rfl
      _ = _ := mfderiv_comp z
        ((normalChartBase_smoothAt S s (f z) hp).mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp))
  have hrep := actualNormalCurvature_represents S hS hP s (f z) hp
  dsimp only at hrep
  unfold curvaturePullbackDensity
  rw [hrep]
  unfold normalPullbackChartDensity
  rw [hD]
  rfl

theorem normalPullbackChartDensity_smoothAt (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) :
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ (f : Model 2 → Completion.Surface d) (s : Completion.Surface d) (z : Model 2),
      ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ f z →
      Completion.surfaceMap d (f z) ∈ (S.metricData.normalCharts s).chart.target →
      ContDiffAt ℝ ∞ (normalPullbackChartDensity S s f) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro f s z hf hp
  have hx : ContDiffAt ℝ ∞ (normalPullbackBase S s f) z :=
    ((normalChartBase_smoothAt S s (f z) hp).comp z hf).contDiffAt
  have hD := hx.fderiv_right (m := ∞) (by simp)
  have hv (i : Fin 2) : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (normalPullbackBase S s f) y (EuclideanSpace.basisFun (Fin 2) ℝ i)) z :=
    hD.clm_apply contDiffAt_const
  have ha : ContDiff ℝ ∞ (S.metricData.normalConnections s) := hS.metric.2.1.2.1 s
  have hd := (ha.fderiv_right (m := ∞) (by simp)).contDiffAt.comp z hx
  exact ((hd.clm_apply (hv 0)).clm_apply (hv 1)).sub
    ((hd.clm_apply (hv 1)).clm_apply (hv 0))

theorem curvaturePullbackDensity_continuousOn (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ (f : Model 2 → Completion.Surface d) (U : Set (Model 2)), IsOpen U →
      (∀ z ∈ U, ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ f z) →
      ContinuousOn (curvaturePullbackDensity S f) U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro f U hU hf z hz
  let s := f z
  have hp : Completion.surfaceMap d (f z) ∈ (S.metricData.normalCharts s).chart.target :=
    hS.metric.2.1.1 s
  have hn : ∀ᶠ y in 𝓝 z, Completion.surfaceMap d (f y) ∈
      (S.metricData.normalCharts s).chart.target :=
    (S.completion.surfaceEmbedding.isEmbedding.continuous.continuousAt.comp
      (hf z hz).continuousAt).eventually ((S.metricData.normalCharts s).chart.open_target.mem_nhds hp)
  have he : curvaturePullbackDensity S f =ᶠ[𝓝 z] normalPullbackChartDensity S s f := by
    filter_upwards [hU.mem_nhds hz, hn] with y hy hchart
    exact curvaturePullbackDensity_eq_chart S hS hP f s y (hf y hy) hchart
  have hc : ContinuousAt (normalPullbackChartDensity S s f) z :=
    (normalPullbackChartDensity_smoothAt S hS f s z (hf z hz) hp).continuousAt
  exact (hc.congr_of_eventuallyEq he).continuousWithinAt

theorem original_endOrientationSign_continuousOn (G : Completion.Geometry d) (side : Bool) :
    ContinuousOn (endOrientationSign G side) {z : Model 2 | 0 < z 1} := by
  have hU : IsOpen {z : Model 2 | 0 < z 1} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  intro z hz
  have hc : ContinuousAt (actualEndOrientationDensity G side) z :=
    (actualEndOrientationDensity_continuousOn G side z hz).continuousAt (hU.mem_nhds hz)
  by_cases hp : 0 < actualEndOrientationDensity G side z
  · have hn : ∀ᶠ y in 𝓝 z, 0 < actualEndOrientationDensity G side y :=
      hc.eventually (eventually_gt_nhds hp)
    have he : endOrientationSign G side =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
      filter_upwards [hn] with y hy
      rw [original_endOrientationSign_eq_density_if, if_pos hy]
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt
  · have hneg : actualEndOrientationDensity G side z < 0 :=
      lt_of_le_of_ne (le_of_not_gt hp) (actualEndOrientationDensity_ne_zero G side z hz)
    have hn : ∀ᶠ y in 𝓝 z, actualEndOrientationDensity G side y < 0 :=
      hc.eventually (eventually_lt_nhds hneg)
    have he : endOrientationSign G side =ᶠ[𝓝 z] (fun _ => (-1 : ℝ)) := by
      filter_upwards [hn] with y hy
      rw [original_endOrientationSign_eq_density_if, if_neg (not_lt.mpr hy.le)]
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt

def timeOnePoint (z : Model 2) : Model 2 :=
  z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 + (1 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1

theorem model2_coordinate_eta (z : Model 2) :
    z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 = z := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem timeOne_sign_continuous (G : Completion.Geometry d) (side : Bool) :
    Continuous (fun z : Model 2 => endOrientationSign G side (timeOnePoint z)) := by
  have hq : Continuous (timeOnePoint : Model 2 → Model 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).smul continuous_const).add continuous_const
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz : 0 < (timeOnePoint z) 1 := by simp [timeOnePoint, EuclideanSpace.basisFun_apply]
  have hU : IsOpen {z : Model 2 | 0 < z 1} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  exact ((original_endOrientationSign_continuousOn G side (timeOnePoint z) hz).continuousAt
    (hU.mem_nhds hz)).comp hq.continuousAt

def extendedSignedDensity (S : ASDSetup.Raw.{u} d nu omega) (side : Bool) (z : Model 2) : ℝ :=
  endOrientationSign S.completion side (timeOnePoint z) *
    curvaturePullbackDensity S (extendedSurfaceEndPoint side) z

theorem extendedSignedDensity_eq_original (S : ASDSetup.Raw.{u} d nu omega)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    extendedSignedDensity S side z = surfaceEndDensity S.completion (actualNormalCurvature S) side z := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hsign : endOrientationSign S.completion side z =
      endOrientationSign S.completion side (timeOnePoint z) := by
    simpa only [model2_coordinate_eta, timeOnePoint] using
      original_endOrientationSign_time_eq S.completion side (z 0) (z 1) 1 hz (by norm_num)
  have he := extendedSurfaceEndPoint_eventuallyEq_original (d := d) side z hz
  unfold extendedSignedDensity surfaceEndDensity curvaturePullbackDensity
  rw [hsign, he.eq_of_nhds, he.mfderiv_eq]
  -- The germ equality proves the two endpoint base points equal; the remaining
  -- tangentSpaceCast is only that equality transport, definitionally identity.
  rfl

def endCompactBox : Set (Model 2) :=
  {z | 0 ≤ z 0 ∧ z 0 ≤ 2 * Real.pi ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}

theorem endCompactBox_isCompact : IsCompact endCompactBox := by
  let F : ℝ × ℝ → Model 2 := fun p =>
    p.1 • EuclideanSpace.basisFun (Fin 2) ℝ 0 + p.2 • EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hF : Continuous F :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have he : endCompactBox = F '' ((Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · intro hz
      refine ⟨(z 0, z 1), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩, ?_⟩
      exact model2_coordinate_eta z
    · rintro ⟨⟨theta, t⟩, h, rfl⟩
      change 0 ≤ (F (theta, t)) 0 ∧ (F (theta, t)) 0 ≤ 2 * Real.pi ∧
        0 ≤ (F (theta, t)) 1 ∧ (F (theta, t)) 1 ≤ 1
      simpa [F, EuclideanSpace.basisFun_apply] using
        And.intro h.1.1 (And.intro h.1.2 (And.intro h.2.1 h.2.2))
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image hF

theorem extendedSignedDensity_continuousOn_box (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) (side : Bool) :
    ContinuousOn (extendedSignedDensity S side) endCompactBox := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hU : IsOpen {z : Model 2 | -globalCollarWidth d / 2 < z 1} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  have hd := curvaturePullbackDensity_continuousOn S hS hP (extendedSurfaceEndPoint side)
    {z : Model 2 | -globalCollarWidth d / 2 < z 1} hU
    (fun z hz => extendedSurfaceEndPoint_smoothAt S.completion side z hz)
  apply (timeOne_sign_continuous S.completion side).continuousOn.mul
  apply hd.mono
  intro z hz
  have hw := (globalCollarWidth_properties d).1
  change -globalCollarWidth d / 2 < z 1
  have ht := hz.2.2.1
  linarith

theorem endRegion_measurableSet : MeasurableSet endRegion := by
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact ((isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter (isOpen_lt continuous_const h1))).measurableSet

theorem actualNormalCurvature_finite_end_integrable (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) (side : Bool) :
    IntegrableOn (surfaceEndDensity S.completion (actualNormalCurvature S) side)
      (endRegion ∩ {z : Model 2 | z 1 ≤ 1}) := by
  have hI : IntegrableOn (extendedSignedDensity S side) endCompactBox :=
    (extendedSignedDensity_continuousOn_box S hS hP side).integrableOn_compact endCompactBox_isCompact
  have hsub : endRegion ∩ {z : Model 2 | z 1 ≤ 1} ⊆ endCompactBox := by
    intro z hz
    exact ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2.le, hz.2⟩
  apply (hI.mono_set hsub).congr_fun
  · intro z hz
    exact extendedSignedDensity_eq_original S side z hz.1.2.2
  · exact endRegion_measurableSet.inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1) continuous_const).measurableSet

theorem actualNormalCurvature_end_density_zero_on_tail (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (side : Bool) (z : Model 2) (hz : 1 < z 1) :
    surfaceEndDensity S.completion (actualNormalCurvature S) side z = 0 := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hzero := actualNormalCurvature_surfaceEndPoint_eq_zero_on_tail S hS side z hz
  unfold surfaceEndDensity
  rw [hzero]
  simp

theorem actualNormalCurvature_original_end_integrable (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) (side : Bool) :
    IntegrableOn (surfaceEndDensity S.completion (actualNormalCurvature S) side) endRegion := by
  have hzero : IntegrableOn (surfaceEndDensity S.completion (actualNormalCurvature S) side)
      (endRegion ∩ {z : Model 2 | 1 < z 1}) := by
    have hI : IntegrableOn (fun _ : Model 2 => (0 : ℝ))
        (endRegion ∩ {z : Model 2 | 1 < z 1}) (volume : Measure (Model 2)) := integrableOn_zero
    apply hI.congr_fun
    · intro z hz
      exact (actualNormalCurvature_end_density_zero_on_tail S hS side z hz.2).symm
    · exact endRegion_measurableSet.inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).measurableSet
  have he : (endRegion ∩ {z : Model 2 | z 1 ≤ 1}) ∪
      (endRegion ∩ {z : Model 2 | 1 < z 1}) = endRegion := by
    ext z
    simp only [mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      rcases le_or_gt (z 1) 1 with ht | ht
      · exact Or.inl ⟨hz, ht⟩
      · exact Or.inr ⟨hz, ht⟩
  rw [← he]
  exact (actualNormalCurvature_finite_end_integrable S hS hP side).union hzero

/-- Both literal unbounded endRegion integrals and the inherited proper-source
core integral for the same chosen curvature. All original hypotheses remain. -/
theorem actualNormalCurvature_fullSurfaceIntegrable (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (hP : PositiveNormalConvention S) :
    SurfaceIntegrable S.completion (actualNormalCurvature S) :=
  (actualNormalCurvature_SurfaceIntegrable_iff_ends S hS hP).mpr
    (actualNormalCurvature_original_end_integrable S hS hP)

end KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability

end -- close original EOF noncomputable section

end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability -/
