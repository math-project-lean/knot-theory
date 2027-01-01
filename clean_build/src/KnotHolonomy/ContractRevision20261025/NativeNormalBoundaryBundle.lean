import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
import KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
import KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
import KnotHolonomy.ContractRevision20261025.NativeFixedOriginalEndMetricTransition
import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthParamDerivative
import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndFixedFrameGerm
import KnotHolonomy.ContractRevision20261025.NativeAdaptedChartNormalInverse
import KnotHolonomy.ContractRevision20261025.NativeEuclideanBaseMetric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import KnotHolonomy.Dots.Development.FlatCorrespondence.CircleAngularCovector
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
Exact-source normal-boundary candidate owner.
The original thirteen tail bodies, actual orientation-density revision002,
and actual framing-correction limit revision002 retain their public names
and all declaration/body bytes. Only imports and anonymous boundaries change.
No original object, sign, time domain or mathematical hypothesis is changed.
Native qualification, complete all-owned audit and adoption remain pending.
-/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeNormalTailBundle -/
section

/-!
Exact-source candidate bundle of thirteen unqualified normal-tail modules.
Original public namespaces, declaration statements, and body bytes are retained.
Only imports are relocated and original EOF scopes are explicitly closed.
This changes the compilation owner, not the original geometric hypotheses or goals.
Native SOURCE, all-owned axiom audit, restoration and adoption remain separate.
-/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeNormalLeftConnectionCurvature -/
section

/-!
Curvature integrability of an ACTUAL LEFT-ACTION frame equation.

The equation here is Dg(h)(w) = beta(h) * J(g(w)), for one fixed continuous
linear J.  It is deliberately distinct from the already available right-action
equation involving g(J(w)).  Differentiating twice and using the actual
Schwarz symmetry cancels the scalar-commuting J-square terms.  A nonzero
actual J-column then forces the original localNormalCurvature beta to vanish.

This purely differential lemma neither assumes nor proves a geometric frame
equation or a determinant sign.  Its eventual equation premise is to be
supplied by the separately derived actual canonical-to-original equation.
This source is an unexecuted candidate, not a qualified result.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeNormalLeftConnectionCurvature
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open ContinuousLinearMap

theorem left_transition_rate_derivative_apply
    (beta : Model 2 → Model 2 →L[ℝ] ℝ)
    (g : Model 2 → Model 2 →L[ℝ] Model 2) (J : Model 2 →L[ℝ] Model 2)
    (x u v w : Model 2) (hb : DifferentiableAt ℝ beta x)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => beta y v • J (g y w)) x u =
      beta x v • J (fderiv ℝ g x u w) +
        fderiv ℝ beta x u v • J (g x w) := by
  have hJ := J.hasFDerivAt.comp x
    (hg.hasFDerivAt.clm_apply (hasFDerivAt_const w x))
  have h := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L u)
    ((hb.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).smul hJ).fderiv
  convert! h using 1
  simp only [Function.comp_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.smulRight_apply]

/-- A nonzero actual J-column detects curvature in a left-action frame
equation.  No commutation of J with g is assumed or used. -/
theorem left_transition_rate_closed
    (beta : Model 2 → Model 2 →L[ℝ] ℝ)
    (g : Model 2 → Model 2 →L[ℝ] Model 2) (J : Model 2 →L[ℝ] Model 2)
    (x u v w : Model 2) (hb : DifferentiableAt ℝ beta x)
    (hg : ContDiffAt ℝ ∞ g x) (hnz : J (g x w) ≠ 0)
    (hlaw : ∀ᶠ y in 𝓝 x, ∀ r t : Model 2,
      fderiv ℝ g y r t = beta y r • J (g y t)) :
    localNormalCurvature beta x u v = 0 := by
  have hnow := hlaw.self_of_nhds
  have hsecond (r s t : Model 2) :
      fderiv ℝ (fderiv ℝ g) x r s t =
        beta x s • J (fderiv ℝ g x r t) +
          fderiv ℝ beta x r s • J (g x t) := by
    have heq : (fun y => fderiv ℝ g y s t) =ᶠ[𝓝 x]
        (fun y => beta y s • J (g y t)) := hlaw.mono (fun _ hy => hy s t)
    have hd := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L r)
      (heq.fderiv_eq (𝕜 := ℝ))
    rw [second_transition_derivative_apply g x r s t hg,
      left_transition_rate_derivative_apply beta g J x r s t hb
        (hg.differentiableAt (by simp))] at hd
    exact hd
  have h₁ := hsecond u v w
  have h₂ := hsecond v u w
  rw [hnow u w, map_smul] at h₁
  rw [hnow v w, map_smul] at h₂
  have hs : fderiv ℝ (fderiv ℝ g) x u v w =
      fderiv ℝ (fderiv ℝ g) x v u w :=
    congrArg (fun L : Model 2 →L[ℝ] Model 2 => L w)
      ((hg.isSymmSndFDerivAt (by simp)).eq u v)
  have he := h₁.symm.trans (hs.trans h₂)
  have hc : beta x v • (beta x u • J (J (g x w))) =
      beta x u • (beta x v • J (J (g x w))) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hc] at he
  have hscalar : fderiv ℝ beta x u v = fderiv ℝ beta x v u :=
    smul_left_injective ℝ hnz (add_left_cancel he)
  exact sub_eq_zero.mpr hscalar

theorem localNormalCurvature_neg (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (x u v : Model 2) :
    localNormalCurvature (fun y => -a y) x u v = -localNormalCurvature a x u v := by
  change fderiv ℝ (-a) x u v - fderiv ℝ (-a) x v u =
    -(fderiv ℝ a x u v - fderiv ℝ a x v u)
  rw [fderiv_neg]
  change -(fderiv ℝ a x u v) - -(fderiv ℝ a x v u) =
    -(fderiv ℝ a x u v - fderiv ℝ a x v u)
  ring

/-- The geometrically natural zero-connection form of the left-action
equation.  The original positive sign in Dg + a*J(g) = 0 is preserved. -/
theorem left_parallel_frame_curvature_zero
    (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (g : Model 2 → Model 2 →L[ℝ] Model 2) (J : Model 2 →L[ℝ] Model 2)
    (x u v w : Model 2) (ha : DifferentiableAt ℝ a x)
    (hg : ContDiffAt ℝ ∞ g x) (hnz : J (g x w) ≠ 0)
    (hlaw : ∀ᶠ y in 𝓝 x, ∀ r t : Model 2,
      fderiv ℝ g y r t + a y r • J (g y t) = 0) :
    localNormalCurvature a x u v = 0 := by
  have he : ∀ᶠ y in 𝓝 x, ∀ r t : Model 2,
      fderiv ℝ g y r t = (-a y) r • J (g y t) := by
    filter_upwards [hlaw] with y hy
    intro r t
    have h := eq_neg_of_add_eq_zero_left (hy r t)
    simpa only [ContinuousLinearMap.neg_apply, neg_smul] using h
  have hc := left_transition_rate_closed (fun y => -a y) g J x u v w ha.neg hg hnz he
  rw [localNormalCurvature_neg] at hc
  exact neg_eq_zero.mp hc

end KnotHolonomy.ContractRevision20261025.NativeNormalLeftConnectionCurvature

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeNormalLeftConnectionCurvature -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeConeMetricAxisLimit -/
section

/-!
The normal remainder of the ORIGINAL cone tensor vanishes in the actual
horizontal-normal axis limit.  The uniform bound is applied before any
normal-frame orthogonality or approaching-angle limit is available.

The final theorem uses the literal transition between two actual adapted
charts of the same completion and its actual derivatives.  Its lower-left
axis block vanishes by the already proved actual surface equation.  The
normal-base block is left unrestricted.  The original cone integer, supplied
base metric and supplied normal connection are unchanged.

This is a limit of the normal remainder after subtracting the actual base
metric term.  It does not by itself prove that the base-normal first jet
vanishes, because the complete metric identity and the base-tensor limit
must still be joined.  All fresh imports and this source are candidates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeConeMetricAxisLimit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

theorem normalRadius_continuous : Continuous (normalRadius : Model 4 → ℝ) := by
  delta normalRadius
  exact Real.continuous_sqrt.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).pow 2))

theorem normalRadius_axisCoordinates (x : Model 2) :
    normalRadius (axisCoordinates x) = 0 := by
  delta normalRadius
  simp [axis_formula, EuclideanSpace.basisFun_apply]

/-- A uniform limit statement for the literal normal remainder.  The point
approaches the axis and the first vector approaches a horizontal vector.
The other vector and the actual connection evaluations merely have their
ordinary finite limits.  No normal angle is selected or assumed convergent. -/
theorem coneTensor_normal_remainder_tendsto_zero
    {ι : Type*} (l : Filter ι) (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : Continuous a)
    (Z U V : ι → Model 4) (z u v : Model 4)
    (hZ : Tendsto Z l (𝓝 z)) (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v))
    (hz : normalRadius z = 0) (hu : normalRadius u = 0)
    (haxis : ∀ᶠ i in l, ¬ (Z i 2 = 0 ∧ Z i 3 = 0)) :
    Tendsto (fun i => coneTensor nu b a (Z i) (U i) (V i) -
      coneBaseTensor b (Z i) (U i) (V i)) l (𝓝 0) := by
  have hRZ : Tendsto (fun i => normalRadius (Z i)) l (𝓝 0) := by
    simpa only [Function.comp_def, hz] using (normalRadius_continuous.tendsto z).comp hZ
  have hRU : Tendsto (fun i => normalRadius (U i)) l (𝓝 0) := by
    simpa only [Function.comp_def, hu] using (normalRadius_continuous.tendsto u).comp hU
  have hRV : Tendsto (fun i => normalRadius (V i)) l (𝓝 (normalRadius v)) :=
    (normalRadius_continuous.tendsto v).comp hV
  have hBZ : Tendsto (fun i => baseCoordinates (Z i)) l (𝓝 (baseCoordinates z)) :=
    by simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto z).comp hZ
  have hBU : Tendsto (fun i => baseCoordinates (U i)) l (𝓝 (baseCoordinates u)) :=
    by simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto u).comp hU
  have hBV : Tendsto (fun i => baseCoordinates (V i)) l (𝓝 (baseCoordinates v)) :=
    by simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto v).comp hV
  have hEval : Continuous (fun p : (Model 2 →L[ℝ] ℝ) × Model 2 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hAU : Tendsto (fun i => a (baseCoordinates (Z i)) (baseCoordinates (U i)))
      l (𝓝 (a (baseCoordinates z) (baseCoordinates u))) :=
    (hEval.tendsto _).comp
      (((ha.tendsto (baseCoordinates z)).comp hBZ).prodMk_nhds hBU)
  have hAV : Tendsto (fun i => a (baseCoordinates (Z i)) (baseCoordinates (V i)))
      l (𝓝 (a (baseCoordinates z) (baseCoordinates v))) :=
    (hEval.tendsto _).comp
      (((ha.tendsto (baseCoordinates z)).comp hBZ).prodMk_nhds hBV)
  let bound : ι → ℝ := fun i => normalRadius (U i) * normalRadius (V i) +
    ((normalRadius (U i) + normalRadius (Z i) *
        |a (baseCoordinates (Z i)) (baseCoordinates (U i))|) *
      (normalRadius (V i) + normalRadius (Z i) *
        |a (baseCoordinates (Z i)) (baseCoordinates (V i))|)) / (nu : ℝ)^2
  have hbound : Tendsto bound l (𝓝 0) := by
    simpa only [zero_mul, zero_add, zero_div] using
      (hRU.mul hRV).add
        (((hRU.add (hRZ.mul hAU.abs)).mul (hRV.add (hRZ.mul hAV.abs))).div_const
          ((nu : ℝ)^2))
  rw [Metric.tendsto_nhds] at hbound ⊢
  intro ε hε
  filter_upwards [hbound ε hε, haxis] with i hi hia
  have hb := coneTensor_normal_remainder_abs_le nu b a (Z i) (U i) (V i) hia
  rw [Real.dist_eq, sub_zero] at hi ⊢
  exact (hb.trans (le_abs_self (bound i))).trans_lt hi

variable {K : Representative} {d : ImmersedDisk K}

/-- The scalar limit above applied to the ACTUAL fixed-chart transition and
its actual horizontal and normal derivatives on a genuine overlap.  This is
the normal-remainder step in the first base-normal jet argument. -/
theorem chartTransition_horizontal_normal_remainder_tendsto_zero
    {ι : Type*} (l : Filter ι) (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x h w : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (Z : ι → Model 4) (hZ : Tendsto Z l (𝓝 (axisCoordinates x)))
    (hsource : ∀ᶠ i in l, Z i ∈ C.chart.source ∧ C.chart (Z i) ∈ D.chart.target ∧
      ¬ (Z i 2 = 0 ∧ Z i 3 = 0)) :
    let F := chartTransition G C D
    Tendsto (fun i => coneTensor nu b a (F (Z i))
        (fderiv ℝ F (Z i) (axisCoordinates h))
        (fderiv ℝ F (Z i) (normalInclusion w)) -
      coneBaseTensor b (F (Z i))
        (fderiv ℝ F (Z i) (axisCoordinates h))
        (fderiv ℝ F (Z i) (normalInclusion w))) l (𝓝 0) := by
  let F := chartTransition G C D
  have hF : ContDiffAt ℝ ∞ F (axisCoordinates x) :=
    chartTransition_contDiffAt G C D (axisCoordinates x) hx hy
  have hdF : ContinuousAt (fderiv ℝ F) (axisCoordinates x) :=
    (hF.fderiv_right (m := ∞) (by simp)).continuousAt
  have hU : Tendsto (fun i => fderiv ℝ F (Z i) (axisCoordinates h)) l
      (𝓝 (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))) :=
    (hdF.clm_apply continuousAt_const).tendsto.comp hZ
  have hV : Tendsto (fun i => fderiv ℝ F (Z i) (normalInclusion w)) l
      (𝓝 (fderiv ℝ F (axisCoordinates x) (normalInclusion w))) :=
    (hdF.clm_apply continuousAt_const).tendsto.comp hZ
  have hzaxis : normalRadius (F (axisCoordinates x)) = 0 := by
    dsimp only [F]
    rw [chartTransition_axis G C D x hx hy]
    exact normalRadius_axisCoordinates _
  have huaxis : normalRadius
      (fderiv ℝ F (axisCoordinates x) (axisCoordinates h)) = 0 := by
    dsimp only [F]
    rw [chartTransition_axis_fderiv G C D x h hx hy]
    exact normalRadius_axisCoordinates _
  have haxis : ∀ᶠ i in l, ¬ (F (Z i) 2 = 0 ∧ F (Z i) 3 = 0) := by
    filter_upwards [hsource] with i hi
    exact chartTransition_off_axis G C D (Z i) hi.1 hi.2.1 hi.2.2
  exact coneTensor_normal_remainder_tendsto_zero l nu b a ha.continuous
    (fun i => F (Z i))
    (fun i => fderiv ℝ F (Z i) (axisCoordinates h))
    (fun i => fderiv ℝ F (Z i) (normalInclusion w))
    (F (axisCoordinates x))
    (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))
    (fderiv ℝ F (axisCoordinates x) (normalInclusion w))
    (hF.continuousAt.tendsto.comp hZ) hU hV hzaxis huaxis haxis

end KnotHolonomy.ContractRevision20261025.NativeConeMetricAxisLimit

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeConeMetricAxisLimit -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeCanonicalEndSourceDerivative -/
section

/-!
The genuine first derivative block of the original model4EndSourcePartial.

The longitude component is obtained from the selected actual inverse-arclength
derivative, with the true knot speed visible. The time component remains the
derivative of the actual PositiveTime chart inverse on its genuine target.
The original normal coordinate is unchanged. No identity time chart or assigned
unit longitudinal tangent is assumed.

The resulting source product-metric identity supplies the actual horizontal /
normal zero pairing and the actual normal-normal cone pairing in ONE FIXED
original chart of the SAME arbitrary Raw. The chart index stays fixed in every
derivative. No vanishing target jet, orthogonal transition, normal-connection
law, curvature or integrability conclusion is an input.

Uncompiled source draft. Its fresh fixed-original metric/chart dependencies
still require their own exact native qualifications. The first and second
target base-normal jets and their limiting arguments are not proved here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndSourceDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalEndMetricTransition
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The literal first projection of the already constructed coordinate order.
This is a coordinate linear map, not a new norm or metric identification. -/
def sourceSpatialCoordinates : Model 4 →L[ℝ] (ℝ × Model 2) :=
  (ContinuousLinearMap.fst ℝ (ℝ × Model 2) ℝ).comp
    endCoordinateOrder.toContinuousLinearMap

theorem sourceSpatialCoordinates_apply (z : Model 4) :
    sourceSpatialCoordinates z = (z 0, endNormalCoordinates z) := rfl

/-- The genuine time-chart inverse derivative, without replacing the chart. -/
def sourceTimeVelocity (t : Completion.PositiveTime) (r a : ℝ) : ℝ :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (chartAt ℝ t).symm r a

theorem sourceTimeVelocity_zero (t : Completion.PositiveTime) (r : ℝ) :
    sourceTimeVelocity t r 0 = 0 := by
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (chartAt ℝ t).symm r (0 : ℝ) = 0
  exact map_zero _

/-- Every component is the actual derivative of the original source map.
The exact chart source is retained, in particular the true time target. -/
theorem uniformEndSourceVelocity_formula (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) (z : Model 4)
    (hz : z ∈ (model4EndSourcePartial L c t).source) (v : Model 4) :
    uniformEndSourceVelocity L c t z v =
      ((v 0 • ((tubeLongitudinalSpeed L ((tubeArclengthChart L c).symm (z 0)))⁻¹ •
          DiagramReparametrization.angularDirection ((tubeArclengthChart L c).symm (z 0))),
        endNormalCoordinates v), sourceTimeVelocity t (z 1) (v 1)) := by
  let Q := sourceSpatialCoordinates
  let T : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 4)
  have hQ : MDifferentiableAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ × Model 2) Q z :=
    Q.differentiableAt.mdifferentiableAt
  have hT : MDifferentiableAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) T z :=
    T.differentiableAt.mdifferentiableAt
  have hp := (tubeArclengthSourceParam_contMDiff L c).mdifferentiable (by simp) (Q z)
  have hzt : z 1 ∈ (chartAt ℝ t).target :=
    ((model4EndSourcePartial_source_iff L c t z).mp hz).2
  have htOn : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
      (chartAt ℝ t).symm (chartAt ℝ t).target := contMDiffOn_chart_symm
  have ht : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (chartAt ℝ t).symm (T z) :=
    (htOn.contMDiffAt ((chartAt ℝ t).open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
  have hQv : mfderiv 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ × Model 2) Q z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Q z)).symm (Q v) := by
    rw [mfderiv_eq_fderiv,Q.fderiv] <;> rfl
  have hTv : mfderiv 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) T z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = v 1 := by
    rw [mfderiv_eq_fderiv,T.fderiv] <;> rfl
  have hsp : mfderiv 𝓘(ℝ,Model 4) sourceModel (tubeArclengthSourceParam L c ∘ Q) z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
      (v 0 • ((tubeLongitudinalSpeed L ((tubeArclengthChart L c).symm (z 0)))⁻¹ •
          DiagramReparametrization.angularDirection ((tubeArclengthChart L c).symm (z 0))),
        endNormalCoordinates v) := by
    have hc := mfderiv_comp_apply z hp hQ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    rw [hQv,tubeArclengthSourceParam_mfderiv] at hc
    exact hc
  have htm : mfderiv 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) ((chartAt ℝ t).symm ∘ T) z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
        sourceTimeVelocity t (z 1) (v 1) := by
    have hc := mfderiv_comp_apply z ht hT
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    rw [hTv] at hc
    exact hc
  change mfderiv 𝓘(ℝ,Model 4) endTubeModel
    (fun y => ((tubeArclengthSourceParam L c ∘ Q) y,((chartAt ℝ t).symm ∘ T) y)) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = _
  rw [mfderiv_prodMk (hp.comp z hQ) (ht.comp z hT)]
  exact Prod.ext hsp htm

/-- The SAME actual derivative in the SAME literal product-end tensor.
This abbreviation does not install a metric or change a tangent carrier. -/
def sourceProductMetric (L : Representative) (n : ℝ) (c : Circle)
    (t : Completion.PositiveTime) (z v w : Model 4) : ℝ :=
  let q := model4EndSourcePartial L c t z
  let V := uniformEndSourceVelocity L c t z v
  let W := uniformEndSourceVelocity L c t z w
  V.2 * W.2 + tubeProductConeTensor L n q.1 V.1 W.1

/-- The actual nonunit knot speed and its proved inverse-arclength factors
are both displayed before any scalar cancellation. -/
theorem sourceProductMetric_true_speed (L : Representative) (n : ℝ) (c : Circle)
    (t : Completion.PositiveTime) (z : Model 4)
    (hz : z ∈ (model4EndSourcePartial L c t).source) (v w : Model 4) :
    sourceProductMetric L n c t z v w =
      sourceTimeVelocity t (z 1) (v 1) * sourceTimeVelocity t (z 1) (w 1) +
        (tubeLongitudinalSpeed L ((tubeArclengthChart L c).symm (z 0)) ^ 2 *
          (v 0 * (tubeLongitudinalSpeed L ((tubeArclengthChart L c).symm (z 0)))⁻¹) *
          (w 0 * (tubeLongitudinalSpeed L ((tubeArclengthChart L c).symm (z 0)))⁻¹) +
          NormalCone.metric n (endNormalCoordinates z) (endNormalCoordinates v)
            (endNormalCoordinates w)) := by
  change (uniformEndSourceVelocity L c t z v).2 * (uniformEndSourceVelocity L c t z w).2 +
    tubeProductConeTensor L n (model4EndSourcePartial L c t z).1
      (uniformEndSourceVelocity L c t z v).1 (uniformEndSourceVelocity L c t z w).1 = _
  rw [tubeProductConeTensor_apply,uniformEndSourceVelocity_formula L c t z hz v,
    uniformEndSourceVelocity_formula L c t z hz w, model4EndSourcePartial_apply]
  simp only [map_smul,tubeLongitudeForm_angularDirection,smul_eq_mul,mul_one]

/-- Actual arclength cancellation uses the proved positive TRUE knot speed.
The genuine time-chart derivative and original normal cone remain explicit. -/
theorem sourceProductMetric_split (L : Representative) (n : ℝ) (c : Circle)
    (t : Completion.PositiveTime) (z : Model 4)
    (hz : z ∈ (model4EndSourcePartial L c t).source) (v w : Model 4) :
    sourceProductMetric L n c t z v w =
      sourceTimeVelocity t (z 1) (v 1) * sourceTimeVelocity t (z 1) (w 1) + v 0 * w 0 +
        NormalCone.metric n (endNormalCoordinates z) (endNormalCoordinates v)
          (endNormalCoordinates w) := by
  rw [sourceProductMetric_true_speed L n c t z hz v w]
  have hs := (tubeLongitudinalSpeed_pos L ((tubeArclengthChart L c).symm (z 0))).ne'
  have hl : tubeLongitudinalSpeed L ((tubeArclengthChart L c).symm (z 0)) ^ 2 *
      (v 0 * (tubeLongitudinalSpeed L ((tubeArclengthChart L c).symm (z 0)))⁻¹) *
      (w 0 * (tubeLongitudinalSpeed L ((tubeArclengthChart L c).symm (z 0)))⁻¹) = v 0 * w 0 := by
    field_simp [hs] <;> ring
  rw [hl]
  ring

/-- Genuine source horizontal/normal orthogonality. The two hypotheses only
specify the displayed vectors' coordinate blocks, not any target chart jet. -/
theorem sourceProductMetric_base_normal_zero (L : Representative) (n : ℝ) (c : Circle)
    (t : Completion.PositiveTime) (z : Model 4)
    (hz : z ∈ (model4EndSourcePartial L c t).source) (v w : Model 4)
    (hv : v 2 = 0 ∧ v 3 = 0) (hw : w 0 = 0 ∧ w 1 = 0) :
    sourceProductMetric L n c t z v w = 0 := by
  rw [sourceProductMetric_split L n c t z hz v w]
  have hvn : endNormalCoordinates v = 0 := (endNormalCoordinates_zero_iff v).mpr hv
  rw [hvn,hw.1,hw.2,sourceTimeVelocity_zero]
  change _ + _ + (NormalCone.radialForm (endNormalCoordinates z) (0 : Model 2) *
    NormalCone.radialForm (endNormalCoordinates z) (endNormalCoordinates w) +
    NormalCone.coneAngularForm n (endNormalCoordinates z) (0 : Model 2) *
    NormalCone.coneAngularForm n (endNormalCoordinates z) (endNormalCoordinates w)) = 0
  simp only [map_zero,mul_zero,zero_mul,add_zero,zero_add]

/-- Genuine normal-normal source pairing, with the ORIGINAL normal cone. -/
theorem sourceProductMetric_normal_normal (L : Representative) (n : ℝ) (c : Circle)
    (t : Completion.PositiveTime) (z : Model 4)
    (hz : z ∈ (model4EndSourcePartial L c t).source) (v w : Model 4)
    (hv : v 0 = 0 ∧ v 1 = 0) (hw : w 0 = 0 ∧ w 1 = 0) :
    sourceProductMetric L n c t z v w =
      NormalCone.metric n (endNormalCoordinates z) (endNormalCoordinates v)
        (endNormalCoordinates w) := by
  rw [sourceProductMetric_split L n c t z hz v w]
  simp only [hv.1,hv.2,hw.1,hw.2,sourceTimeVelocity_zero,zero_mul,zero_add]

/-- The actual mixed tensor identity in ONE FIXED original chart of the SAME
Raw. All chart, radius, off-axis and original time > 1 restrictions remain. -/
theorem fixedOriginalCone_base_normal_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (z : Model 4)
    (hz : z ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart z ∈
      (S.metricData.normalCharts s).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t z).2.val)
    (hr : normalRadius z ≤ innerRadius (endKnot (K := K) side))
    (v w : Model 4) (hv : v 2 = 0 ∧ v 3 = 0) (hw : w 0 = 0 ∧ w 1 = 0) :
    let F := chartTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s)
    coneTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
      (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) = 0 := by
  have hp : z ∈ (model4EndSourcePartial (endKnot (K := K) side) c t).source := by
    apply (model4EndSourcePartial_source_iff _ c t z).mpr
    have hh := (uniformEndNormalChart_source_iff S.completion side c t z).mp hz
    exact ⟨hh.1,hh.2.1⟩
  exact (fixedOriginalCone_in_uniformEndChart S hS s side c t z hz hy hn ht hr v w).trans
    (sourceProductMetric_base_normal_zero (endKnot (K := K) side) (nu : ℝ) c t z hp v w hv hw)

/-- The companion actual normal-normal identity for the later first-jet
isometry limit. No isometry or normal frame is assumed here. -/
theorem fixedOriginalCone_normal_normal
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (z : Model 4)
    (hz : z ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart z ∈
      (S.metricData.normalCharts s).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t z).2.val)
    (hr : normalRadius z ≤ innerRadius (endKnot (K := K) side))
    (v w : Model 4) (hv : v 0 = 0 ∧ v 1 = 0) (hw : w 0 = 0 ∧ w 1 = 0) :
    let F := chartTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s)
    coneTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
      (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
        NormalCone.metric (nu : ℝ) (endNormalCoordinates z) (endNormalCoordinates v)
          (endNormalCoordinates w) := by
  have hp : z ∈ (model4EndSourcePartial (endKnot (K := K) side) c t).source := by
    apply (model4EndSourcePartial_source_iff _ c t z).mpr
    have hh := (uniformEndNormalChart_source_iff S.completion side c t z).mp hz
    exact ⟨hh.1,hh.2.1⟩
  exact (fixedOriginalCone_in_uniformEndChart S hS s side c t z hz hy hn ht hr v w).trans
    (sourceProductMetric_normal_normal (endKnot (K := K) side) (nu : ℝ) c t z hp v w hv hw)

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndSourceDerivative

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeCanonicalEndSourceDerivative -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndFixedChartCoordinates -/
section

/-!
Actual original-end parameters in ONE FIXED pair of adapted charts.

The original max(time,0) tube is smooth at each strictly positive time.  A
positive clipping is used only as a smooth local representative and is proved
equal to the original map on a genuine neighborhood.  The chart inverse of
the actual zero tube lies on the original axis by its surface equation.

The true inverse-chart germ and chain rule then factor the derivative-defined
raw frame through the actual normal transition.  The full fiber derivative
need not have zero base component: the already established horizontal-normal
annihilation justifies the projected factorization.  In the canonical chart
the raw normal frame is identity on a genuine neighborhood for that SAME
fixed chart, giving the actual base reparametrization used in end rates.

No metric, orientation, connection, rate or tail conclusion is assumed here.
This source is a candidate, without native qualification or adoption credit.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalEndFixedChartCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTransition
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndFixedFrameGerm
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndMetricTransport
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartNormalInverse
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

variable {K : Representative} {d : ImmersedDisk K}

/-- Smoothness in the literal original longitude/time parameters at positive
time, with the original end map and original normal fiber unchanged. -/
theorem originalEndTube_base_contMDiffAt (G : Completion.Geometry d)
    (side : Bool) (z v : Model 2) (hz : 0 < z 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞
      (fun y : Model 2 => originalEndTube (d := d) side y v) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let τ : Model 2 → Completion.PositiveTime := fun y =>
    ⟨max (y 1) (z 1 / 2), lt_of_lt_of_le (half_pos hz) (le_max_right _ _)⟩
  let q : Model 2 → EndTubeSource := fun y => ((Circle.exp (y 0), v), τ y)
  have hzhalf : z 1 / 2 < z 1 := by linarith
  have hnear : ∀ᶠ y : Model 2 in 𝓝 z, z 1 / 2 < y 1 :=
    (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mem_nhds hzhalf
  have hτeq : (Subtype.val ∘ τ) =ᶠ[𝓝 z] (fun y : Model 2 => y 1) := by
    filter_upwards [hnear] with y hy
    exact max_eq_left hy.le
  have h1 : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun y : Model 2 => y 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contMDiff.contMDiffAt
  have hτ : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ τ z :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen τ z).mp
      (h1.congr_of_eventuallyEq hτeq)
  have h0 : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun y : Model 2 => y 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contMDiff.contMDiffAt
  have hq : ContMDiffAt 𝓘(ℝ, Model 2) endTubeModel ∞ q z :=
    ((contMDiff_circleExp.contMDiffAt.comp z h0).prodMk contMDiffAt_const).prodMk hτ
  have heq : (fun y : Model 2 => originalEndTube (d := d) side y v)
      =ᶠ[𝓝 z] (fun y => endTube d side (q y)) := by
    filter_upwards [hnear] with y hy
    have hy0 : 0 < y 1 := lt_trans (half_pos hz) hy
    have ht : τ y = (⟨y 1, hy0⟩ : Completion.PositiveTime) :=
      Subtype.ext (max_eq_left hy.le)
    change originalEndTube (d := d) side y v =
      endTube d side ((Circle.exp (y 0), v), τ y)
    rw [ht]
    exact (endTube_eq_originalEndTube side y v hy0).symm
  exact (((endTube_smooth G side) (q z)).comp z hq).congr_of_eventuallyEq heq

/-- The original zero fiber has axis coordinates in every actual adapted
chart containing that SAME surface point. -/
theorem originalEndTube_inverse_axis (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2)
    (hy : originalEndTube (d := d) side z 0 ∈ C.chart.target) :
    C.chart.symm (originalEndTube (d := d) side z 0) =
      axisCoordinates (baseCoordinates
        (C.chart.symm (originalEndTube (d := d) side z 0))) := by
  let ξ := C.chart.symm (originalEndTube (d := d) side z 0)
  have hξ : ξ ∈ C.chart.source := C.chart.map_target hy
  have hs : C.chart ξ ∈ range (Completion.surfaceMap d) := by
    change C.chart (C.chart.symm (originalEndTube (d := d) side z 0)) ∈ _
    rw [C.chart.right_inv hy, originalEndTube_zero]
    exact mem_range_self _
  have hn : ξ 2 = 0 ∧ ξ 3 = 0 := (C.surface_iff ξ hξ).mp hs
  exact (axis_base ξ hn.1 hn.2).symm

/-- Smooth actual base coordinates of the original zero tube in a chart
which is fixed before the original end parameter varies. -/
theorem originalEndTube_inverse_base_contDiffAt (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2)
    (hz : 0 < z 1)
    (hy : originalEndTube (d := d) side z 0 ∈ C.chart.target) :
    ContDiffAt ℝ ∞ (fun y : Model 2 => baseCoordinates
      (C.chart.symm (originalEndTube (d := d) side y 0))) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hi := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hy)
  have hf := originalEndTube_base_contMDiffAt G side z 0 hz
  have hc := (hi.comp z hf).contDiffAt
  exact baseProjection.contDiff.contDiffAt.comp z hc

/-- The genuine fiber derivative factors through the actual chart
transition.  No vanishing of its full base component is needed or assumed. -/
theorem originalEndTube_normal_transition_factorization (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (side : Bool) (z : Model 2)
    (hz : 0 < z 1)
    (hC : originalEndTube (d := d) side z 0 ∈ C.chart.target)
    (hD : originalEndTube (d := d) side z 0 ∈ D.chart.target) :
    endNormalTransitionInFrame G D (originalEndTube (d := d)) side z =
      (normalTransition G C D (baseCoordinates
        (C.chart.symm (originalEndTube (d := d) side z 0)))).comp
      (endNormalTransitionInFrame G C (originalEndTube (d := d)) side z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let f := originalEndTube (d := d) side z
  let H : Model 2 → Model 4 := fun v => C.chart.symm (f v)
  let F := chartTransition G C D
  let x := baseCoordinates (H 0)
  have haxis : H 0 = axisCoordinates x := originalEndTube_inverse_axis G C side z hC
  have hx : axisCoordinates x ∈ C.chart.source := by
    rw [← haxis]
    exact C.chart.map_target hC
  have hp : C.chart (axisCoordinates x) = f 0 := by
    rw [← haxis]
    exact C.chart.right_inv hC
  have hy : C.chart (axisCoordinates x) ∈ D.chart.target := by
    rw [hp]
    exact hD
  have hf := originalEndTube_fiber_contMDiff G side z hz
  have hc := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hC)
  have hH : DifferentiableAt ℝ H 0 :=
    ((hc.comp (0 : Model 2) (hf 0)).contDiffAt).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F (H 0) := by
    rw [haxis]
    exact (chartTransition_contDiffAt G C D (axisCoordinates x) hx hy).differentiableAt (by simp)
  have htarget : ∀ᶠ v : Model 2 in 𝓝 (0 : Model 2), f v ∈ C.chart.target :=
    hf.continuous.continuousAt.preimage_mem_nhds (C.chart.open_target.mem_nhds hC)
  have he : (fun v : Model 2 => D.chart.symm (f v)) =ᶠ[𝓝 (0 : Model 2)] F ∘ H := by
    filter_upwards [htarget] with v hv
    change D.chart.symm (f v) = D.chart.symm (C.chart (C.chart.symm (f v)))
    rw [C.chart.right_inv hv]
  have hd : fderiv ℝ (fun v : Model 2 => D.chart.symm (f v)) 0 =
      (fderiv ℝ F (H 0)).comp (fderiv ℝ H 0) :=
    (he.fderiv_eq (𝕜 := ℝ)).trans (hF.hasFDerivAt.comp 0 hH.hasFDerivAt).fderiv
  apply ContinuousLinearMap.ext
  intro v
  change normalProjection (fderiv ℝ (fun v : Model 2 => D.chart.symm (f v)) 0 v) =
    normalTransition G C D x (normalProjection (fderiv ℝ H 0 v))
  rw [hd]
  change normalProjection (fderiv ℝ F (H 0) (fderiv ℝ H 0 v)) = _
  rw [haxis]
  exact chartTransition_normal_derivative_factorization G C D x (fderiv ℝ H 0 v) hx hy

/-- Actual zero-fiber base coordinates transform by the actual base
transition.  The inverse identity is used only on its true chart target. -/
theorem originalEndTube_base_transition (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (side : Bool) (z : Model 2)
    (hC : originalEndTube (d := d) side z 0 ∈ C.chart.target) :
    baseCoordinates (D.chart.symm (originalEndTube (d := d) side z 0)) =
      baseTransition G C D (baseCoordinates
        (C.chart.symm (originalEndTube (d := d) side z 0))) := by
  change _ = baseCoordinates (D.chart.symm (C.chart (axisCoordinates
    (baseCoordinates (C.chart.symm (originalEndTube (d := d) side z 0))))))
  rw [← originalEndTube_inverse_axis G C side z hC, C.chart.right_inv hC]

/-- Recover the whole actual source of a zero tube in one fixed canonical
chart.  In particular its time is the literal original positive end time. -/
theorem uniformEnd_original_zero_source_recovery (G : Completion.Geometry d)
    (side : Bool) (c : Circle) (t : Completion.PositiveTime) (z : Model 2)
    (hz : 0 < z 1)
    (hy : originalEndTube (d := d) side z 0 ∈
      (uniformEndNormalChart G side c t).chart.target) :
    let C := uniformEndNormalChart G side c t
    let x := baseCoordinates (C.chart.symm (originalEndTube (d := d) side z 0))
    model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x) =
      ((Circle.exp (z 0), 0), (⟨z 1, hz⟩ : Completion.PositiveTime)) := by
  let C := uniformEndNormalChart G side c t
  let P := model4EndSourcePartial (endKnot (K := K) side) c t
  let ξ := C.chart.symm (originalEndTube (d := d) side z 0)
  let q : EndTubeSource := ((Circle.exp (z 0), 0), (⟨z 1, hz⟩ : Completion.PositiveTime))
  have hξ : ξ ∈ C.chart.source := C.chart.map_target hy
  have hP : P ξ ∈ uniformEndSource K side := by
    change ‖(P ξ).1.2‖ < tubeRadius (endKnot (K := K) side)
    rw [model4EndSourcePartial_normal, ← original_normalRadius_eq_norm]
    exact ((uniformEndNormalChart_source_iff G side c t ξ).mp hξ).2.2
  have hq : q ∈ uniformEndSource K side := by
    change ‖(0 : Model 2)‖ < tubeRadius (endKnot (K := K) side)
    simpa only [norm_zero] using tubeRadius_pos (endKnot (K := K) side)
  have he : endTube d side (P ξ) = endTube d side q := by
    rw [← uniformEndNormalChart_apply, endTube_eq_originalEndTube side z 0 hz]
    exact C.chart.right_inv hy
  have hi : P ξ = q := endTube_injOn_uniform G side hP hq he
  have haxis := originalEndTube_inverse_axis G C side z hy
  change P (axisCoordinates (baseCoordinates ξ)) = q
  rw [← haxis]
  exact hi

/-- On a genuine base neighborhood, the raw original frame in one fixed D
is the actual canonical-to-D transition composed with actual base coordinates.
The canonical C is fixed throughout this equality. -/
theorem uniformEnd_original_frame_factorization_eventually (G : Completion.Geometry d)
    (D : AdaptedNormalChart G) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (z : Model 2) (hz : 0 < z 1)
    (hC : originalEndTube (d := d) side z 0 ∈
      (uniformEndNormalChart G side c t).chart.target)
    (hD : originalEndTube (d := d) side z 0 ∈ D.chart.target) :
    let C := uniformEndNormalChart G side c t
    endNormalTransitionInFrame G D (originalEndTube (d := d)) side =ᶠ[𝓝 z]
      (fun y : Model 2 => normalTransition G C D (baseCoordinates
        (C.chart.symm (originalEndTube (d := d) side y 0)))) := by
  let C := uniformEndNormalChart G side c t
  filter_upwards [originalEndTube_target_eventually G C side z 0 hz hC,
    originalEndTube_target_eventually G D side z 0 hz hD] with y hyC hyD
  rw [originalEndTube_normal_transition_factorization G C D side y hyC.1 hyC.2 hyD.2,
    (uniformEnd_rawFiber_germ_and_transition G side c t y hyC.1 hyC.2).2,
    ContinuousLinearMap.comp_id]

end KnotHolonomy.ContractRevision20261025.NativeOriginalEndFixedChartCoordinates

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndFixedChartCoordinates -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalFirstNormalJet -/
section

/-!
The first base-normal jet of the SAME fixed original metric chart on an
actual product-end overlap.

The original cone tensor has zero horizontal-normal value when transported
from the actual canonical source chart.  Along a genuine positive normal
ray, its normal remainder tends to zero without any normal-angle or frame
isometry assumption.  The original base tensor has the limit supplied by
its original coefficients_smooth field.  Positivity and the actual inverse
base derivative then force the first base-normal jet to vanish.

The chart index s stays fixed in every derivative and limit.  The same Raw,
completion, physical metric, cone integer, surface metric and normal
connection are used.  The original product threshold time > 1 is retained.

This is a first-jet candidate, not a normal-connection law.  No second-jet
vanishing, positive normal orientation, frame-rate, curvature tail,
SurfaceIntegrable, or global Thom/Euler output is concluded here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeFixedOriginalFirstNormalJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndSourceDerivative
open KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025.NativeConeMetricAxisLimit
open KnotHolonomy.ContractRevision20261025.NativeEuclideanBaseMetric
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

/-- The base term is the actual original tangent tensor, so its joint limit
comes from the original coefficient smoothness rather than a new premise. -/
theorem coneBaseTensor_tendsto {ι : Type*} (l : Filter ι)
    (b : SmoothMetric (n := 2) (Model 2))
    (Z U V : ι → Model 4) (z u v : Model 4)
    (hZ : Tendsto Z l (𝓝 z)) (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => coneBaseTensor b (Z i) (U i) (V i)) l
      (𝓝 (coneBaseTensor b z u v)) := by
  have hBZ : Tendsto (fun i => baseCoordinates (Z i)) l (𝓝 (baseCoordinates z)) := by
    simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto z).comp hZ
  have hBU : Tendsto (fun i => baseCoordinates (U i)) l (𝓝 (baseCoordinates u)) := by
    simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto u).comp hU
  have hBV : Tendsto (fun i => baseCoordinates (V i)) l (𝓝 (baseCoordinates v)) := by
    simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto v).comp hV
  exact euclideanMetric_tensor_tendsto l b
    (fun i => baseCoordinates (Z i)) (fun i => baseCoordinates (U i))
    (fun i => baseCoordinates (V i))
    (baseCoordinates z) (baseCoordinates u) (baseCoordinates v) hBZ hBU hBV

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- In one FIXED original chart, the actual base component of a normal
derivative of the canonical-to-original coordinate change is zero on the
axis of every genuine tail overlap.  The original metric equation supplies
the conclusion; it is not assumed as transition data. -/
theorem fixedOriginalChart_base_normal_first_jet_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x w : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    let F := chartTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s)
    baseCoordinates (fderiv ℝ F (axisCoordinates x) (normalInclusion w)) = 0 := by
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let F := chartTransition S.completion C D
  let b := S.metricData.surfaceMetrics s
  let a := S.metricData.normalConnections s
  let p := baseTransition S.completion C D x
  let Q := baseCoordinates (fderiv ℝ F (axisCoordinates x) (normalInclusion w))
  let Z : ℝ → Model 4 := normalRay x
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hZ : Tendsto Z l (𝓝 (axisCoordinates x)) := by
    have hc : Continuous Z := by
      change Continuous (fun r : ℝ => axisCoordinates x +
        r • EuclideanSpace.basisFun (Fin 4) ℝ 2)
      fun_prop
    have h0 : Z 0 = axisCoordinates x := by
      change axisCoordinates x + (0 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 2 = _
      simp
    simpa only [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in l, 0 < r := self_mem_nhdsWithin
  have hoverlap : ∀ᶠ r : ℝ in l, Z r ∈ C.chart.source ∧ C.chart (Z r) ∈ D.chart.target :=
    hZ.eventually ((C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hx, hy⟩)
  have hradius : ∀ᶠ r : ℝ in l, normalRadius (Z r) ≤ innerRadius (endKnot (K := K) side) := by
    have hnear : ∀ᶠ z : Model 4 in 𝓝 (axisCoordinates x),
        normalRadius z < innerRadius (endKnot (K := K) side) :=
      (isOpen_lt normalRadius_continuous continuous_const).mem_nhds
        (by
          change normalRadius (axisCoordinates x) < innerRadius (endKnot (K := K) side)
          rw [normalRadius_axisCoordinates]
          exact innerRadius_pos _)
    exact (hZ.eventually hnear).mono (fun _ h => h.le)
  have htime (r : ℝ) :
      1 < (model4EndSourcePartial (endKnot (K := K) side) c t (Z r)).2.val := by
    simpa [Z, model4EndSourcePartial_apply, normalRay, axis_formula,
      EuclideanSpace.basisFun_apply] using ht
  have hsource : ∀ᶠ r : ℝ in l,
      Z r ∈ C.chart.source ∧ C.chart (Z r) ∈ D.chart.target ∧
        ¬ (Z r 2 = 0 ∧ Z r 3 = 0) := by
    filter_upwards [hoverlap, hpos] with r hr hp
    exact ⟨hr.1, hr.2, normalRay_off_axis x r hp.ne'⟩
  have hF : ContDiffAt ℝ ∞ F (axisCoordinates x) :=
    chartTransition_contDiffAt S.completion C D (axisCoordinates x) hx hy
  have hdF : ContinuousAt (fderiv ℝ F) (axisCoordinates x) :=
    (hF.fderiv_right (m := ∞) (by simp)).continuousAt
  have hV : Tendsto (fun r => fderiv ℝ F (Z r) (normalInclusion w)) l
      (𝓝 (fderiv ℝ F (axisCoordinates x) (normalInclusion w))) :=
    (hdF.clm_apply continuousAt_const).tendsto.comp hZ
  have hpair (h : Model 2) : b.tensor p
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
        (fderiv ℝ (baseTransition S.completion C D) x h))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q) = 0 := by
    have hU : Tendsto (fun r => fderiv ℝ F (Z r) (axisCoordinates h)) l
        (𝓝 (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))) :=
      (hdF.clm_apply continuousAt_const).tendsto.comp hZ
    have hbase := coneBaseTensor_tendsto l b
      (fun r => F (Z r)) (fun r => fderiv ℝ F (Z r) (axisCoordinates h))
      (fun r => fderiv ℝ F (Z r) (normalInclusion w))
      (F (axisCoordinates x))
      (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))
      (fderiv ℝ F (axisCoordinates x) (normalInclusion w))
      (hF.continuousAt.tendsto.comp hZ) hU hV
    have hremainder := chartTransition_horizontal_normal_remainder_tendsto_zero l
      S.completion C D x h w hx hy nu b a (hS.metric.2.1.2.1 s) Z hZ hsource
    have hzero : Tendsto (fun r => coneTensor nu b a (F (Z r))
        (fderiv ℝ F (Z r) (axisCoordinates h))
        (fderiv ℝ F (Z r) (normalInclusion w))) l (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hoverlap, hpos, hradius] with r hr hp hrad
      have hh : (axisCoordinates h) 2 = 0 ∧ (axisCoordinates h) 3 = 0 := by
        simp [axis_formula, EuclideanSpace.basisFun_apply]
      have hw : (normalInclusion w) 0 = 0 ∧ (normalInclusion w) 1 = 0 := by
        delta normalInclusion
        simp [innerSL_apply_apply, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left]
      exact (fixedOriginalCone_base_normal_zero S hS s side c t (Z r)
        hr.1 hr.2 (normalRay_off_axis x r hp.ne') (htime r) hrad
        (axisCoordinates h) (normalInclusion w) hh hw).symm
    have he := tendsto_nhds_unique hremainder (hzero.sub hbase)
    have hm : coneBaseTensor b (F (axisCoordinates x))
        (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))
        (fderiv ℝ F (axisCoordinates x) (normalInclusion w)) = 0 := by
      linarith
    change b.tensor (baseCoordinates (F (axisCoordinates x)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (baseCoordinates (F (axisCoordinates x)))).symm
        (baseCoordinates (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (baseCoordinates (F (axisCoordinates x)))).symm Q) = 0 at hm
    dsimp only [F] at hm
    have hpoint : baseCoordinates (chartTransition S.completion C D (axisCoordinates x)) = p := rfl
    rw [hpoint, chartTransition_axis_fderiv S.completion C D x h hx hy,
      baseCoordinates_axisCoordinates] at hm
    exact hm
  obtain ⟨h, hh⟩ := (baseTransition_fderiv_bijective S.completion C D x hx hy).2 Q
  have hQQ := hpair h
  rw [hh] at hQQ
  change Q = 0
  by_contra hQ
  have hn : (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q ≠ 0 := by
    intro he
    apply hQ
    have hi := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) p) he
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using hi
  have hp := b.positive p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q) hn
  rw [hQQ] at hp
  exact lt_irrefl 0 hp

end KnotHolonomy.ContractRevision20261025.NativeFixedOriginalFirstNormalJet

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalFirstNormalJet -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry -/
section

/-!
The actual normal derivative is an isometry on a genuine fixed-chart tail
overlap.  The proof takes a positive normal ray in each nonzero direction,
uses the actual derivative slope and the actual inverse normal transition,
and passes to the limit in the SAME original normal-normal metric identity.

The original base-normal first jet supplies the zero base term.  The radial
coframe converges to the length of the actual normal derivative, while the
scaled angular coframe converges to zero.  The supplied original connection
is retained: its contribution is multiplied by the actual radius tending
to zero.  No normal isometry or desired connection law is an input.

The original chart index s and both actual charts stay fixed.  The theorem
keeps actual source/target membership and time > 1, and its neighborhood
version derives those same conditions on a genuine base neighborhood.
This is O(2), not a determinant +1 theorem.  It does not supply the complete
EndNormalFrameComparisonOutput for all positive times, a second-jet result,
a frame-rate law, curvature tails, integrability, or a global Thom theorem.

Unverified source candidate.  Every fresh import and this source require
their separate exact native source and recursive-axiom qualification.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndSourceDerivative
open KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartNormalInverse
open KnotHolonomy.ContractRevision20261025.NativeConeMetricAxisLimit
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalFirstNormalJet
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

/-- A ray in an arbitrary unchanged original normal direction. -/
def normalDirectionRay (x eta : Model 2) (r : ℝ) : Model 4 :=
  axisCoordinates x + r • normalInclusion eta

theorem normalDirectionRay_zero (x eta : Model 2) :
    normalDirectionRay x eta 0 = axisCoordinates x := by
  simp [normalDirectionRay]

theorem normalDirectionRay_apply (x eta : Model 2) (r : ℝ) :
    normalDirectionRay x eta r = WithLp.toLp 2 ![x 0, x 1, r * eta 0, r * eta 1] := by
  unfold normalDirectionRay
  delta normalInclusion
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [axis_formula, innerSL_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem normalDirectionRay_normal (x eta : Model 2) (r : ℝ) :
    normalProjection (normalDirectionRay x eta r) = r • eta := by
  change normalProjection (axisCoordinates x + r • normalInclusion eta) = _
  rw [map_add, map_smul, normalProjection_axisCoordinates,
    original_normalProjection_normalInclusion, zero_add]

theorem normalDirectionRay_off_axis (x eta : Model 2) (r : ℝ)
    (heta : eta ≠ 0) (hr : r ≠ 0) :
    ¬ (normalDirectionRay x eta r 2 = 0 ∧ normalDirectionRay x eta r 3 = 0) := by
  intro h
  have hn : normalProjection (normalDirectionRay x eta r) = 0 := by
    rw [original_normalProjection_eq]
    exact (endNormalCoordinates_zero_iff _).mpr h
  rw [normalDirectionRay_normal] at hn
  exact (smul_ne_zero hr heta) hn

theorem normalDirectionRay_hasDerivAt (x eta : Model 2) (r : ℝ) :
    HasDerivAt (normalDirectionRay x eta) (normalInclusion eta) r := by
  change HasDerivAt (fun q : ℝ => axisCoordinates x + q • normalInclusion eta)
    (normalInclusion eta) r
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id r).smul_const (normalInclusion eta)).const_add (axisCoordinates x)

theorem normalDirectionRay_tendsto (x eta : Model 2) :
    Tendsto (normalDirectionRay x eta) (𝓝[>] (0 : ℝ)) (𝓝 (axisCoordinates x)) := by
  simpa only [normalDirectionRay_zero] using
    (normalDirectionRay_hasDerivAt x eta 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- The existing original radial coframe, with the literal unchanged normal
projection.  This equality does not choose a normal frame. -/
theorem radialCoefficient_eq_normalForm (z v : Model 4) :
    radialCoefficient z v =
      NormalCone.radialForm (normalProjection z) (normalProjection v) := by
  rw [NormalCone.radialForm_apply, original_normalProjection_eq,
    original_normalProjection_eq]
  delta NormalCone.radialUnit
  rw [real_inner_smul_left, NormalCone.inner_coordinates]
  change (z 2 * v 2 + z 3 * v 3) / normalRadius z =
    ‖endNormalCoordinates z‖⁻¹ * (z 2 * v 2 + z 3 * v 3)
  rw [original_normalRadius_eq_norm]
  ring

/-- Multiplying the ORIGINAL dtheta coefficient by its actual radius gives
the existing Euclidean angular coframe, with its original determinant sign. -/
theorem scaledAngularCoefficient_eq_normalForm (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    normalRadius z * angularCoefficient z v =
      NormalCone.angularForm (normalProjection z) (normalProjection v) := by
  have hr := normal_radius_pos z hz
  rw [NormalCone.angularForm_apply, original_normalProjection_eq,
    original_normalProjection_eq]
  delta NormalCone.angularUnit
  rw [real_inner_smul_left, NormalCone.inner_coordinates, NormalCone.quarterTurn_apply]
  change normalRadius z * ((z 2 * v 3 - z 3 * v 2) /
      ((z 2)^2 + (z 3)^2)) =
    ‖endNormalCoordinates z‖⁻¹ * ((-z 3) * v 2 + z 2 * v 3)
  rw [← original_normalRadius_eq_norm, ← normalRadius_sq z]
  field_simp [hr.ne'] <;> ring

theorem radialForm_positive_smul (r : ℝ) (hr : 0 < r) (z v : Model 2) :
    NormalCone.radialForm (r • z) v = NormalCone.radialForm z v := by
  rw [NormalCone.radialForm_apply, NormalCone.radialForm_apply]
  congr 1
  delta NormalCone.radialUnit
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

theorem angularForm_positive_smul (r : ℝ) (hr : 0 < r) (z v : Model 2) :
    NormalCone.angularForm (r • z) v = NormalCone.angularForm z v := by
  rw [NormalCone.angularForm_apply, NormalCone.angularForm_apply]
  congr 1
  delta NormalCone.angularUnit
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, map_smul,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

theorem radialForm_self (z : Model 2) : NormalCone.radialForm z z = ‖z‖ := by
  rw [NormalCone.radialForm_apply]
  delta NormalCone.radialUnit
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · field_simp [hz] <;> ring

theorem angularForm_self (z : Model 2) : NormalCone.angularForm z z = 0 := by
  rw [NormalCone.angularForm_apply]
  delta NormalCone.angularUnit
  rw [real_inner_smul_left, real_inner_comm, NormalCone.inner_quarterTurn_self, mul_zero]

theorem normalCone_positive_ray_self (n r : ℝ) (hr : 0 < r) (eta : Model 2) :
    NormalCone.metric n (r • eta) eta eta = ‖eta‖^2 := by
  change NormalCone.radialForm (r • eta) eta * NormalCone.radialForm (r • eta) eta +
    (n⁻¹ * NormalCone.angularForm (r • eta) eta) *
      (n⁻¹ * NormalCone.angularForm (r • eta) eta) = _
  rw [radialForm_positive_smul r hr, angularForm_positive_smul r hr,
    radialForm_self, angularForm_self]
  ring

/-- Exact original self-pairing with the actual connection still present. -/
theorem coneTensor_self_normalForm (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    coneTensor nu b a z v v = coneBaseTensor b z v v +
      (NormalCone.radialForm (normalProjection z) (normalProjection v))^2 +
      (NormalCone.angularForm (normalProjection z) (normalProjection v) +
        normalRadius z * a (baseCoordinates z) (baseCoordinates v))^2 / (nu : ℝ)^2 := by
  change coneBaseTensor b z v v + radialCoefficient z v * radialCoefficient z v +
    (normalRadius z)^2 / (nu : ℝ)^2 *
      (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v)) *
      (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v)) = _
  rw [radialCoefficient_eq_normalForm]
  have ha : (normalRadius z)^2 / (nu : ℝ)^2 *
      (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v)) *
      (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v)) =
      (normalRadius z * angularCoefficient z v +
        normalRadius z * a (baseCoordinates z) (baseCoordinates v))^2 / (nu : ℝ)^2 := by
    ring
  rw [ha, scaledAngularCoefficient_eq_normalForm z v hz]
  ring

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual derivative slope in every unchanged normal direction.
It is obtained from the actual chart transition and its true surface germ. -/
theorem chartTransition_normal_direction_slope (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x eta : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    Tendsto (fun r : ℝ => r⁻¹ • normalProjection
      (chartTransition G C D (normalDirectionRay x eta r))) (𝓝[>] (0 : ℝ))
      (𝓝 (normalTransition G C D x eta)) := by
  have hF := (chartTransition_contDiffAt G C D (axisCoordinates x) hx hy).differentiableAt
    (by simp)
  have hf : HasFDerivAt (normalProjection ∘ chartTransition G C D)
      (normalProjection.comp (fderiv ℝ (chartTransition G C D) (axisCoordinates x)))
      (normalDirectionRay x eta 0) := by
    rw [normalDirectionRay_zero]
    exact normalProjection.hasFDerivAt.comp (axisCoordinates x) hF.hasFDerivAt
  have hc : HasDerivAt (fun r : ℝ => normalProjection
      (chartTransition G C D (normalDirectionRay x eta r)))
      (normalTransition G C D x eta) 0 :=
    hf.comp_hasDerivAt 0 (normalDirectionRay_hasDerivAt x eta 0)
  have h0 : normalProjection (chartTransition G C D (normalDirectionRay x eta 0)) = 0 := by
    rw [normalDirectionRay_zero, chartTransition_axis G C D x hx hy,
      normalProjection_axisCoordinates]
  simpa only [zero_add, h0, sub_zero] using hc.tendsto_slope_zero_right

universe u
variable {nu : ℕ} {omega : ℝ}

/-- Length preservation of the literal original normalTransition, deduced
from the SAME original metric at a genuine time > 1 overlap. -/
theorem fixedOriginalChart_normalTransition_norm
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x eta : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    ‖normalTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s) x eta‖ = ‖eta‖ := by
  by_cases heta : eta = 0
  · subst eta
    simp only [map_zero]
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let F := chartTransition S.completion C D
  let g := normalTransition S.completion C D x
  let b := S.metricData.surfaceMetrics s
  let a := S.metricData.normalConnections s
  let Z := normalDirectionRay x eta
  let V : ℝ → Model 4 := fun r => fderiv ℝ F (Z r) (normalInclusion eta)
  let v0 := fderiv ℝ F (axisCoordinates x) (normalInclusion eta)
  let N : ℝ → Model 2 := fun r => r⁻¹ • normalProjection (F (Z r))
  let M : ℝ → Model 2 := fun r => normalProjection (V r)
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hg : g eta ≠ 0 := by
    intro he
    apply heta
    apply (normalTransition_bijective S.completion C D x hx hy).1
    simpa only [map_zero] using he
  have hF : ContDiffAt ℝ ∞ F (axisCoordinates x) :=
    chartTransition_contDiffAt S.completion C D (axisCoordinates x) hx hy
  have hZ : Tendsto Z l (𝓝 (axisCoordinates x)) := normalDirectionRay_tendsto x eta
  have hFZ : Tendsto (fun r => F (Z r)) l (𝓝 (F (axisCoordinates x))) :=
    hF.continuousAt.tendsto.comp hZ
  have hV : Tendsto V l (𝓝 v0) :=
    (((hF.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply
      continuousAt_const).tendsto.comp hZ
  have hM : Tendsto M l (𝓝 (g eta)) :=
    (normalProjection.continuous.tendsto v0).comp hV
  have hN : Tendsto N l (𝓝 (g eta)) :=
    chartTransition_normal_direction_slope S.completion C D x eta hx hy
  have hbase0 : baseCoordinates v0 = 0 :=
    fixedOriginalChart_base_normal_first_jet_zero S hS s side c t x eta hx hy ht
  have hbase : Tendsto (fun r => coneBaseTensor b (F (Z r)) (V r) (V r)) l (𝓝 0) := by
    have hh := coneBaseTensor_tendsto l b (fun r => F (Z r)) V V
      (F (axisCoordinates x)) v0 v0 hFZ hV hV
    have he : coneBaseTensor b (F (axisCoordinates x)) v0 v0 = 0 := by
      change b.tensor _
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm (baseCoordinates v0))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm (baseCoordinates v0)) = 0
      rw [hbase0]
      simp only [map_zero]
    simpa only [he] using hh
  have hEval : Continuous (fun p : (Model 2 →L[ℝ] ℝ) × Model 2 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hRad : Tendsto (fun r => NormalCone.radialForm (N r) (M r)) l (𝓝 ‖g eta‖) := by
    have hh := (hEval.tendsto (NormalCone.radialForm (g eta), g eta)).comp
      ((((NormalCone.radialForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hM)
    simpa only [Function.comp_def, radialForm_self] using hh
  have hAng : Tendsto (fun r => NormalCone.angularForm (N r) (M r)) l (𝓝 0) := by
    have hh := (hEval.tendsto (NormalCone.angularForm (g eta), g eta)).comp
      ((((NormalCone.angularForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hM)
    simpa only [Function.comp_def, angularForm_self] using hh
  have hR : Tendsto (fun r => normalRadius (F (Z r))) l (𝓝 0) := by
    have hh := (normalRadius_continuous.tendsto (F (axisCoordinates x))).comp hFZ
    simpa only [Function.comp_def, F, chartTransition_axis S.completion C D x hx hy,
      normalRadius_axisCoordinates] using hh
  have hBZ : Tendsto (fun r => baseCoordinates (F (Z r))) l
      (𝓝 (baseCoordinates (F (axisCoordinates x)))) := by
    simpa only [Function.comp_def, baseProjection_apply] using
      (baseProjection.continuous.tendsto (F (axisCoordinates x))).comp hFZ
  have hBV : Tendsto (fun r => baseCoordinates (V r)) l (𝓝 (baseCoordinates v0)) := by
    simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto v0).comp hV
  have hA : Tendsto (fun r => a (baseCoordinates (F (Z r))) (baseCoordinates (V r))) l
      (𝓝 (a (baseCoordinates (F (axisCoordinates x))) (baseCoordinates v0))) :=
    (hEval.tendsto _).comp
      (((((hS.metric.2.1.2.1 s).continuous.tendsto
        (baseCoordinates (F (axisCoordinates x))))).comp hBZ).prodMk_nhds hBV)
  have hRA : Tendsto (fun r => normalRadius (F (Z r)) *
      a (baseCoordinates (F (Z r))) (baseCoordinates (V r))) l (𝓝 0) := by
    simpa only [zero_mul] using hR.mul hA
  have hExpr : Tendsto (fun r => coneBaseTensor b (F (Z r)) (V r) (V r) +
      (NormalCone.radialForm (N r) (M r))^2 +
      (NormalCone.angularForm (N r) (M r) +
        normalRadius (F (Z r)) * a (baseCoordinates (F (Z r))) (baseCoordinates (V r)))^2 /
        (nu : ℝ)^2) l (𝓝 (‖g eta‖^2)) := by
    simpa only [zero_add, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
      (hbase.add (hRad.pow 2)).add (((hAng.add hRA).pow 2).div_const ((nu : ℝ)^2))
  have hpos : ∀ᶠ r : ℝ in l, 0 < r := self_mem_nhdsWithin
  have hoverlap : ∀ᶠ r : ℝ in l, Z r ∈ C.chart.source ∧ C.chart (Z r) ∈ D.chart.target :=
    hZ.eventually ((C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hx, hy⟩)
  have htarget : Tendsto (fun r => coneTensor nu b a (F (Z r)) (V r) (V r)) l
      (𝓝 (‖g eta‖^2)) := by
    apply hExpr.congr'
    filter_upwards [hoverlap, hpos] with r hr hp
    have hn := chartTransition_off_axis S.completion C D (Z r) hr.1 hr.2
      (normalDirectionRay_off_axis x eta r heta hp.ne')
    have hrec : normalProjection (F (Z r)) = r • N r := by
      change normalProjection (F (Z r)) = r • (r⁻¹ • normalProjection (F (Z r)))
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    have hrad : NormalCone.radialForm (normalProjection (F (Z r))) (M r) =
        NormalCone.radialForm (N r) (M r) :=
      (congrArg (fun q => NormalCone.radialForm q (M r)) hrec).trans
        (radialForm_positive_smul r hp (N r) (M r))
    have hang : NormalCone.angularForm (normalProjection (F (Z r))) (M r) =
        NormalCone.angularForm (N r) (M r) :=
      (congrArg (fun q => NormalCone.angularForm q (M r)) hrec).trans
        (angularForm_positive_smul r hp (N r) (M r))
    have heq : coneTensor nu b a (F (Z r)) (V r) (V r) =
        coneBaseTensor b (F (Z r)) (V r) (V r) +
        (NormalCone.radialForm (N r) (M r))^2 +
        (NormalCone.angularForm (N r) (M r) +
          normalRadius (F (Z r)) *
            a (baseCoordinates (F (Z r))) (baseCoordinates (V r)))^2 / (nu : ℝ)^2 := by
      rw [coneTensor_self_normalForm nu b a (F (Z r)) (V r) hn, hrad, hang]
    exact heq.symm
  have hradius : ∀ᶠ r : ℝ in l,
      normalRadius (Z r) ≤ innerRadius (endKnot (K := K) side) := by
    have hnear : ∀ᶠ z : Model 4 in 𝓝 (axisCoordinates x),
        normalRadius z < innerRadius (endKnot (K := K) side) :=
      (isOpen_lt normalRadius_continuous continuous_const).mem_nhds
        (by
          change normalRadius (axisCoordinates x) < innerRadius (endKnot (K := K) side)
          rw [normalRadius_axisCoordinates]
          exact innerRadius_pos _)
    exact (hZ.eventually hnear).mono (fun _ h => h.le)
  have htime (r : ℝ) :
      1 < (model4EndSourcePartial (endKnot (K := K) side) c t (Z r)).2.val := by
    simpa [Z, model4EndSourcePartial_apply, normalDirectionRay_apply,
      axis_formula, EuclideanSpace.basisFun_apply] using ht
  have hsource : Tendsto (fun r => coneTensor nu b a (F (Z r)) (V r) (V r)) l
      (𝓝 (‖eta‖^2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hoverlap, hpos, hradius] with r hr hp hrad
    have hcoord : (normalInclusion eta) 0 = 0 ∧ (normalInclusion eta) 1 = 0 := by
      delta normalInclusion
      simp [innerSL_apply_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
    have hh := fixedOriginalCone_normal_normal S hS s side c t (Z r) hr.1 hr.2
      (normalDirectionRay_off_axis x eta r heta hp.ne') (htime r) hrad
      (normalInclusion eta) (normalInclusion eta) hcoord hcoord
    have hnZ : endNormalCoordinates (Z r) = r • eta :=
      (original_normalProjection_eq (Z r)).symm.trans (normalDirectionRay_normal x eta r)
    have hnV : endNormalCoordinates (normalInclusion eta) = eta :=
      (original_normalProjection_eq (normalInclusion eta)).symm.trans
        (original_normalProjection_normalInclusion eta)
    rw [hnZ, hnV, normalCone_positive_ray_self (nu : ℝ) r hp eta] at hh
    exact hh.symm
  have he := tendsto_nhds_unique htarget hsource
  exact (sq_eq_sq₀ (norm_nonneg (g eta)) (norm_nonneg eta)).mp he

/-- The norm identity holds on an ACTUAL base neighborhood of the same
two fixed charts and the same fixed original index s. -/
theorem fixedOriginalChart_normalTransition_norm_eventually
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    ∀ᶠ y : Model 2 in 𝓝 x, ∀ eta : Model 2,
      ‖normalTransition S.completion (uniformEndNormalChart S.completion side c t)
        (S.metricData.normalCharts s) y eta‖ = ‖eta‖ := by
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let P := model4EndSourcePartial (endKnot (K := K) side) c t
  have hxP : axisCoordinates x ∈ P.source := by
    apply (model4EndSourcePartial_source_iff _ c t _).mpr
    have hh := (uniformEndNormalChart_source_iff S.completion side c t _).mp hx
    exact ⟨hh.1, hh.2.1⟩
  have hP : ContinuousAt P (axisCoordinates x) :=
    (P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hxP)).continuousAt
  have haxis : ContinuousAt (axisCoordinates : Model 2 → Model 4) x :=
    axisInclusion.continuous.continuousAt
  have hT : ContinuousAt (fun y : Model 2 => (P (axisCoordinates y)).2.val) x :=
    continuous_subtype_val.continuousAt.comp ((hP.comp haxis).snd)
  have htime : ∀ᶠ y : Model 2 in 𝓝 x, 1 < (P (axisCoordinates y)).2.val :=
    hT.tendsto.eventually (Ioi_mem_nhds ht)
  filter_upwards [transition_overlap_eventually S.completion C D x hx hy, htime] with y hy hty
  intro eta
  exact fixedOriginalChart_normalTransition_norm S hS s side c t y eta hy.1 hy.2 hty

/-- The actual normal transition preserves the original Euclidean inner
product throughout that genuine fixed-chart neighborhood.  No determinant
sign is included in this O(2) conclusion. -/
theorem fixedOriginalChart_normalTransition_inner_eventually
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    ∀ᶠ y : Model 2 in 𝓝 x, ∀ v w : Model 2,
      ⟪normalTransition S.completion (uniformEndNormalChart S.completion side c t)
          (S.metricData.normalCharts s) y v,
        normalTransition S.completion (uniformEndNormalChart S.completion side c t)
          (S.metricData.normalCharts s) y w⟫_ℝ = ⟪v, w⟫_ℝ := by
  filter_upwards [fixedOriginalChart_normalTransition_norm_eventually S hS s side c t x hx hy ht]
    with y hy
  exact (LinearMap.norm_map_iff_inner_map_map
    (normalTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s) y)).mp hy

end KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalJetLimits -/
section

/-!
Actual second-derivative slope limits needed by the next original metric
comparison.  All derivatives are of the same actual chart transition.

The horizontal normal slope is identified with the derivative of the
literal original normalTransition by the actual chain rule and Schwarz
symmetry.  The base-normal derivative slope uses the already derived first
base-normal jet zero for the same fixed original chart and time > 1.
The final theorem differentiates a genuine neighborhood inner-product
identity, with both charts and the original index fixed throughout.

These are inputs to a later Q2 metric-limit argument.  No second base-normal
jet is asserted to vanish here, and no Big-O determinant bound, positive
normal orientation, connection law, curvature tail or global output is
asserted.  This source and all fresh dependencies are unverified candidates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalJetLimits
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalFirstNormalJet
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

variable {K : Representative} {d : ImmersedDisk K}

/-- The slope of the actual first derivative along an actual normal ray.
This is the one-dimensional derivative limit of the genuine C2 transition,
not a postulated Taylor expansion or a desired second jet. -/
theorem chartTransition_fderiv_normal_direction_slope
    (G : Completion.Geometry d) (C D : AdaptedNormalChart G)
    (x eta : Model 2) (v : Model 4)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    let F := chartTransition G C D
    Tendsto (fun r : ℝ => r⁻¹ •
      (fderiv ℝ F (normalDirectionRay x eta r) v - fderiv ℝ F (axisCoordinates x) v))
      (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ (fderiv ℝ F) (axisCoordinates x) (normalInclusion eta) v)) := by
  let F := chartTransition G C D
  have hF := chartTransition_contDiffAt G C D (axisCoordinates x) hx hy
  have hD := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hDF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (axisCoordinates x))
      (normalDirectionRay x eta 0) := by
    rw [normalDirectionRay_zero]
    exact hD.hasFDerivAt
  have hcurve : HasDerivAt (fun r : ℝ => fderiv ℝ F (normalDirectionRay x eta r))
      (fderiv ℝ (fderiv ℝ F) (axisCoordinates x) (normalInclusion eta)) 0 :=
    hDF.comp_hasDerivAt 0 (normalDirectionRay_hasDerivAt x eta 0)
  have hv : HasDerivAt (fun r : ℝ => fderiv ℝ F (normalDirectionRay x eta r) v)
      (fderiv ℝ (fderiv ℝ F) (axisCoordinates x) (normalInclusion eta) v) 0 := by
    simpa only [map_zero, add_zero] using hcurve.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simpa only [zero_add, normalDirectionRay_zero] using hv.tendsto_slope_zero_right

/-- Differentiate the literal original normalTransition at its actual axis.
The right side is the normal projection of the same full second derivative. -/
theorem normalTransition_fderiv_apply (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x h eta : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    (fderiv ℝ (normalTransition G C D) x h) eta =
      normalProjection (fderiv ℝ (fderiv ℝ (chartTransition G C D)) (axisCoordinates x)
        (axisCoordinates h) (normalInclusion eta)) := by
  let F := chartTransition G C D
  let g := normalTransition G C D
  have hF := chartTransition_contDiffAt G C D (axisCoordinates x) hx hy
  have hD := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg := (normalTransition_smoothAt G C D x hx hy).differentiableAt (by simp)
  have heval := hg.hasFDerivAt.clm_apply (hasFDerivAt_const eta x)
  have haxis := hD.hasFDerivAt.comp x axisInclusion.hasFDerivAt
  have hnormal := haxis.clm_apply (hasFDerivAt_const (normalInclusion eta) x)
  have hproject := normalProjection.hasFDerivAt.comp x hnormal
  have hleft : fderiv ℝ (fun y => g y eta) x h = (fderiv ℝ g x h) eta := by
    have hh := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L h) heval.fderiv
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] using hh
  have hright : fderiv ℝ (fun y => g y eta) x h =
      normalProjection (fderiv ℝ (fderiv ℝ F) (axisCoordinates x)
        (axisCoordinates h) (normalInclusion eta)) := by
    have hh := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L h) hproject.fderiv
    change fderiv ℝ (fun y => g y eta) x h = _ at hh
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add, axisInclusion_apply] using hh
  exact hleft.symm.trans hright

/-- The actual horizontal normal block divided by the ray radius tends to
the actual base derivative of the normal transition.  Its axis value is
zero by the surface equation; Schwarz exchanges the two actual directions. -/
theorem chartTransition_horizontal_normal_direction_slope
    (G : Completion.Geometry d) (C D : AdaptedNormalChart G)
    (x h eta : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    let F := chartTransition G C D
    Tendsto (fun r : ℝ => r⁻¹ • normalProjection
      (fderiv ℝ F (normalDirectionRay x eta r) (axisCoordinates h)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ (normalTransition G C D) x h) eta)) := by
  let F := chartTransition G C D
  have hs := chartTransition_fderiv_normal_direction_slope G C D x eta
    (axisCoordinates h) hx hy
  have hp := (normalProjection.continuous.tendsto
    (fderiv ℝ (fderiv ℝ F) (axisCoordinates x) (normalInclusion eta) (axisCoordinates h))).comp hs
  have he : normalProjection
      (fderiv ℝ (fderiv ℝ F) (axisCoordinates x) (normalInclusion eta) (axisCoordinates h)) =
      (fderiv ℝ (normalTransition G C D) x h) eta := by
    have hF := chartTransition_contDiffAt G C D (axisCoordinates x) hx hy
    have hsym := (hF.isSymmSndFDerivAt (by simp)).eq
      (normalInclusion eta) (axisCoordinates h)
    exact (congrArg normalProjection hsym).trans
      (normalTransition_fderiv_apply G C D x h eta hx hy).symm
  simpa only [Function.comp_def, map_smul, map_sub,
    chartTransition_normal_horizontal_zero G C D x h hx hy, sub_zero, he] using hp

universe u
variable {nu : ℕ} {omega : ℝ}

/-- The actual base component of a normal derivative divided by the ray
radius tends to the SAME second base-normal jet.  The axis value is proved
zero from the original metric, with the same fixed s and actual time > 1. -/
theorem fixedOriginalChart_base_normal_direction_slope
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x eta w : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    let F := chartTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s)
    Tendsto (fun r : ℝ => r⁻¹ • baseCoordinates
      (fderiv ℝ F (normalDirectionRay x eta r) (normalInclusion w)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (baseCoordinates (fderiv ℝ (fderiv ℝ F) (axisCoordinates x)
        (normalInclusion eta) (normalInclusion w)))) := by
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let F := chartTransition S.completion C D
  have hs := chartTransition_fderiv_normal_direction_slope S.completion C D x eta
    (normalInclusion w) hx hy
  have hp := (baseProjection.continuous.tendsto
    (fderiv ℝ (fderiv ℝ F) (axisCoordinates x) (normalInclusion eta) (normalInclusion w))).comp hs
  have hzero : baseCoordinates
      (fderiv ℝ (chartTransition S.completion C D) (axisCoordinates x) (normalInclusion w)) = 0 :=
    fixedOriginalChart_base_normal_first_jet_zero S hS s side c t x w hx hy ht
  simpa only [Function.comp_def, map_smul, map_sub, baseProjection_apply, hzero, sub_zero] using hp

/-- Differentiate the actual neighborhood inner-product identity.  Both
actual charts and the original chart index are fixed before differentiation. -/
theorem fixedOriginalChart_normalTransition_derivative_inner_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x h eta : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    let g := normalTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s)
    ⟪g x eta, (fderiv ℝ g x h) eta⟫_ℝ = 0 := by
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let g := normalTransition S.completion C D
  let T : ℝ → Model 2 := fun r => x + r • h
  have hT : HasDerivAt T h (0 : ℝ) := by
    change HasDerivAt (fun r : ℝ => x + r • h) h (0 : ℝ)
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have hT0 : T 0 = x := by simp only [T, zero_smul, add_zero]
  have hg := (normalTransition_smoothAt S.completion C D x hx hy).differentiableAt (by simp)
  have hgt : HasFDerivAt g (fderiv ℝ g x) (T 0) := by
    rw [hT0]
    exact hg.hasFDerivAt
  have hgT : HasDerivAt (fun r : ℝ => g (T r)) (fderiv ℝ g x h) 0 :=
    hgt.comp_hasDerivAt 0 hT
  have heta : HasDerivAt (fun r : ℝ => g (T r) eta) ((fderiv ℝ g x h) eta) 0 := by
    simpa only [map_zero, add_zero] using hgT.clm_apply (hasDerivAt_const (0 : ℝ) eta)
  have hi := heta.inner ℝ heta
  have hpath : Tendsto T (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa only [hT0] using hT.continuousAt.tendsto
  have he : (fun r : ℝ => ⟪g (T r) eta, g (T r) eta⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ : ℝ => ⟪eta, eta⟫_ℝ) := by
    filter_upwards [hpath.eventually
      (fixedOriginalChart_normalTransition_inner_eventually S hS s side c t x hx hy ht)]
      with r hr
    exact hr eta eta
  have hd : deriv (fun r : ℝ => ⟪g (T r) eta, g (T r) eta⟫_ℝ) 0 = 0 := by
    rw [he.deriv_eq (𝕜 := ℝ), deriv_const]
  have hsum : ⟪g x eta, (fderiv ℝ g x h) eta⟫_ℝ +
      ⟪(fderiv ℝ g x h) eta, g x eta⟫_ℝ = 0 := by
    simpa only [hT0] using hi.deriv.symm.trans hd
  rw [real_inner_comm (g x eta) ((fderiv ℝ g x h) eta)] at hsum
  change ⟪g x eta, (fderiv ℝ g x h) eta⟫_ℝ = 0
  linarith

end KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalJetLimits

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalJetLimits -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalSecondNormalJet -/
section

/-!
The second base-normal jet of the SAME fixed original metric chart.

Divide the actual horizontal-normal metric identity by the positive source
ray parameter.  The scaled radial factor tends to zero by differentiating
the genuine neighborhood O(2) identity.  In the angular product one factor
has a finite limit and the other tends to zero; the original squared cone
denominator and the SAME supplied connection remain in the exact formula.
The base term tends to the original positive surface metric applied to the
actual base derivative and the actual second base-normal jet.  Surjectivity
of the actual base derivative forces the diagonal jet to vanish.  Schwarz
symmetry and polarization give the complete symmetric normal-normal block.

No unscaled angular derivative is assumed bounded, and no O(r^2) determinant
estimate is asserted.  The proof keeps the original full S/hS, fixed s, actual
chart overlap and actual source time > 1.  It does not assert determinant +1,
an all-positive-time frame comparison, a connection law, tail integrability
or a global Thom/Euler output.  This source and its fresh imports remain
unverified candidates until the exact native gates have actually passed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261025.NativeFixedOriginalSecondNormalJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndSourceDerivative
open KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartNormalInverse
open KnotHolonomy.ContractRevision20261025.NativeConeMetricAxisLimit
open KnotHolonomy.ContractRevision20261025.NativeEuclideanBaseMetric
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalFirstNormalJet
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalJetLimits
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

/-- Exact mixed normal-coframe expression of the literal original tensor. -/
theorem coneTensor_mixed_normalForm (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    coneTensor nu b a z u v = coneBaseTensor b z u v +
      NormalCone.radialForm (normalProjection z) (normalProjection u) *
        NormalCone.radialForm (normalProjection z) (normalProjection v) +
      ((NormalCone.angularForm (normalProjection z) (normalProjection u) +
          normalRadius z * a (baseCoordinates z) (baseCoordinates u)) *
        (NormalCone.angularForm (normalProjection z) (normalProjection v) +
          normalRadius z * a (baseCoordinates z) (baseCoordinates v))) / (nu : ℝ)^2 := by
  change coneBaseTensor b z u v + radialCoefficient z u * radialCoefficient z v +
    (normalRadius z)^2 / (nu : ℝ)^2 *
      (angularCoefficient z u + a (baseCoordinates z) (baseCoordinates u)) *
      (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v)) = _
  rw [radialCoefficient_eq_normalForm, radialCoefficient_eq_normalForm]
  have ha : (normalRadius z)^2 / (nu : ℝ)^2 *
      (angularCoefficient z u + a (baseCoordinates z) (baseCoordinates u)) *
      (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v)) =
      ((normalRadius z * angularCoefficient z u +
          normalRadius z * a (baseCoordinates z) (baseCoordinates u)) *
        (normalRadius z * angularCoefficient z v +
          normalRadius z * a (baseCoordinates z) (baseCoordinates v))) / (nu : ℝ)^2 := by
    ring
  rw [ha, scaledAngularCoefficient_eq_normalForm z u hz,
    scaledAngularCoefficient_eq_normalForm z v hz]

/-- The positive ray scale normalizes position and exactly one mixed
velocity.  This is an equality for the original tensor, not an estimate. -/
theorem coneTensor_scaled_mixed_normalForm (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (r : ℝ) (hr : 0 < r) :
    r⁻¹ * coneTensor nu b a z u v = r⁻¹ * coneBaseTensor b z u v +
      NormalCone.radialForm (r⁻¹ • normalProjection z) (r⁻¹ • normalProjection u) *
        NormalCone.radialForm (r⁻¹ • normalProjection z) (normalProjection v) +
      ((NormalCone.angularForm (r⁻¹ • normalProjection z) (r⁻¹ • normalProjection u) +
          (r⁻¹ * normalRadius z) * a (baseCoordinates z) (baseCoordinates u)) *
        (NormalCone.angularForm (r⁻¹ • normalProjection z) (normalProjection v) +
          normalRadius z * a (baseCoordinates z) (baseCoordinates v))) / (nu : ℝ)^2 := by
  let n := r⁻¹ • normalProjection z
  have hrec : normalProjection z = r • n := by
    change normalProjection z = r • (r⁻¹ • normalProjection z)
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hR (w : Model 2) : NormalCone.radialForm (normalProjection z) w =
      NormalCone.radialForm n w :=
    (congrArg (fun q => NormalCone.radialForm q w) hrec).trans
      (radialForm_positive_smul r hr n w)
  have hA (w : Model 2) : NormalCone.angularForm (normalProjection z) w =
      NormalCone.angularForm n w :=
    (congrArg (fun q => NormalCone.angularForm q w) hrec).trans
      (angularForm_positive_smul r hr n w)
  rw [coneTensor_mixed_normalForm nu b a z u v hz,
    hR (normalProjection u), hR (normalProjection v),
    hA (normalProjection u), hA (normalProjection v)]
  change r⁻¹ * (coneBaseTensor b z u v +
      NormalCone.radialForm n (normalProjection u) * NormalCone.radialForm n (normalProjection v) +
      ((NormalCone.angularForm n (normalProjection u) +
          normalRadius z * a (baseCoordinates z) (baseCoordinates u)) *
        (NormalCone.angularForm n (normalProjection v) +
          normalRadius z * a (baseCoordinates z) (baseCoordinates v))) / (nu : ℝ)^2) = _
  dsimp only [n]
  simp only [map_smul, smul_eq_mul]
  ring

theorem scaled_normalRadius_eq_normalized_norm (z : Model 4) (r : ℝ) (hr : 0 < r) :
    r⁻¹ * normalRadius z = ‖r⁻¹ • normalProjection z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    original_normalProjection_eq, original_normalRadius_eq_norm]

/-- Scaling is through the actual original tangent identifications and the
original bilinear metric; no replacement base tensor is introduced. -/
theorem scale_coneBaseTensor_right (b : SmoothMetric (n := 2) (Model 2))
    (z u v : Model 4) (r : ℝ) :
    r * coneBaseTensor b z u v = b.tensor (baseCoordinates z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates u))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm
        (r • baseCoordinates v)) := by
  change r * b.tensor (baseCoordinates z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates u))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates v)) = _
  rw [map_smul, map_smul, smul_eq_mul]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The diagonal second base-normal jet vanishes by the original mixed
metric identity divided by the actual positive normal-ray parameter. -/
theorem fixedOriginalChart_base_normal_second_jet_diagonal_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x eta : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    let F := chartTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s)
    baseCoordinates (fderiv ℝ (fderiv ℝ F) (axisCoordinates x)
      (normalInclusion eta) (normalInclusion eta)) = 0 := by
  by_cases heta : eta = 0
  · subst eta
    dsimp only
    rw [← baseProjection_apply]
    simp only [map_zero]
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let F := chartTransition S.completion C D
  let g := normalTransition S.completion C D
  let b := S.metricData.surfaceMetrics s
  let a := S.metricData.normalConnections s
  let p := baseTransition S.completion C D x
  let Q := baseCoordinates (fderiv ℝ (fderiv ℝ F) (axisCoordinates x)
    (normalInclusion eta) (normalInclusion eta))
  let Z := normalDirectionRay x eta
  let V : ℝ → Model 4 := fun r => fderiv ℝ F (Z r) (normalInclusion eta)
  let v0 := fderiv ℝ F (axisCoordinates x) (normalInclusion eta)
  let N : ℝ → Model 2 := fun r => r⁻¹ • normalProjection (F (Z r))
  let M : ℝ → Model 2 := fun r => normalProjection (V r)
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hg : g x eta ≠ 0 := by
    intro he
    apply heta
    apply (normalTransition_bijective S.completion C D x hx hy).1
    simpa only [map_zero] using he
  have hF := chartTransition_contDiffAt S.completion C D (axisCoordinates x) hx hy
  have hdF : ContinuousAt (fderiv ℝ F) (axisCoordinates x) :=
    (hF.fderiv_right (m := ∞) (by simp)).continuousAt
  have hZ : Tendsto Z l (𝓝 (axisCoordinates x)) := normalDirectionRay_tendsto x eta
  have hFZ : Tendsto (fun r => F (Z r)) l (𝓝 (F (axisCoordinates x))) :=
    hF.continuousAt.tendsto.comp hZ
  have hV : Tendsto V l (𝓝 v0) :=
    (hdF.clm_apply continuousAt_const).tendsto.comp hZ
  have hM : Tendsto M l (𝓝 (g x eta)) :=
    (normalProjection.continuous.tendsto v0).comp hV
  have hN : Tendsto N l (𝓝 (g x eta)) :=
    chartTransition_normal_direction_slope S.completion C D x eta hx hy
  have hQV : Tendsto (fun r : ℝ => r⁻¹ • baseCoordinates (V r)) l (𝓝 Q) :=
    fixedOriginalChart_base_normal_direction_slope S hS s side c t x eta eta hx hy ht
  have hR : Tendsto (fun r => normalRadius (F (Z r))) l (𝓝 0) := by
    have hh := (normalRadius_continuous.tendsto (F (axisCoordinates x))).comp hFZ
    simpa only [Function.comp_def, F, chartTransition_axis S.completion C D x hx hy,
      normalRadius_axisCoordinates] using hh
  have hpos : ∀ᶠ r : ℝ in l, 0 < r := self_mem_nhdsWithin
  have hRR : Tendsto (fun r => r⁻¹ * normalRadius (F (Z r))) l (𝓝 ‖g x eta‖) := by
    apply hN.norm.congr'
    filter_upwards [hpos] with r hr
    exact (scaled_normalRadius_eq_normalized_norm (F (Z r)) r hr).symm
  have hBZ : Tendsto (fun r => baseCoordinates (F (Z r))) l (𝓝 p) := by
    have hh := (baseProjection.continuous.tendsto (F (axisCoordinates x))).comp hFZ
    simpa only [Function.comp_def, baseProjection_apply, F, chartTransition_axis S.completion C D x hx hy,
      baseCoordinates_axisCoordinates] using hh
  have hBV : Tendsto (fun r => baseCoordinates (V r)) l (𝓝 (baseCoordinates v0)) := by
    simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto v0).comp hV
  have hEval : Continuous (fun q : (Model 2 →L[ℝ] ℝ) × Model 2 => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hAL : Tendsto (fun r => a (baseCoordinates (F (Z r)))) l (𝓝 (a p)) :=
    ((hS.metric.2.1.2.1 s).continuous.tendsto p).comp hBZ
  have hAV : Tendsto (fun r => a (baseCoordinates (F (Z r))) (baseCoordinates (V r))) l
      (𝓝 (a p (baseCoordinates v0))) :=
    (hEval.tendsto _).comp (hAL.prodMk_nhds hBV)
  have hRadV : Tendsto (fun r => NormalCone.radialForm (N r) (M r)) l (𝓝 ‖g x eta‖) := by
    have hh := (hEval.tendsto (NormalCone.radialForm (g x eta), g x eta)).comp
      ((((NormalCone.radialForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hM)
    simpa only [Function.comp_def, radialForm_self] using hh
  have hAngV : Tendsto (fun r => NormalCone.angularForm (N r) (M r)) l (𝓝 0) := by
    have hh := (hEval.tendsto (NormalCone.angularForm (g x eta), g x eta)).comp
      ((((NormalCone.angularForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hM)
    simpa only [Function.comp_def, angularForm_self] using hh
  have hAngConnectionV : Tendsto (fun r => NormalCone.angularForm (N r) (M r) +
      normalRadius (F (Z r)) * a (baseCoordinates (F (Z r))) (baseCoordinates (V r)))
      l (𝓝 0) := by
    simpa only [zero_mul, zero_add] using hAngV.add (hR.mul hAV)
  have hoverlap : ∀ᶠ r : ℝ in l, Z r ∈ C.chart.source ∧ C.chart (Z r) ∈ D.chart.target :=
    hZ.eventually ((C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hx, hy⟩)
  have hradius : ∀ᶠ r : ℝ in l,
      normalRadius (Z r) ≤ innerRadius (endKnot (K := K) side) := by
    have hnear : ∀ᶠ z : Model 4 in 𝓝 (axisCoordinates x),
        normalRadius z < innerRadius (endKnot (K := K) side) :=
      (isOpen_lt normalRadius_continuous continuous_const).mem_nhds
        (by
          change normalRadius (axisCoordinates x) < innerRadius (endKnot (K := K) side)
          rw [normalRadius_axisCoordinates]
          exact innerRadius_pos _)
    exact (hZ.eventually hnear).mono (fun _ h => h.le)
  have htime (r : ℝ) :
      1 < (model4EndSourcePartial (endKnot (K := K) side) c t (Z r)).2.val := by
    simpa [Z, model4EndSourcePartial_apply, normalDirectionRay_apply,
      axis_formula, EuclideanSpace.basisFun_apply] using ht
  have hpair (h : Model 2) : b.tensor p
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
        (fderiv ℝ (baseTransition S.completion C D) x h))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q) = 0 := by
    let U : ℝ → Model 4 := fun r => fderiv ℝ F (Z r) (axisCoordinates h)
    let H : ℝ → Model 2 := fun r => r⁻¹ • normalProjection (U r)
    let B := fderiv ℝ (baseTransition S.completion C D) x h
    let T := (fderiv ℝ g x h) eta
    have hU : Tendsto U l (𝓝 (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))) :=
      (hdF.clm_apply continuousAt_const).tendsto.comp hZ
    have hBU : Tendsto (fun r => baseCoordinates (U r)) l (𝓝 B) := by
      have hh := (baseProjection.continuous.tendsto
        (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))).comp hU
      simpa only [Function.comp_def, baseProjection_apply, F,
        chartTransition_axis_fderiv S.completion C D x h hx hy,
        baseCoordinates_axisCoordinates] using hh
    have hH : Tendsto H l (𝓝 T) :=
      chartTransition_horizontal_normal_direction_slope S.completion C D x h eta hx hy
    have hdot : ⟪g x eta, T⟫_ℝ = 0 :=
      fixedOriginalChart_normalTransition_derivative_inner_zero S hS s side c t x h eta hx hy ht
    have hrad0 : NormalCone.radialForm (g x eta) T = 0 := by
      rw [NormalCone.radialForm_apply]
      delta NormalCone.radialUnit
      rw [real_inner_smul_left, hdot, mul_zero]
    have hRadH : Tendsto (fun r => NormalCone.radialForm (N r) (H r)) l (𝓝 0) := by
      have hh := (hEval.tendsto (NormalCone.radialForm (g x eta), T)).comp
        ((((NormalCone.radialForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hH)
      simpa only [Function.comp_def, hrad0] using hh
    have hAngH : Tendsto (fun r => NormalCone.angularForm (N r) (H r)) l
        (𝓝 (NormalCone.angularForm (g x eta) T)) :=
      (hEval.tendsto _).comp
        ((((NormalCone.angularForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hH)
    have hAU : Tendsto (fun r => a (baseCoordinates (F (Z r))) (baseCoordinates (U r)))
        l (𝓝 (a p B)) := (hEval.tendsto _).comp (hAL.prodMk_nhds hBU)
    have hAngConnectionH : Tendsto (fun r => NormalCone.angularForm (N r) (H r) +
        (r⁻¹ * normalRadius (F (Z r))) *
          a (baseCoordinates (F (Z r))) (baseCoordinates (U r))) l
        (𝓝 (NormalCone.angularForm (g x eta) T + ‖g x eta‖ * a p B)) :=
      hAngH.add (hRR.mul hAU)
    have hbase : Tendsto (fun r => r⁻¹ * coneBaseTensor b (F (Z r)) (U r) (V r)) l
        (𝓝 (b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm B)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q))) := by
      have hh := euclideanMetric_tensor_tendsto l b
        (fun r => baseCoordinates (F (Z r))) (fun r => baseCoordinates (U r))
        (fun r : ℝ => r⁻¹ • baseCoordinates (V r)) p B Q hBZ hBU hQV
      apply hh.congr'
      exact Filter.Eventually.of_forall (fun r =>
        (scale_coneBaseTensor_right b (F (Z r)) (U r) (V r) r⁻¹).symm)
    have hExpr : Tendsto (fun r => r⁻¹ * coneBaseTensor b (F (Z r)) (U r) (V r) +
        NormalCone.radialForm (N r) (H r) * NormalCone.radialForm (N r) (M r) +
        ((NormalCone.angularForm (N r) (H r) + (r⁻¹ * normalRadius (F (Z r))) *
            a (baseCoordinates (F (Z r))) (baseCoordinates (U r))) *
          (NormalCone.angularForm (N r) (M r) + normalRadius (F (Z r)) *
            a (baseCoordinates (F (Z r))) (baseCoordinates (V r)))) / (nu : ℝ)^2)
        l (𝓝 (b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm B)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q))) := by
      simpa only [zero_mul, mul_zero, zero_div, add_zero] using
        (hbase.add (hRadH.mul hRadV)).add
          ((hAngConnectionH.mul hAngConnectionV).div_const ((nu : ℝ)^2))
    have htotal : Tendsto (fun r => r⁻¹ * coneTensor nu b a (F (Z r)) (U r) (V r)) l
        (𝓝 (b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm B)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q))) := by
      apply hExpr.congr'
      filter_upwards [hoverlap, hpos] with r hr hp
      have hn := chartTransition_off_axis S.completion C D (Z r) hr.1 hr.2
        (normalDirectionRay_off_axis x eta r heta hp.ne')
      exact (coneTensor_scaled_mixed_normalForm nu b a (F (Z r)) (U r) (V r) hn r hp).symm
    have hzero : Tendsto (fun r => r⁻¹ * coneTensor nu b a (F (Z r)) (U r) (V r)) l (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hoverlap, hpos, hradius] with r hr hp hrad
      have hh : (axisCoordinates h) 2 = 0 ∧ (axisCoordinates h) 3 = 0 := by
        simp [axis_formula, EuclideanSpace.basisFun_apply]
      have hw : (normalInclusion eta) 0 = 0 ∧ (normalInclusion eta) 1 = 0 := by
        delta normalInclusion
        simp [innerSL_apply_apply, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left]
      have hm : coneTensor nu b a (F (Z r)) (U r) (V r) = 0 :=
        fixedOriginalCone_base_normal_zero S hS s side c t (Z r) hr.1 hr.2
          (normalDirectionRay_off_axis x eta r heta hp.ne') (htime r) hrad
          (axisCoordinates h) (normalInclusion eta) hh hw
      change 0 = r⁻¹ * coneTensor nu b a (F (Z r)) (U r) (V r)
      rw [hm, mul_zero]
    exact tendsto_nhds_unique htotal hzero
  obtain ⟨h, hh⟩ := (baseTransition_fderiv_bijective S.completion C D x hx hy).2 Q
  have hQQ := hpair h
  rw [hh] at hQQ
  change Q = 0
  by_contra hQ
  have hn : (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q ≠ 0 := by
    intro he
    apply hQ
    have hi := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) p) he
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using hi
  have hp := b.positive p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm Q) hn
  rw [hQQ] at hp
  exact lt_irrefl 0 hp

/-- The full actual second normal-normal base block vanishes.  Symmetry is
proved for the same actual chart transition before real polarization. -/
theorem fixedOriginalChart_base_normal_second_jet_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x eta w : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    let F := chartTransition S.completion (uniformEndNormalChart S.completion side c t)
      (S.metricData.normalCharts s)
    baseCoordinates (fderiv ℝ (fderiv ℝ F) (axisCoordinates x)
      (normalInclusion eta) (normalInclusion w)) = 0 := by
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let F := chartTransition S.completion C D
  let L := fderiv ℝ (fderiv ℝ F) (axisCoordinates x)
  have hdiag (v : Model 2) : baseProjection (L (normalInclusion v) (normalInclusion v)) = 0 :=
    fixedOriginalChart_base_normal_second_jet_diagonal_zero S hS s side c t x v hx hy ht
  have hF := chartTransition_contDiffAt S.completion C D (axisCoordinates x) hx hy
  have hsym : baseProjection (L (normalInclusion w) (normalInclusion eta)) =
      baseProjection (L (normalInclusion eta) (normalInclusion w)) :=
    congrArg baseProjection ((hF.isSymmSndFDerivAt (by simp)).eq
      (normalInclusion w) (normalInclusion eta))
  have hsum := hdiag (eta + w)
  simp only [map_add, add_apply] at hsum
  rw [hdiag eta, hdiag w, hsym, zero_add, add_zero] at hsum
  change baseProjection (L (normalInclusion eta) (normalInclusion w)) = 0
  apply PiLp.ext
  intro i
  have hi := congrArg (fun v : Model 2 => v i) hsum
  change baseProjection (L (normalInclusion eta) (normalInclusion w)) i +
    baseProjection (L (normalInclusion eta) (normalInclusion w)) i = 0 at hi
  change baseProjection (L (normalInclusion eta) (normalInclusion w)) i = 0
  linarith

end KnotHolonomy.ContractRevision20261025.NativeFixedOriginalSecondNormalJet

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalSecondNormalJet -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalConnectionLaw -/
section

/-!
The actual zero-connection transformation law from the canonical tube chart
to ONE FIXED original chart of the SAME Raw on an actual time > 1 overlap.

Use the original mixed metric divided by the positive ray parameter with
normal test direction J eta.  The actual Q2 theorem removes the base term.
The horizontal radial factor tends to zero by differentiated neighborhood
O(2).  The angular factors tend to the actual connection expression A and
to angularForm(g eta,g(J eta)).  The latter is nonzero by the actual normal
coframe decomposition and O(2); no determinant sign is assumed.  The original
positive cone integer then forces A = 0.  The original radial/angular frame
decomposition converts both zero coframe coefficients into the vector law.

The actual source/target, original inner radius for metric evaluation, fixed
s and actual time > 1 remain explicit.  This law does not state that the
arbitrary original connection is zero in its own chart.  PositiveOrthogonal,
all-positive-time end frames, raw/preferred end-rate identification, tail
curvature/integrability and the global Thom/Euler output remain separate.
This source and fresh imports are candidates without native qualification.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalConnectionLaw
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndSourceDerivative
open KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025.NativeConeMetricAxisLimit
open KnotHolonomy.ContractRevision20261025.NativeEuclideanBaseMetric
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalJetLimits
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalSecondNormalJet
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

/-- The two original positive quarter-turn formulae are the same map in
the unchanged original Euclidean normal carrier. -/
theorem normalQuarterTurn_eq_coneQuarterTurn (v : Model 2) :
    normalQuarterTurn v = NormalCone.quarterTurn v := by
  rw [NormalCone.quarterTurn_apply]
  delta normalQuarterTurn
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem radialForm_eq_zero_of_inner_eq_zero (z v : Model 2)
    (h : ⟪z, v⟫_ℝ = 0) : NormalCone.radialForm z v = 0 := by
  rw [NormalCone.radialForm_apply]
  delta NormalCone.radialUnit
  rw [real_inner_smul_left, h, mul_zero]

theorem angularForm_quarterTurn_self (z : Model 2) :
    NormalCone.angularForm z (NormalCone.quarterTurn z) = ‖z‖ := by
  rw [NormalCone.angularForm_apply]
  delta NormalCone.angularUnit
  rw [real_inner_smul_left, NormalCone.quarterTurn_inner]
  have hh := radialForm_self z
  rw [NormalCone.radialForm_apply] at hh
  delta NormalCone.radialUnit at hh
  rw [real_inner_smul_left] at hh
  exact hh

/-- A length-preserving actual linear map has a nonzero angular coframe
value on the transported positive angular direction.  This does not choose
one of the two possible determinant signs. -/
theorem angularForm_orthogonal_image_ne_zero
    (g : Model 2 →L[ℝ] Model 2) (hNorm : ∀ v : Model 2, ‖g v‖ = ‖v‖)
    (eta : Model 2) (heta : eta ≠ 0) :
    NormalCone.angularForm (g eta) (g (NormalCone.quarterTurn eta)) ≠ 0 := by
  have hinner := (LinearMap.norm_map_iff_inner_map_map g).mp hNorm
  have hge : g eta ≠ 0 := by
    intro he
    have hh := congrArg norm he
    rw [hNorm, norm_zero] at hh
    exact heta (norm_eq_zero.mp hh)
  have hgJ : g (NormalCone.quarterTurn eta) ≠ 0 := by
    intro he
    have hh := congrArg norm he
    rw [hNorm, NormalCone.quarterTurn_norm, norm_zero] at hh
    exact heta (norm_eq_zero.mp hh)
  have hrad : NormalCone.radialForm (g eta) (g (NormalCone.quarterTurn eta)) = 0 := by
    apply radialForm_eq_zero_of_inner_eq_zero
    rw [hinner, NormalCone.inner_quarterTurn_self]
  intro hang
  have hh := NormalCone.frame_expansion hge (g (NormalCone.quarterTurn eta))
  simp only [hrad, hang, zero_smul, zero_add] at hh
  exact hgJ hh.symm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The actual original connection transformation equation on a genuine
canonical-to-original tail overlap, with the original chart index fixed. -/
theorem fixedOriginalChart_normal_connection_law
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x h eta : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    let C := uniformEndNormalChart S.completion side c t
    let D := S.metricData.normalCharts s
    let g := normalTransition S.completion C D
    let q := baseTransition S.completion C D
    (fderiv ℝ g x h) eta +
      (S.metricData.normalConnections s (q x) (fderiv ℝ q x h)) •
        normalQuarterTurn (g x eta) = 0 := by
  by_cases heta : eta = 0
  · subst eta
    simp only [map_zero, normalQuarterTurn_eq_coneQuarterTurn, smul_zero, zero_add]
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let F := chartTransition S.completion C D
  let g := normalTransition S.completion C D
  let b := S.metricData.surfaceMetrics s
  let a := S.metricData.normalConnections s
  let p := baseTransition S.completion C D x
  let B := fderiv ℝ (baseTransition S.completion C D) x h
  let T := (fderiv ℝ g x h) eta
  let theta := NormalCone.quarterTurn eta
  let Z := normalDirectionRay x eta
  let U : ℝ → Model 4 := fun r => fderiv ℝ F (Z r) (axisCoordinates h)
  let V : ℝ → Model 4 := fun r => fderiv ℝ F (Z r) (normalInclusion theta)
  let v0 := fderiv ℝ F (axisCoordinates x) (normalInclusion theta)
  let N : ℝ → Model 2 := fun r => r⁻¹ • normalProjection (F (Z r))
  let H : ℝ → Model 2 := fun r => r⁻¹ • normalProjection (U r)
  let M : ℝ → Model 2 := fun r => normalProjection (V r)
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hNorm (v : Model 2) : ‖g x v‖ = ‖v‖ :=
    fixedOriginalChart_normalTransition_norm S hS s side c t x v hx hy ht
  have hg : g x eta ≠ 0 := by
    intro he
    have hh := congrArg norm he
    rw [hNorm, norm_zero] at hh
    exact heta (norm_eq_zero.mp hh)
  have hAngularNe : NormalCone.angularForm (g x eta) (g x theta) ≠ 0 :=
    angularForm_orthogonal_image_ne_zero (g x) hNorm eta heta
  have hdot : ⟪g x eta, T⟫_ℝ = 0 :=
    fixedOriginalChart_normalTransition_derivative_inner_zero S hS s side c t x h eta hx hy ht
  have hradT : NormalCone.radialForm (g x eta) T = 0 :=
    radialForm_eq_zero_of_inner_eq_zero (g x eta) T hdot
  have hF := chartTransition_contDiffAt S.completion C D (axisCoordinates x) hx hy
  have hdF : ContinuousAt (fderiv ℝ F) (axisCoordinates x) :=
    (hF.fderiv_right (m := ∞) (by simp)).continuousAt
  have hZ : Tendsto Z l (𝓝 (axisCoordinates x)) := normalDirectionRay_tendsto x eta
  have hFZ : Tendsto (fun r => F (Z r)) l (𝓝 (F (axisCoordinates x))) :=
    hF.continuousAt.tendsto.comp hZ
  have hU : Tendsto U l (𝓝 (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))) :=
    (hdF.clm_apply continuousAt_const).tendsto.comp hZ
  have hV : Tendsto V l (𝓝 v0) :=
    (hdF.clm_apply continuousAt_const).tendsto.comp hZ
  have hM : Tendsto M l (𝓝 (g x theta)) :=
    (normalProjection.continuous.tendsto v0).comp hV
  have hN : Tendsto N l (𝓝 (g x eta)) :=
    chartTransition_normal_direction_slope S.completion C D x eta hx hy
  have hH : Tendsto H l (𝓝 T) :=
    chartTransition_horizontal_normal_direction_slope S.completion C D x h eta hx hy
  have hQ : baseCoordinates (fderiv ℝ (fderiv ℝ F) (axisCoordinates x)
      (normalInclusion eta) (normalInclusion theta)) = 0 :=
    fixedOriginalChart_base_normal_second_jet_zero S hS s side c t x eta theta hx hy ht
  have hQV : Tendsto (fun r : ℝ => r⁻¹ • baseCoordinates (V r)) l (𝓝 (0 : Model 2)) := by
    have hh : Tendsto (fun r : ℝ => r⁻¹ • baseCoordinates (V r)) l
        (𝓝 (baseCoordinates (fderiv ℝ (fderiv ℝ F) (axisCoordinates x)
          (normalInclusion eta) (normalInclusion theta)))) :=
      fixedOriginalChart_base_normal_direction_slope S hS s side c t x eta theta hx hy ht
    simpa only [hQ] using hh
  have hR : Tendsto (fun r => normalRadius (F (Z r))) l (𝓝 0) := by
    have hh := (normalRadius_continuous.tendsto (F (axisCoordinates x))).comp hFZ
    simpa only [Function.comp_def, F, chartTransition_axis S.completion C D x hx hy,
      normalRadius_axisCoordinates] using hh
  have hpos : ∀ᶠ r : ℝ in l, 0 < r := self_mem_nhdsWithin
  have hRR : Tendsto (fun r => r⁻¹ * normalRadius (F (Z r))) l (𝓝 ‖g x eta‖) := by
    apply hN.norm.congr'
    filter_upwards [hpos] with r hr
    exact (scaled_normalRadius_eq_normalized_norm (F (Z r)) r hr).symm
  have hBZ : Tendsto (fun r => baseCoordinates (F (Z r))) l (𝓝 p) := by
    have hh := (baseProjection.continuous.tendsto (F (axisCoordinates x))).comp hFZ
    simpa only [Function.comp_def, baseProjection_apply, F, chartTransition_axis S.completion C D x hx hy,
      baseCoordinates_axisCoordinates] using hh
  have hBU : Tendsto (fun r => baseCoordinates (U r)) l (𝓝 B) := by
    have hh := (baseProjection.continuous.tendsto
      (fderiv ℝ F (axisCoordinates x) (axisCoordinates h))).comp hU
    simpa only [Function.comp_def, baseProjection_apply, F,
      chartTransition_axis_fderiv S.completion C D x h hx hy,
      baseCoordinates_axisCoordinates] using hh
  have hBV : Tendsto (fun r => baseCoordinates (V r)) l (𝓝 (baseCoordinates v0)) := by
    simpa only [Function.comp_def, baseProjection_apply] using (baseProjection.continuous.tendsto v0).comp hV
  have hEval : Continuous (fun q : (Model 2 →L[ℝ] ℝ) × Model 2 => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hAL : Tendsto (fun r => a (baseCoordinates (F (Z r)))) l (𝓝 (a p)) :=
    ((hS.metric.2.1.2.1 s).continuous.tendsto p).comp hBZ
  have hAU : Tendsto (fun r => a (baseCoordinates (F (Z r))) (baseCoordinates (U r)))
      l (𝓝 (a p B)) := (hEval.tendsto _).comp (hAL.prodMk_nhds hBU)
  have hAV : Tendsto (fun r => a (baseCoordinates (F (Z r))) (baseCoordinates (V r))) l
      (𝓝 (a p (baseCoordinates v0))) :=
    (hEval.tendsto _).comp (hAL.prodMk_nhds hBV)
  have hRadH : Tendsto (fun r => NormalCone.radialForm (N r) (H r)) l (𝓝 0) := by
    have hh := (hEval.tendsto (NormalCone.radialForm (g x eta), T)).comp
      ((((NormalCone.radialForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hH)
    simpa only [Function.comp_def, hradT] using hh
  have hRadV : Tendsto (fun r => NormalCone.radialForm (N r) (M r)) l
      (𝓝 (NormalCone.radialForm (g x eta) (g x theta))) :=
    (hEval.tendsto _).comp
      ((((NormalCone.radialForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hM)
  have hAngH : Tendsto (fun r => NormalCone.angularForm (N r) (H r)) l
      (𝓝 (NormalCone.angularForm (g x eta) T)) :=
    (hEval.tendsto _).comp
      ((((NormalCone.angularForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hH)
  have hAngV : Tendsto (fun r => NormalCone.angularForm (N r) (M r)) l
      (𝓝 (NormalCone.angularForm (g x eta) (g x theta))) :=
    (hEval.tendsto _).comp
      ((((NormalCone.angularForm_contDiffAt hg).continuousAt.tendsto).comp hN).prodMk_nhds hM)
  have hAngConnectionH : Tendsto (fun r => NormalCone.angularForm (N r) (H r) +
      (r⁻¹ * normalRadius (F (Z r))) *
        a (baseCoordinates (F (Z r))) (baseCoordinates (U r))) l
      (𝓝 (NormalCone.angularForm (g x eta) T + ‖g x eta‖ * a p B)) :=
    hAngH.add (hRR.mul hAU)
  have hAngConnectionV : Tendsto (fun r => NormalCone.angularForm (N r) (M r) +
      normalRadius (F (Z r)) * a (baseCoordinates (F (Z r))) (baseCoordinates (V r))) l
      (𝓝 (NormalCone.angularForm (g x eta) (g x theta))) := by
    simpa only [zero_mul, add_zero] using hAngV.add (hR.mul hAV)
  have hbase : Tendsto (fun r => r⁻¹ * coneBaseTensor b (F (Z r)) (U r) (V r)) l (𝓝 0) := by
    have hh := euclideanMetric_tensor_tendsto l b
      (fun r => baseCoordinates (F (Z r))) (fun r => baseCoordinates (U r))
      (fun r : ℝ => r⁻¹ • baseCoordinates (V r)) p B 0 hBZ hBU hQV
    have hh0 : Tendsto (fun r => b.tensor (baseCoordinates (F (Z r)))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates (F (Z r)))).symm
          (baseCoordinates (U r)))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates (F (Z r)))).symm
          (r⁻¹ • baseCoordinates (V r)))) l (𝓝 0) := by
      simpa only [map_zero] using hh
    apply hh0.congr'
    exact Filter.Eventually.of_forall (fun r =>
      (scale_coneBaseTensor_right b (F (Z r)) (U r) (V r) r⁻¹).symm)
  let A := NormalCone.angularForm (g x eta) T + ‖g x eta‖ * a p B
  let Bangle := NormalCone.angularForm (g x eta) (g x theta)
  have hExpr : Tendsto (fun r => r⁻¹ * coneBaseTensor b (F (Z r)) (U r) (V r) +
      NormalCone.radialForm (N r) (H r) * NormalCone.radialForm (N r) (M r) +
      ((NormalCone.angularForm (N r) (H r) + (r⁻¹ * normalRadius (F (Z r))) *
          a (baseCoordinates (F (Z r))) (baseCoordinates (U r))) *
        (NormalCone.angularForm (N r) (M r) + normalRadius (F (Z r)) *
          a (baseCoordinates (F (Z r))) (baseCoordinates (V r)))) / (nu : ℝ)^2)
      l (𝓝 ((A * Bangle) / (nu : ℝ)^2)) := by
    simpa only [zero_mul, zero_add] using
      (hbase.add (hRadH.mul hRadV)).add
        ((hAngConnectionH.mul hAngConnectionV).div_const ((nu : ℝ)^2))
  have hoverlap : ∀ᶠ r : ℝ in l, Z r ∈ C.chart.source ∧ C.chart (Z r) ∈ D.chart.target :=
    hZ.eventually ((C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hx, hy⟩)
  have htotal : Tendsto (fun r => r⁻¹ * coneTensor nu b a (F (Z r)) (U r) (V r))
      l (𝓝 ((A * Bangle) / (nu : ℝ)^2)) := by
    apply hExpr.congr'
    filter_upwards [hoverlap, hpos] with r hr hp
    have hn := chartTransition_off_axis S.completion C D (Z r) hr.1 hr.2
      (normalDirectionRay_off_axis x eta r heta hp.ne')
    exact (coneTensor_scaled_mixed_normalForm nu b a (F (Z r)) (U r) (V r) hn r hp).symm
  have hradius : ∀ᶠ r : ℝ in l,
      normalRadius (Z r) ≤ innerRadius (endKnot (K := K) side) := by
    have hnear : ∀ᶠ z : Model 4 in 𝓝 (axisCoordinates x),
        normalRadius z < innerRadius (endKnot (K := K) side) :=
      (isOpen_lt normalRadius_continuous continuous_const).mem_nhds
        (by
          change normalRadius (axisCoordinates x) < innerRadius (endKnot (K := K) side)
          rw [normalRadius_axisCoordinates]
          exact innerRadius_pos _)
    exact (hZ.eventually hnear).mono (fun _ h => h.le)
  have htime (r : ℝ) :
      1 < (model4EndSourcePartial (endKnot (K := K) side) c t (Z r)).2.val := by
    simpa [Z, model4EndSourcePartial_apply, normalDirectionRay_apply,
      axis_formula, EuclideanSpace.basisFun_apply] using ht
  have hzero : Tendsto (fun r => r⁻¹ * coneTensor nu b a (F (Z r)) (U r) (V r)) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hoverlap, hpos, hradius] with r hr hp hrad
    have hh : (axisCoordinates h) 2 = 0 ∧ (axisCoordinates h) 3 = 0 := by
      simp [axis_formula, EuclideanSpace.basisFun_apply]
    have hw : (normalInclusion theta) 0 = 0 ∧ (normalInclusion theta) 1 = 0 := by
      delta normalInclusion
      simp [innerSL_apply_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
    have hm : coneTensor nu b a (F (Z r)) (U r) (V r) = 0 :=
      fixedOriginalCone_base_normal_zero S hS s side c t (Z r) hr.1 hr.2
        (normalDirectionRay_off_axis x eta r heta hp.ne') (htime r) hrad
        (axisCoordinates h) (normalInclusion theta) hh hw
    change 0 = r⁻¹ * coneTensor nu b a (F (Z r)) (U r) (V r)
    rw [hm, mul_zero]
  have hlimit : (A * Bangle) / (nu : ℝ)^2 = 0 := tendsto_nhds_unique htotal hzero
  have hnuPos : 0 < (nu : ℝ) := Nat.cast_pos.mpr hS.metric.1
  have hnu : (nu : ℝ) ≠ 0 := hnuPos.ne'
  have hprod : A * Bangle = 0 := by
    have hh := (div_eq_iff (pow_ne_zero 2 hnu)).mp hlimit
    simpa only [zero_mul] using hh
  have hA : A = 0 := (mul_eq_zero.mp hprod).resolve_right hAngularNe
  let W := T + (a p B) • normalQuarterTurn (g x eta)
  have hRadW : NormalCone.radialForm (g x eta) W = 0 := by
    change NormalCone.radialForm (g x eta)
      (T + (a p B) • normalQuarterTurn (g x eta)) = 0
    rw [map_add, map_smul, smul_eq_mul, hradT, normalQuarterTurn_eq_coneQuarterTurn]
    have hh := radialForm_eq_zero_of_inner_eq_zero (g x eta) (NormalCone.quarterTurn (g x eta))
      (NormalCone.inner_quarterTurn_self (g x eta))
    rw [hh, mul_zero, zero_add]
  have hAngW : NormalCone.angularForm (g x eta) W = 0 := by
    change NormalCone.angularForm (g x eta)
      (T + (a p B) • normalQuarterTurn (g x eta)) = 0
    rw [map_add, map_smul, smul_eq_mul, normalQuarterTurn_eq_coneQuarterTurn,
      angularForm_quarterTurn_self]
    change NormalCone.angularForm (g x eta) T + ‖g x eta‖ * a p B = 0 at hA
    nlinarith
  have hW := NormalCone.frame_expansion hg W
  simp only [hRadW, hAngW, zero_smul, zero_add] at hW
  exact hW.symm

end KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalConnectionLaw

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalConnectionLaw -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalCurvatureTail -/
section

/-!
Actual original normal-connection curvature vanishes on the product tail.

The canonical-to-original connection law is already derived from the SAME
Raw's actual metric.  Here its source/target/time conditions are shown to
hold on a genuine neighborhood.  The left-action curvature lemma is applied
to the actual pullbackConnection, retaining the original positive quarter-
turn.  The actual base-transition derivative is onto, so vanishing of its
pullback curvature gives zero curvature for the original connection itself.

There is no choice of determinant sign and no use of g*J=J*g.  There is no
claim that the original connection coefficient vanishes.  Global curvature
form construction, compact/core integration and full end comparison remain.
This source is a candidate; no native qualification is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalCurvatureTail
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalConnectionLaw
open KnotHolonomy.ContractRevision20261025.NativeNormalLeftConnectionCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- Zero curvature of the actual original normal connection in every pair
of original base tangent directions at an actual canonical tail point. -/
theorem fixedOriginalChart_normal_curvature_zero_on_tail
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (x u v : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart S.completion side c t).chart.source)
    (hy : (uniformEndNormalChart S.completion side c t).chart (axisCoordinates x) ∈
      (S.metricData.normalCharts s).chart.target)
    (ht : 1 < (model4EndSourcePartial (endKnot (K := K) side) c t (axisCoordinates x)).2.val) :
    localNormalCurvature (S.metricData.normalConnections s)
      (baseTransition S.completion (uniformEndNormalChart S.completion side c t)
        (S.metricData.normalCharts s) x) u v = 0 := by
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let P := model4EndSourcePartial (endKnot (K := K) side) c t
  let a := S.metricData.normalConnections s
  let b := baseTransition S.completion C D
  let g := normalTransition S.completion C D
  let beta := pullbackConnection a b
  let J : Model 2 →L[ℝ] Model 2 :=
    (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hJ (w : Model 2) : J w = normalQuarterTurn w := rfl
  have ha : ContDiffAt ℝ ∞ a (b x) := (hS.metric.2.1.2.1 s).contDiffAt
  have hb : ContDiffAt ℝ ∞ b x := baseTransition_smoothAt S.completion C D x hx hy
  have hg : ContDiffAt ℝ ∞ g x := normalTransition_smoothAt S.completion C D x hx hy
  have hbeta : ContDiffAt ℝ ∞ beta x := pullbackConnection_smoothAt a b x ha hb
  have hxP : axisCoordinates x ∈ P.source := by
    apply (model4EndSourcePartial_source_iff _ c t _).mpr
    have hh := (uniformEndNormalChart_source_iff S.completion side c t _).mp hx
    exact ⟨hh.1, hh.2.1⟩
  have hP : ContinuousAt P (axisCoordinates x) :=
    (P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hxP)).continuousAt
  have haxis : ContinuousAt (axisCoordinates : Model 2 → Model 4) x :=
    axisInclusion.continuous.continuousAt
  have hT : ContinuousAt (fun y : Model 2 => (P (axisCoordinates y)).2.val) x :=
    continuous_subtype_val.continuousAt.comp ((hP.comp haxis).snd)
  have htime : ∀ᶠ y : Model 2 in 𝓝 x, 1 < (P (axisCoordinates y)).2.val :=
    hT.tendsto.eventually (Ioi_mem_nhds ht)
  have hlaw : ∀ᶠ y : Model 2 in 𝓝 x, ∀ r w : Model 2,
      fderiv ℝ g y r w + beta y r • J (g y w) = 0 := by
    filter_upwards [transition_overlap_eventually S.completion C D x hx hy, htime]
      with y hy hty
    intro r w
    exact fixedOriginalChart_normal_connection_law S hS s side c t y r w hy.1 hy.2 hty
  let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun w : Model 2 => w 0) h
    norm_num [e, EuclideanSpace.basisFun_apply] at h0
  have hnonzero : J (g x e) ≠ 0 := by
    intro h
    have hh := congrArg norm h
    rw [hJ, normalQuarterTurn_eq_coneQuarterTurn, NormalCone.quarterTurn_norm,
      fixedOriginalChart_normalTransition_norm S hS s side c t x e hx hy ht, norm_zero] at hh
    exact he (norm_eq_zero.mp hh)
  have hpull (r w : Model 2) : localNormalCurvature beta x r w = 0 :=
    left_parallel_frame_curvature_zero beta g J x r w e
      (hbeta.differentiableAt (by simp)) hg hnonzero hlaw
  have hcurv (r w : Model 2) :
      localNormalCurvature a (b x) (fderiv ℝ b x r) (fderiv ℝ b x w) = 0 :=
    (pullbackConnection_curvature a b x r w ha hb).symm.trans (hpull r w)
  obtain ⟨r, hr⟩ := (baseTransition_fderiv_bijective S.completion C D x hx hy).2 u
  obtain ⟨w, hw⟩ := (baseTransition_fderiv_bijective S.completion C D x hx hy).2 v
  change localNormalCurvature a (b x) u v = 0
  rw [← hr, ← hw]
  exact hcurv r w

end KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalCurvatureTail

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalCurvatureTail -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndRawRate -/
section

/-!
The actual raw original end frame and its actual connection rate on time > 1.

Choose a canonical chart once at the center, and keep the original chart
index s fixed.  The preceding actual inverse-chart germ identifies the raw
frame with the canonical-to-original normal transition composed with the
actual raw base-coordinate map.  The actual source time is recovered by
injectivity of the original uniform tube.  The chain rule thus transports
the already derived original connection equation into the literal original
longitude/time parameters.  The scalar raw rate is then zero by its own
definition, with its chart frozen exactly as prescribed there.

This is a tail result for the SAME full original Raw/GeometryConditions.
It does not provide all-positive-time PositiveOrthogonal, the preferred
rotation formula, any boundary-integral limit, or the full construction.
All fresh sources remain candidates until their own native qualification.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalEndRawRate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndFixedFrameGerm
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalIsometry
open KnotHolonomy.ContractRevision20261025.NativeFixedOriginalNormalConnectionLaw
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndFixedChartCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- Smoothness, actual O(2) norm preservation and the covariant derivative
equation for the raw frame in a fixed original chart, in literal end
parameters.  Only the actual product tail time > 1 is asserted. -/
theorem fixedOriginalEnd_raw_frame_tail_data
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (side : Bool) (z : Model 2)
    (ht : 1 < z 1)
    (hD : originalEndTube (d := d) side z 0 ∈ (S.metricData.normalCharts s).chart.target) :
    let D := S.metricData.normalCharts s
    let graw := endNormalTransitionInFrame S.completion D (originalEndTube (d := d)) side
    let ψ := fun y : Model 2 => baseCoordinates
      (D.chart.symm (originalEndTube (d := d) side y 0))
    ContDiffAt ℝ ∞ graw z ∧ (∀ eta : Model 2, ‖graw z eta‖ = ‖eta‖) ∧
      ∀ h eta : Model 2,
        (fderiv ℝ graw z h) eta +
          (S.metricData.normalConnections s (ψ z) (fderiv ℝ ψ z h)) •
            normalQuarterTurn (graw z eta) = 0 := by
  have hz : 0 < z 1 := lt_trans zero_lt_one ht
  let c := Circle.exp (z 0)
  let t : Completion.PositiveTime := ⟨z 1, hz⟩
  let C := uniformEndNormalChart S.completion side c t
  let D := S.metricData.normalCharts s
  let φ : Model 2 → Model 2 := fun y => baseCoordinates
    (C.chart.symm (originalEndTube (d := d) side y 0))
  let ψ : Model 2 → Model 2 := fun y => baseCoordinates
    (D.chart.symm (originalEndTube (d := d) side y 0))
  let x := φ z
  let g := normalTransition S.completion C D
  let b := baseTransition S.completion C D
  let graw := endNormalTransitionInFrame S.completion D (originalEndTube (d := d)) side
  have hC : originalEndTube (d := d) side z 0 ∈ C.chart.target := by
    rw [← endTube_eq_originalEndTube side z 0 hz, endTube_zero]
    exact uniformEndNormalChart_covers S.completion side c t
  have haxis : C.chart.symm (originalEndTube (d := d) side z 0) = axisCoordinates x :=
    originalEndTube_inverse_axis S.completion C side z hC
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
  have hφ : ContDiffAt ℝ ∞ φ z :=
    originalEndTube_inverse_base_contDiffAt S.completion C side z hz hC
  have hg : ContDiffAt ℝ ∞ g x := normalTransition_smoothAt S.completion C D x hx hy
  have hb : ContDiffAt ℝ ∞ b x := baseTransition_smoothAt S.completion C D x hx hy
  have heg : graw =ᶠ[𝓝 z] g ∘ φ :=
    uniformEnd_original_frame_factorization_eventually S.completion D side c t z hz hC hD
  have heb : ψ =ᶠ[𝓝 z] b ∘ φ := by
    filter_upwards [originalEndTube_target_eventually S.completion C side z 0 hz hC]
      with y hyC
    exact originalEndTube_base_transition S.completion C D side y hyC.2
  have hgval : graw z = g x := heg.self_of_nhds
  have hbval : ψ z = b x := heb.self_of_nhds
  have hgcomp : HasFDerivAt (g ∘ φ)
      ((fderiv ℝ g x).comp (fderiv ℝ φ z)) z :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp z
      (hφ.differentiableAt (by simp)).hasFDerivAt
  have hbcomp : HasFDerivAt (b ∘ φ)
      ((fderiv ℝ b x).comp (fderiv ℝ φ z)) z :=
    (hb.differentiableAt (by simp)).hasFDerivAt.comp z
      (hφ.differentiableAt (by simp)).hasFDerivAt
  have hgd : fderiv ℝ graw z = (fderiv ℝ g x).comp (fderiv ℝ φ z) :=
    (heg.fderiv_eq (𝕜 := ℝ)).trans hgcomp.fderiv
  have hbd : fderiv ℝ ψ z = (fderiv ℝ b x).comp (fderiv ℝ φ z) :=
    (heb.fderiv_eq (𝕜 := ℝ)).trans hbcomp.fderiv
  refine ⟨(hg.comp z hφ).congr_of_eventuallyEq heg, ?_, ?_⟩
  · intro eta
    change ‖graw z eta‖ = ‖eta‖
    rw [hgval]
    exact fixedOriginalChart_normalTransition_norm S hS s side c t x eta hx hy htime
  · intro h eta
    change (fderiv ℝ graw z h) eta +
      (S.metricData.normalConnections s (ψ z) (fderiv ℝ ψ z h)) •
        normalQuarterTurn (graw z eta) = 0
    rw [hgd, hbd, hbval, hgval]
    exact fixedOriginalChart_normal_connection_law S hS s side c t x
      (fderiv ℝ φ z h) eta hx hy htime

/-- The literal original raw rate vanishes on the product tail.  The chart
indexed by the center surface point is held fixed while differentiating. -/
theorem original_rawEndConnectionRate_eq_zero_on_tail
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (side : Bool) (z : Model 2) (ht : 1 < z 1) :
    rawEndConnectionRate S side z = 0 := by
  let s := surfaceEndPoint (d := d) side z
  let D := S.metricData.normalCharts s
  have hD : originalEndTube (d := d) side z 0 ∈ D.chart.target := by
    rw [originalEndTube_zero]
    exact hS.metric.2.1.1 s
  have h := (fixedOriginalEnd_raw_frame_tail_data S hS s side z ht hD).2.2
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  change inner ℝ
    (endNormalTransitionInFrame S.completion D (originalEndTube (d := d)) side z
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)) _ = 0
  rw [h, inner_zero_right]

end KnotHolonomy.ContractRevision20261025.NativeOriginalEndRawRate

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndRawRate -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativePreferredEndRate -/
section

/-!
The literal generated preferred phase and end rate on the actual product tail.

The original preferredEndNormalRotation is represented by the identical real
continuous linear map, and its smoothness comes from the SAME Output.phase.
The original derivative-defined preferred frame factors through the actual
raw frame by the actual fiber chain rule.  All chart indices stay fixed.

On time > 1 the established raw covariant derivative is zero, and its actual
O(2) norm preservation converts the remaining preferred derivative to the
literal preferredNormalRotationRate.  No determinant sign is needed here:
the raw connection equation is a left-action equation with J(g eta), so no
unjustified commutation of J with an orientation-reversing map is used.

This source does not claim the all-positive-time PreferredNormalFrameChangeOutput
or its integral clause.  It retains the original minus endOrientationSign
definition untouched and makes no boundary trace assertion.
This and its fresh imports are candidates, without native qualification.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261025.NativePreferredEndRate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndFixedFrameGerm
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndMetricTransport
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndRawRate

variable {K : Representative} {d : ImmersedDisk K}

/-- Exactly the original positive quarter-turn, bundled as a linear map. -/
def originalNormalQuarterTurnCLM : Model 2 →L[ℝ] Model 2 :=
  (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

theorem originalNormalQuarterTurnCLM_apply (v : Model 2) :
    originalNormalQuarterTurnCLM v = normalQuarterTurn v := rfl

/-- This is the original preferred normal rotation, with no new phase. -/
def preferredRotationCLM (frame : PreferredFraming.Output K)
    (side : Bool) (z : Model 2) : Model 2 →L[ℝ] Model 2 :=
  if side then
    let w := circleCoordinates (frame.phase (Circle.exp (z 0)))
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight w +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight (normalQuarterTurn w)
  else ContinuousLinearMap.id ℝ (Model 2)

theorem preferredRotationCLM_apply (frame : PreferredFraming.Output K)
    (side : Bool) (z v : Model 2) :
    preferredRotationCLM frame side z v = preferredEndNormalRotation frame side z v := by
  cases side <;> rfl

theorem preferredRotationCLM_smooth (frame : PreferredFraming.Output K) (side : Bool) :
    ContDiff ℝ ∞ (preferredRotationCLM frame side) := by
  cases side
  · exact contDiff_const
  · let w : Model 2 → Model 2 := fun z => circleCoordinates (frame.phase (Circle.exp (z 0)))
    have hw : ContDiff ℝ ∞ w :=
      (circleCoordinates_contMDiff.comp (frame.smooth.comp
        (contMDiff_circleExp.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contMDiff))).contDiff
    change ContDiff ℝ ∞ (fun z : Model 2 =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight (w z) +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (originalNormalQuarterTurnCLM (w z)))
    exact ((ContinuousLinearMap.smulRightL ℝ (Model 2) (Model 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).contDiff.comp hw).add
      ((ContinuousLinearMap.smulRightL ℝ (Model 2) (Model 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)).contDiff.comp
        (originalNormalQuarterTurnCLM.contDiff.comp hw))

/-- The actual preferred second column is the positive quarter-turn of the
actual first column on each end, including the unchanged incoming end. -/
theorem preferredRotationCLM_second_column (frame : PreferredFraming.Output K)
    (side : Bool) (z : Model 2) :
    preferredRotationCLM frame side z (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      normalQuarterTurn (preferredRotationCLM frame side z
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)) := by
  rw [preferredRotationCLM_apply, preferredRotationCLM_apply]
  cases side
  · change EuclideanSpace.basisFun (Fin 2) ℝ 1 =
      normalQuarterTurn (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    delta normalQuarterTurn
    simp [EuclideanSpace.basisFun_apply]
  · change (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 • _ +
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 • _ =
      normalQuarterTurn ((EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 • _ +
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 • _)
    simp [EuclideanSpace.basisFun_apply]

/-- Fiber chain rule for the literal preferred tube and the same fixed
original chart.  Only actual positive time and actual target membership
are needed; no desired frame comparison is a premise. -/
theorem preferred_original_frame_factorization (G : Completion.Geometry d)
    (frame : PreferredFraming.Output K) (D : AdaptedNormalChart G)
    (side : Bool) (z : Model 2) (hz : 0 < z 1)
    (hy : originalEndTube (d := d) side z 0 ∈ D.chart.target) :
    endNormalTransitionInFrame G D (preferredEndTube (d := d) frame) side z =
      (endNormalTransitionInFrame G D (originalEndTube (d := d)) side z).comp
        (preferredRotationCLM frame side z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H : Model 2 → Model 4 := fun v => D.chart.symm (originalEndTube (d := d) side z v)
  let A := preferredRotationCLM frame side z
  have hi := D.smooth_inverse.contMDiffAt (D.chart.open_target.mem_nhds hy)
  have hf := originalEndTube_fiber_contMDiff G side z hz
  have hH : DifferentiableAt ℝ H 0 :=
    ((hi.comp (0 : Model 2) (hf 0)).contDiffAt).differentiableAt (by simp)
  have hH' : DifferentiableAt ℝ H (A 0) := by simpa only [map_zero] using hH
  have hc := hH'.hasFDerivAt.comp (0 : Model 2) A.hasFDerivAt
  have hd : fderiv ℝ (H ∘ A) 0 = (fderiv ℝ H 0).comp A := by
    simpa only [map_zero] using hc.fderiv
  have he : (fun v : Model 2 => D.chart.symm (preferredEndTube (d := d) frame side z v)) =
      H ∘ A := by
    funext v
    change D.chart.symm (originalEndTube (d := d) side z
      (preferredEndNormalRotation frame side z v)) =
      D.chart.symm (originalEndTube (d := d) side z (A v))
    rw [preferredRotationCLM_apply]
  change normalProjection.comp
    (fderiv ℝ (fun v : Model 2 => D.chart.symm
      (preferredEndTube (d := d) frame side z v)) 0) =
    (normalProjection.comp (fderiv ℝ H 0)).comp A
  rw [he, hd]
  rfl

universe u
variable {nu : ℕ} {omega : ℝ}

/-- In the actual product tail, the original preferred rate is exactly the
rate of the SAME generated preferred phase.  The arbitrary original local
connection is retained and cancelled using its derived transformation law. -/
theorem original_preferredEndConnectionRate_eq_rotationRate_on_tail
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (frame : PreferredFraming.Output K) (side : Bool) (z : Model 2)
    (ht : 1 < z 1) :
    endConnectionRate S frame side z = preferredNormalRotationRate frame side z := by
  have hz : 0 < z 1 := lt_trans zero_lt_one ht
  let s := surfaceEndPoint (d := d) side z
  let D := S.metricData.normalCharts s
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let A := preferredRotationCLM frame side
  let g := endNormalTransitionInFrame S.completion D (originalEndTube (d := d)) side
  let gp := endNormalTransitionInFrame S.completion D (preferredEndTube (d := d) frame) side
  let ψ : Model 2 → Model 2 := fun y => baseCoordinates
    (D.chart.symm (originalEndTube (d := d) side y 0))
  let w : Model 2 → Model 2 := fun y => A y (e 0)
  have hD : originalEndTube (d := d) side z 0 ∈ D.chart.target := by
    rw [originalEndTube_zero]
    exact hS.metric.2.1.1 s
  have hraw := fixedOriginalEnd_raw_frame_tail_data S hS s side z ht hD
  have hg : ContDiffAt ℝ ∞ g z := hraw.1
  have hA : ContDiffAt ℝ ∞ A z := (preferredRotationCLM_smooth frame side).contDiffAt
  have he : gp =ᶠ[𝓝 z] (fun y : Model 2 => (g y).comp (A y)) := by
    filter_upwards [originalEndTube_target_eventually S.completion D side z 0 hz hD]
      with y hy
    exact preferred_original_frame_factorization S.completion frame D side y hy.1 hy.2
  have hgp : ContDiffAt ℝ ∞ gp z := (hg.clm_comp hA).congr_of_eventuallyEq he
  have hval : gp z = (g z).comp (A z) := he.self_of_nhds
  have hw : ContDiffAt ℝ ∞ w z := hA.clm_apply contDiffAt_const
  have hcol : (fun y : Model 2 => gp y (e 0)) =ᶠ[𝓝 z]
      (fun y : Model 2 => g y (w y)) := by
    filter_upwards [he] with y hy
    rw [hy]
    rfl
  have hleft : HasFDerivAt (fun y : Model 2 => gp y (e 0))
      ((ContinuousLinearMap.apply ℝ (Model 2) (e 0)).comp (fderiv ℝ gp z)) z :=
    (ContinuousLinearMap.apply ℝ (Model 2) (e 0)).hasFDerivAt.comp z
      (hgp.differentiableAt (by simp)).hasFDerivAt
  have hright := (hg.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hw.differentiableAt (by simp)).hasFDerivAt
  have hderiv : (fderiv ℝ gp z (e 0)) (e 0) =
      g z (fderiv ℝ w z (e 0)) + (fderiv ℝ g z (e 0)) (w z) := by
    have hd := hcol.fderiv_eq (𝕜 := ℝ)
    rw [hleft.fderiv, hright.fderiv] at hd
    exact congrArg (fun L : Model 2 →L[ℝ] Model 2 => L (e 0)) hd
  have hbase : (fun y : Model 2 => baseCoordinates
      (D.chart.symm (preferredEndTube (d := d) frame side y 0))) = ψ := by
    funext y
    change baseCoordinates (D.chart.symm (originalEndTube (d := d) side y
      (preferredEndNormalRotation frame side y 0))) = ψ y
    rw [← preferredRotationCLM_apply, map_zero]
  have hparallel := hraw.2.2 (e 0) (w z)
  have hcov : (fderiv ℝ gp z (e 0)) (e 0) +
      (S.metricData.normalConnections s (ψ z) (fderiv ℝ ψ z (e 0))) •
        normalQuarterTurn (gp z (e 0)) = g z (fderiv ℝ w z (e 0)) := by
    rw [hderiv, hval]
    change g z (fderiv ℝ w z (e 0)) + (fderiv ℝ g z (e 0)) (w z) +
      (S.metricData.normalConnections s (ψ z) (fderiv ℝ ψ z (e 0))) •
        normalQuarterTurn (g z (w z)) = _
    rw [add_assoc, hparallel, add_zero]
  have hinner : ∀ v v' : Model 2, ⟪g z v, g z v'⟫_ℝ = ⟪v, v'⟫_ℝ :=
    (LinearMap.norm_map_iff_inner_map_map (g z)).mp hraw.2.1
  have hwfun : w = fun y : Model 2 => preferredEndNormalRotation frame side y (e 0) := by
    funext y
    exact preferredRotationCLM_apply frame side y (e 0)
  change inner ℝ (gp z (e 1))
    ((fderiv ℝ gp z (e 0)) (e 0) +
      (S.metricData.normalConnections s
        (baseCoordinates (D.chart.symm (preferredEndTube (d := d) frame side z 0)))
        (fderiv ℝ (fun y : Model 2 => baseCoordinates
          (D.chart.symm (preferredEndTube (d := d) frame side y 0))) z (e 0))) •
          normalQuarterTurn (gp z (e 0))) = _
  have hbaseval := congrFun hbase z
  rw [hbaseval, hbase, hcov, hval]
  change ⟪g z (A z (e 1)), g z (fderiv ℝ w z (e 0))⟫_ℝ = _
  rw [hinner, preferredRotationCLM_second_column]
  change ⟪normalQuarterTurn (w z), fderiv ℝ w z (e 0)⟫_ℝ = _
  rw [hwfun]
  rfl

/-- The literal pointwise preferred/raw frame-change equality in the actual
tail.  Its all-positive-time and boundary-integral contract clauses remain. -/
theorem original_preferredRaw_rate_change_on_tail
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (frame : PreferredFraming.Output K) (side : Bool) (z : Model 2)
    (ht : 1 < z 1) :
    endConnectionRate S frame side z = rawEndConnectionRate S side z +
      preferredNormalRotationRate frame side z := by
  rw [original_rawEndConnectionRate_eq_zero_on_tail S hS side z ht, zero_add]
  exact original_preferredEndConnectionRate_eq_rotationRate_on_tail S hS frame side z ht

end KnotHolonomy.ContractRevision20261025.NativePreferredEndRate

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativePreferredEndRate -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndTailTrace -/
section

/-!
Exact tail consequences for the ORIGINAL two-ended boundary trace.

Both Boolean ends, the literal interval [0,2*pi], the actual raw/preferred
rates and the original minus endOrientationSign are retained.  The raw rate
vanishes for time > 1, hence so does its complete boundary trace and its
limit.  In that same tail the preferred trace is the actual generated-phase
correction trace.  No phase winding value, orientation sign, all-positive-time
frame comparison, curvature integral or Euler number is assigned.

This source and its fresh dependencies remain unqualified candidates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalEndTailTrace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndRawRate
open KnotHolonomy.ContractRevision20261025.NativePreferredEndRate

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem original_boundary_parameter_time (theta r : ℝ) :
    (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      r • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = r := by
  simp [EuclideanSpace.basisFun_apply]

/-- The original signed sum of both raw boundary integrals is zero on the
actual product tail.  The orientation factors are not replaced by constants. -/
theorem original_rawNormalBoundaryTrace_eq_zero_on_tail
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (r : ℝ) (hr : 1 < r) : rawNormalBoundaryTrace S r = 0 := by
  let Z : ℝ → Model 2 := fun theta => theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    r • EuclideanSpace.basisFun (Fin 2) ℝ 1
  have htime (theta : ℝ) : 1 < (Z theta) 1 := by
    rw [original_boundary_parameter_time]
    exact hr
  change (∑ side : Bool, ∫ theta in Set.Icc (0 : ℝ) (2 * Real.pi),
    -(endOrientationSign S.completion side (Z theta)) *
      rawEndConnectionRate S side (Z theta)) = 0
  apply Finset.sum_eq_zero
  intro side _
  have he : (fun theta : ℝ => -(endOrientationSign S.completion side (Z theta)) *
      rawEndConnectionRate S side (Z theta)) = (fun _ : ℝ => (0 : ℝ)) := by
    funext theta
    rw [original_rawEndConnectionRate_eq_zero_on_tail S hS side (Z theta) (htime theta),
      mul_zero]
  rw [he, integral_zero]

theorem original_rawNormalBoundaryTrace_tendsto_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) :
    Tendsto (rawNormalBoundaryTrace S) atTop (𝓝 (0 : ℝ)) := by
  have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[atTop] rawNormalBoundaryTrace S := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    exact (original_rawNormalBoundaryTrace_eq_zero_on_tail S hS r hr).symm
  exact Tendsto.congr' he tendsto_const_nhds

/-- In the actual tail, the whole signed preferred trace is exactly the
actual generated-phase correction trace.  This does not evaluate its limit. -/
theorem original_preferredBoundaryTrace_eq_correction_on_tail
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (frame : PreferredFraming.Output K) (r : ℝ) (hr : 1 < r) :
    normalBoundaryTrace S frame r = normalFramingCorrectionTrace S frame r := by
  let Z : ℝ → Model 2 := fun theta => theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    r • EuclideanSpace.basisFun (Fin 2) ℝ 1
  change (∑ side : Bool, ∫ theta in Set.Icc (0 : ℝ) (2 * Real.pi),
    -(endOrientationSign S.completion side (Z theta)) *
      endConnectionRate S frame side (Z theta)) =
    ∑ side : Bool, ∫ theta in Set.Icc (0 : ℝ) (2 * Real.pi),
      -(endOrientationSign S.completion side (Z theta)) *
        preferredNormalRotationRate frame side (Z theta)
  apply Finset.sum_congr rfl
  intro side _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun theta => by
    have ht : 1 < (Z theta) 1 := by
      rw [original_boundary_parameter_time]
      exact hr
    change -(endOrientationSign S.completion side (Z theta)) *
        endConnectionRate S frame side (Z theta) =
      -(endOrientationSign S.completion side (Z theta)) *
        preferredNormalRotationRate frame side (Z theta)
    rw [original_preferredEndConnectionRate_eq_rotationRate_on_tail
      S hS frame side (Z theta) ht])

end KnotHolonomy.ContractRevision20261025.NativeOriginalEndTailTrace

end -- close the original EOF noncomputable section
end -- close the new anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndTailTrace -/

end -- close the additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeNormalTailBundle -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity -/
section

/-!
The orientation density of the ACTUAL completed surface end.

The only geometric input is the original given Completion.Geometry.  Its
actual smooth nonvanishing surface top form is evaluated on the actual
mfderiv columns of the original surfaceEndPoint.  Continuity is derived
from the original chart-coefficient smoothness by the actual inverse-chart
chain rule and alternating determinant identity.  Nonvanishing uses the
actual open-surface-end immersion and the genuine circle/time differential.

For each fixed original longitude, a continuous nonzero real density cannot
change sign along positive time.  The conclusion compares the two values of
the original endOrientationSign; it does not assign either sign, supply an
ambient orientation, prove normal-frame isometry, or extend the product
metric condition from time > 1 to all positive time.  No Raw, replacement
metric, normal connection, frame, desired boundary limit, or extra geometric
condition is an input.  This is a source candidate, not native qualification.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.Dots.Development.FlatCorrespondence

section ActualTopForm
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 2) M]
  [IsManifold (𝓡 2) ∞ M]

/-- Evaluation on the actual two differential columns, in the original
ordered Euclidean source coordinates. -/
def orientationPullbackDensity (O : SmoothOrientation (n := 2) M)
    (f : Model 2 → M) (z : Model 2) : ℝ :=
  O.topForm (f z) (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) f z
    (EuclideanSpace.basisFun (Fin 2) ℝ i))

theorem alternating_two_form_coordinate_expansion
    (A : ContinuousAlternatingMap ℝ (Model 2) ℝ (Fin 2))
    (v : Fin 2 → Model 2) :
    A v = A (EuclideanSpace.basisFun (Fin 2) ℝ) *
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v := by
  have h := congrArg (fun B : (Model 2) [⋀^Fin 2]→ₗ[ℝ] ℝ => B v)
    (A.toAlternatingMap.eq_smul_basis_det
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
  simpa only [AlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap, OrthonormalBasis.coe_toBasis] using h

theorem coordinate_determinant_continuous :
    Continuous (fun L : Model 2 →L[ℝ] Model 2 =>
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hc : Continuous (fun L : Model 2 →L[ℝ] Model 2 => fun i : Fin 2 => L (e i)) :=
    continuous_pi (fun i => (ContinuousLinearMap.apply ℝ (Model 2) (e i)).continuous)
  simpa only [e, Module.Basis.det_apply, Function.comp_def, OrthonormalBasis.coe_toBasis]
    using (e.continuous_toMatrix.comp hc).matrix_det

/-- The coordinate formula uses the actual inverse-chart derivative, and
the same original top form at the same point. -/
theorem orientationPullbackDensity_eq_chart
    (O : SmoothOrientation (n := 2) M) (f : Model 2 → M)
    (a : M) (z : Model 2)
    (hz : f z ∈ (extChartAt (𝓡 2) a).source)
    (hf : MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) f z) :
    orientationPullbackDensity O f z =
      O.topForm ((extChartAt (𝓡 2) a).symm (extChartAt (𝓡 2) a (f z)))
        (chartFrame a (extChartAt (𝓡 2) a (f z))) *
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => fderiv ℝ ((extChartAt (𝓡 2) a) ∘ f) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let e := extChartAt (𝓡 2) a
  let D := mfderiv 𝓘(ℝ, Model 2) (𝓡 2) f z
  let J := fderiv ℝ (e ∘ f) z
  let L := mfderiv 𝓘(ℝ, Model 2) (𝓡 2) e.symm (e (f z))
  have hleft : L.comp (mfderiv (𝓡 2) 𝓘(ℝ, Model 2) e (f z)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) (f z)) := by
    simpa only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
        (I := 𝓡 2) hz)
  have hJ : fderiv ℝ (e ∘ f) z =
      (mfderiv (𝓡 2) 𝓘(ℝ, Model 2) e (f z)).comp D := by
    calc
      fderiv ℝ (e ∘ f) z = mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) (e ∘ f) z := by
        apply ContinuousLinearMap.ext
        intro u
        rw [mfderiv_eq_fderiv]
        rfl
      _ = _ := mfderiv_comp z
        (mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)) hf
  have hcomp : L.comp J = D := by
    apply ContinuousLinearMap.ext
    intro u
    change L (fderiv ℝ (e ∘ f) z u) = D u
    rw [hJ]
    exact congrArg (fun H : TangentSpace (𝓡 2) (f z) →L[ℝ]
      TangentSpace (𝓡 2) (f z) => H (D u)) hleft
  let A : ContinuousAlternatingMap ℝ (Model 2) ℝ (Fin 2) :=
    (O.topForm (e.symm (e (f z)))).compContinuousLinearMap L
  have heval : orientationPullbackDensity O f z =
      A (fun i => J (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    change O.topForm (f z) (fun i => D (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      O.topForm (e.symm (e (f z)))
        (fun i => L (J (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    rw [e.left_inv hz]
    congr 1
    funext i
    exact (congrArg (fun H : Model 2 →L[ℝ] TangentSpace (𝓡 2) (f z) =>
      H (EuclideanSpace.basisFun (Fin 2) ℝ i)) hcomp).symm
  have hA : A (EuclideanSpace.basisFun (Fin 2) ℝ) =
      O.topForm (e.symm (e (f z))) (chartFrame a (e (f z))) := rfl
  rw [heval, alternating_two_form_coordinate_expansion, hA]

/-- Smoothness of the supplied orientation coefficients is enough for
continuity of the actual pullback density.  The map is fixed throughout. -/
theorem orientationPullbackDensity_continuousOn
    (O : SmoothOrientation (n := 2) M) (f : Model 2 → M)
    (U : Set (Model 2)) (hU : IsOpen U)
    (hf : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ f z) :
    ContinuousOn (orientationPullbackDensity O f) U := by
  intro x hx
  let a := f x
  let e := extChartAt (𝓡 2) a
  let q : Model 2 → Model 2 := e ∘ f
  let c : Model 2 → ℝ := fun y => O.topForm (e.symm y) (chartFrame a y)
  let det : (Model 2 →L[ℝ] Model 2) → ℝ := fun L =>
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i))
  have hq : ContDiffAt ℝ ∞ q x :=
    ((contMDiffAt_extChartAt (I := 𝓡 2) (x := a)).comp x (hf x hx)).contDiffAt
  have ht : q x ∈ e.target := e.map_source (mem_extChartAt_source (I := 𝓡 2) a)
  have hc : ContinuousAt c (q x) :=
    ((O.coefficients_smooth a).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 2) a).mem_nhds ht)).continuousAt
  have hJ : ContinuousAt (fderiv ℝ q) x :=
    (hq.fderiv_right (m := ∞) (by simp)).continuousAt
  have hcalc : ContinuousAt (fun y => c (q y) * det (fderiv ℝ q y)) x :=
    (hc.comp hq.continuousAt).mul
      (coordinate_determinant_continuous.continuousAt.comp hJ)
  have he : orientationPullbackDensity O f =ᶠ[𝓝 x]
      (fun y => c (q y) * det (fderiv ℝ q y)) := by
    filter_upwards [hU.mem_nhds hx,
      (hf x hx).continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓡 2) a)]
      with y hy hychart
    exact orientationPullbackDensity_eq_chart O f a y hychart
      ((hf y hy).mdifferentiableAt (by simp))
  exact (hcalc.congr_of_eventuallyEq he).continuousWithinAt

/-- An actual injective differential between these two-dimensional tangent
spaces transports a basis.  The supplied nonzero top form cannot vanish on it. -/
theorem orientationPullbackDensity_ne_zero
    (O : SmoothOrientation (n := 2) M) (f : Model 2 → M) (z : Model 2)
    (hf : Injective (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) f z)) :
    orientationPullbackDensity O f z ≠ 0 := by
  let D := mfderiv 𝓘(ℝ, Model 2) (𝓡 2) f z
  have hdim : Module.finrank ℝ (Model 2) =
      Module.finrank ℝ (TangentSpace (𝓡 2) (f z)) := rfl
  have hs : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := D.toLinearMap)).mp hf
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (LinearEquiv.ofBijective D.toLinearMap ⟨hf, hs⟩)
  have hnon : (O.topForm (f z)).toAlternatingMap ≠ 0 := by
    intro h
    apply O.nonvanishing (f z)
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact h
  have hb := (AlternatingMap.map_basis_ne_zero_iff B
    (O.topForm (f z)).toAlternatingMap).mpr hnon
  change O.topForm (f z) (fun i => D (EuclideanSpace.basisFun (Fin 2) ℝ i)) ≠ 0 at hb
  exact hb

end ActualTopForm

variable {K : Representative} {d : ImmersedDisk K}

theorem original_openSurfaceEnd_immersion (G : Completion.Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ (openSurfaceEnd d side) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  cases side
  · exact G.innerOpenSurfaceEnd_immersion
  · exact G.outerOpenSurfaceEnd_immersion

/-- The literal max-time expression is smooth and has injective differential
at every positive time, by the actual original open-end immersion. -/
theorem original_surfaceEndPoint_regular (G : Completion.Geometry d)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ (surfaceEndPoint (d := d) side) z ∧
      Injective (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (surfaceEndPoint (d := d) side) z) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let τ : Model 2 → Completion.PositiveTime := fun y =>
    ⟨max (y 1) (z 1 / 2), lt_of_lt_of_le (half_pos hz) (le_max_right _ _)⟩
  let q : Model 2 → Circle × Completion.PositiveTime := fun y => (Circle.exp (y 0), τ y)
  have hzhalf : z 1 / 2 < z 1 := by linarith
  have hnear : ∀ᶠ y : Model 2 in 𝓝 z, z 1 / 2 < y 1 :=
    (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mem_nhds hzhalf
  have hτeq : (Subtype.val ∘ τ) =ᶠ[𝓝 z] (fun y : Model 2 => y 1) := by
    filter_upwards [hnear] with y hy
    exact max_eq_left hy.le
  have h1 : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun y : Model 2 => y 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contMDiff.contMDiffAt
  have hτ : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞ τ z :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen τ z).mp
      (h1.congr_of_eventuallyEq hτeq)
  have h0 : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun y : Model 2 => y 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contMDiff.contMDiffAt
  have hc : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 1) ∞
      (fun y : Model 2 => Circle.exp (y 0)) z := contMDiff_circleExp.contMDiffAt.comp z h0
  have hq : ContMDiffAt 𝓘(ℝ, Model 2) Completion.surfaceEndModel ∞ q z := hc.prodMk hτ
  have hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Subtype.val : Completion.PositiveTime → ℝ) := contMDiff_subtype_val
  have htime : mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) (Subtype.val ∘ τ) z =
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := by
    rw [hτeq.mfderiv_eq, mfderiv_eq_fderiv]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).fderiv
  have htime_apply (u : Model 2) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.PositiveTime → ℝ) (τ z)
        (mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) τ z u) = u 1 := by
    rw [← mfderiv_comp_apply z (hv.mdifferentiable (by simp) (τ z))
      (hτ.mdifferentiableAt (by simp)) u, htime]
    rfl
  have hqD : mfderiv 𝓘(ℝ, Model 2) Completion.surfaceEndModel q z =
      (mfderiv 𝓘(ℝ, Model 2) (𝓡 1) (fun y : Model 2 => Circle.exp (y 0)) z).prod
        (mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) τ z) :=
    mfderiv_prodMk (hc.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp))
  have hqinj : Injective (mfderiv 𝓘(ℝ, Model 2) Completion.surfaceEndModel q z) := by
    intro u v huv
    rw [hqD] at huv
    have hu0 : circleNativeAngularForm (Circle.exp (z 0))
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 1) (fun y : Model 2 => Circle.exp (y 0)) z u) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u) 0 :=
      circleNativeAngularForm_linear_exp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) z u
    have hv0 : circleNativeAngularForm (Circle.exp (z 0))
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 1) (fun y : Model 2 => Circle.exp (y 0)) z v) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) 0 :=
      circleNativeAngularForm_linear_exp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) z v
    have hcoord0 := congrArg
      (fun w : TangentSpace Completion.surfaceEndModel (q z) =>
        circleNativeAngularForm (Circle.exp (z 0)) w.1) huv
    change circleNativeAngularForm (Circle.exp (z 0))
      (mfderiv 𝓘(ℝ, Model 2) (𝓡 1) (fun y : Model 2 => Circle.exp (y 0)) z u) =
      circleNativeAngularForm (Circle.exp (z 0))
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 1) (fun y : Model 2 => Circle.exp (y 0)) z v) at hcoord0
    rw [hu0, hv0] at hcoord0
    have hcoord1 := congrArg
      (fun w : TangentSpace Completion.surfaceEndModel (q z) =>
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.PositiveTime → ℝ) (τ z) w.2) huv
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.PositiveTime → ℝ) (τ z)
        (mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) τ z u) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.PositiveTime → ℝ) (τ z)
        (mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) τ z v) at hcoord1
    rw [htime_apply, htime_apply] at hcoord1
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hcoord0
    · exact hcoord1
  have heq : surfaceEndPoint (d := d) side =ᶠ[𝓝 z] (openSurfaceEnd d side ∘ q) := by
    filter_upwards [hnear] with y hy
    have hy0 : 0 < y 1 := lt_trans (half_pos hz) hy
    have ht : τ y = (⟨y 1, hy0⟩ : Completion.PositiveTime) :=
      Subtype.ext (max_eq_left hy.le)
    change surfaceEndPoint (d := d) side y = openSurfaceEnd d side (Circle.exp (y 0), τ y)
    rw [ht]
    cases side <;> simp only [surfaceEndPoint, openSurfaceEnd, Bool.false_eq_true, if_false,
      if_true, Completion.outerOpenSurfaceEnd, Completion.innerOpenSurfaceEnd,
      Completion.positiveTimeToEndTime, max_eq_left hy0.le]
  have ho := original_openSurfaceEnd_immersion G side
  have hf : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ (openSurfaceEnd d side ∘ q) z :=
    ho.contMDiff.contMDiffAt.comp z hq
  refine ⟨hf.congr_of_eventuallyEq heq, ?_⟩
  have hd : mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (surfaceEndPoint (d := d) side) z =
      (mfderiv Completion.surfaceEndModel (𝓡 2) (openSurfaceEnd d side) (q z)).comp
        (mfderiv 𝓘(ℝ, Model 2) Completion.surfaceEndModel q z) :=
    heq.mfderiv_eq.trans (mfderiv_comp z (ho.contMDiff.mdifferentiable (by simp) (q z))
      (hq.mdifferentiableAt (by simp)))
  rw [hd]
  exact (ho.mfderiv_injective (by simp) (q z)).comp hqinj

/-- This is precisely the scalar tested by the original endOrientationSign. -/
def actualEndOrientationDensity (G : Completion.Geometry d) (side : Bool)
    (z : Model 2) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact orientationPullbackDensity G.surfaceOrientation (surfaceEndPoint (d := d) side) z

theorem original_endOrientationSign_eq_density_if (G : Completion.Geometry d)
    (side : Bool) (z : Model 2) :
    endOrientationSign G side z = if 0 < actualEndOrientationDensity G side z then 1 else -1 := rfl

theorem actualEndOrientationDensity_continuousOn (G : Completion.Geometry d) (side : Bool) :
    ContinuousOn (actualEndOrientationDensity G side) {z : Model 2 | 0 < z 1} := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  apply orientationPullbackDensity_continuousOn G.surfaceOrientation
    (surfaceEndPoint (d := d) side)
  · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  · intro z hz
    exact (original_surfaceEndPoint_regular G side z hz).1

theorem actualEndOrientationDensity_ne_zero (G : Completion.Geometry d)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    actualEndOrientationDensity G side z ≠ 0 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact orientationPullbackDensity_ne_zero G.surfaceOrientation
    (surfaceEndPoint (d := d) side) z (original_surfaceEndPoint_regular G side z hz).2

/-- The actual original orientation factor is constant in positive time at
each fixed original longitude.  Neither of its sign values is chosen. -/
theorem original_endOrientationSign_time_eq (G : Completion.Geometry d)
    (side : Bool) (theta r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    endOrientationSign G side
        (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 + r • EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      endOrientationSign G side
        (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 + s • EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  let Z : ℝ → Model 2 := fun t =>
    theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 + t • EuclideanSpace.basisFun (Fin 2) ℝ 1
  let rho : ℝ → ℝ := actualEndOrientationDensity G side ∘ Z
  have hZ : Continuous Z := continuous_const.add (continuous_id.smul continuous_const)
  have ht (t : ℝ) : (Z t) 1 = t := by simp [Z, EuclideanSpace.basisFun_apply]
  have hmap : MapsTo Z (Ioi (0 : ℝ)) {z : Model 2 | 0 < z 1} := by
    intro t htp
    change 0 < (Z t) 1
    rw [ht]
    exact htp
  have hcont : ContinuousOn rho (Ioi (0 : ℝ)) :=
    (actualEndOrientationDensity_continuousOn G side).comp hZ.continuousOn hmap
  have hnon (t : ℝ) (htp : t ∈ Ioi (0 : ℝ)) : rho t ≠ 0 :=
    actualEndOrientationDensity_ne_zero G side (Z t) (hmap htp)
  have hpositive (a b : ℝ) (ha : a ∈ Ioi (0 : ℝ)) (hb : b ∈ Ioi (0 : ℝ))
      (hp : 0 < rho a) : 0 < rho b := by
    by_contra h
    obtain ⟨u, hu, hzero⟩ := (isPreconnected_Ioi : IsPreconnected (Ioi (0 : ℝ))).intermediate_value₂
      hb ha hcont continuousOn_const (le_of_not_gt h) hp.le
    exact hnon u hu hzero
  have hiff : 0 < rho r ↔ 0 < rho s :=
    ⟨hpositive r s hr hs, hpositive s r hs hr⟩
  rw [original_endOrientationSign_eq_density_if, original_endOrientationSign_eq_density_if]
  change (if 0 < rho r then (1 : ℝ) else -1) = (if 0 < rho s then (1 : ℝ) else -1)
  by_cases hp : 0 < rho r
  · rw [if_pos hp, if_pos (hiff.mp hp)]
  · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]

end KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity

end -- close an original EOF noncomputable section

end -- close the additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndLimit -/
section

/-!
The original preferred end limit with its actual framing-correction value.

The supplied preferred phase depends on the original longitude alone.  Its
literal rotation rate is therefore independent of time by the actual
Frechet chain rule.  The actual orientation-density result compares the
original endOrientationSign at two positive times without assigning a sign.
Together these identify the two original signed correction integrands.

The endpoint is exactly NormalEndLimitRelation S frame
  (normalFramingCorrectionTrace S frame 2).
It retains the given S, its full original GeometryConditions, both actual
ends, the original minus orientation factor and the original integration
interval.  No winding integer, all-positive-time normal isometry, framing
comparison, compact curvature integral, or Euler number is supplied.
This source and its fresh bundle/orientation dependencies are candidates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalEndLimit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativePreferredEndRate
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndTailTrace
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndOrientationDensity

variable {K : Representative} {d : ImmersedDisk K}

/-- The first column of the same original preferred rotation, as a function
of its actual longitude.  This is a phase function, not an end chart. -/
def originalPreferredFirstColumn (frame : PreferredFraming.Output K)
    (side : Bool) (theta : ℝ) : Model 2 :=
  preferredEndNormalRotation frame side
    (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0)
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)

theorem original_preferredFirstColumn_eq_longitude
    (frame : PreferredFraming.Output K) (side : Bool) (z : Model 2) :
    preferredEndNormalRotation frame side z (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      originalPreferredFirstColumn frame side (z 0) := by
  cases side <;> simp [originalPreferredFirstColumn, preferredEndNormalRotation,
    EuclideanSpace.basisFun_apply]

theorem originalPreferredFirstColumn_contDiff
    (frame : PreferredFraming.Output K) (side : Bool) :
    ContDiff ℝ ∞ (originalPreferredFirstColumn frame side) := by
  have he : ContDiff ℝ ∞ (fun theta : ℝ =>
      theta • EuclideanSpace.basisFun (Fin 2) ℝ 0) :=
    contDiff_id.smul contDiff_const
  have hc : ContDiff ℝ ∞ (fun theta : ℝ =>
      preferredRotationCLM frame side
        (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)) :=
    ((ContinuousLinearMap.apply ℝ (Model 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).contDiff.comp
        (preferredRotationCLM_smooth frame side)).comp he
  change ContDiff ℝ ∞ (fun theta : ℝ =>
    preferredEndNormalRotation frame side
      (theta • EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0))
  simpa only [preferredRotationCLM_apply] using hc

/-- The actual original rate, including its actual derivative, depends only
on longitude.  This statement uses no completed metric or frame comparison. -/
theorem original_preferredNormalRotationRate_same_longitude
    (frame : PreferredFraming.Output K) (side : Bool) (z w : Model 2)
    (hz : z 0 = w 0) :
    preferredNormalRotationRate frame side z = preferredNormalRotationRate frame side w := by
  let c : ℝ → Model 2 := originalPreferredFirstColumn frame side
  let p : Model 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let W : Model 2 → Model 2 := fun y =>
    preferredEndNormalRotation frame side y (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hW : W = c ∘ p := by
    funext y
    exact original_preferredFirstColumn_eq_longitude frame side y
  have hc : Differentiable ℝ c :=
    (originalPreferredFirstColumn_contDiff frame side).differentiable (by simp)
  have hd (y : Model 2) : fderiv ℝ W y = (fderiv ℝ c (p y)).comp p := by
    rw [hW]
    exact ((hc (p y)).hasFDerivAt.comp y p.hasFDerivAt).fderiv
  have hp : p z = p w := hz
  change inner ℝ (normalQuarterTurn (W z))
      (fderiv ℝ W z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
    inner ℝ (normalQuarterTurn (W w))
      (fderiv ℝ W w (EuclideanSpace.basisFun (Fin 2) ℝ 0))
  rw [hd z, hd w, congrFun hW z, congrFun hW w]
  simp only [Function.comp_def, hp]

universe u
variable {nu : ℕ} {omega : ℝ}

/-- Pointwise equality of the actual two signed integrands gives equality
of the literal correction traces at positive times.  Neither sign is chosen. -/
theorem original_normalFramingCorrectionTrace_time_eq
    (S : ASDSetup.Raw.{u} d nu omega) (frame : PreferredFraming.Output K)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    normalFramingCorrectionTrace S frame r = normalFramingCorrectionTrace S frame s := by
  unfold normalFramingCorrectionTrace normalBoundaryTraceInFrame
  apply Finset.sum_congr rfl
  intro side _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun theta => by
    let zr := theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      r • EuclideanSpace.basisFun (Fin 2) ℝ 1
    let zs := theta • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      s • EuclideanSpace.basisFun (Fin 2) ℝ 1
    change -(endOrientationSign S.completion side zr) *
        preferredNormalRotationRate frame side zr =
      -(endOrientationSign S.completion side zs) *
        preferredNormalRotationRate frame side zs
    have hsign : endOrientationSign S.completion side zr =
        endOrientationSign S.completion side zs :=
      original_endOrientationSign_time_eq S.completion side theta r s hr hs
    have hlongitude : zr 0 = zs 0 := by
      simp [zr, zs, EuclideanSpace.basisFun_apply]
    rw [hsign, original_preferredNormalRotationRate_same_longitude frame side zr zs hlongitude])

/-- The endpoint is the original limit predicate with the actual generated
phase correction evaluated at time two.  Its numerical/topological evaluation
and all compact/global geometric obligations remain separate. -/
theorem original_NormalEndLimitRelation_actual_correction
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (frame : PreferredFraming.Output K) :
    NormalEndLimitRelation S frame (normalFramingCorrectionTrace S frame 2) := by
  change Tendsto (normalBoundaryTrace S frame) atTop
    (𝓝 (normalFramingCorrectionTrace S frame 2))
  have he : (fun _ : ℝ => normalFramingCorrectionTrace S frame 2) =ᶠ[atTop]
      normalBoundaryTrace S frame := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    calc
      normalFramingCorrectionTrace S frame 2 = normalFramingCorrectionTrace S frame r :=
        (original_normalFramingCorrectionTrace_time_eq S frame r 2
          (lt_trans zero_lt_one hr) (by norm_num)).symm
      _ = normalBoundaryTrace S frame r :=
        (original_preferredBoundaryTrace_eq_correction_on_tail S hS frame r hr).symm
  exact Tendsto.congr' he tendsto_const_nhds

end KnotHolonomy.ContractRevision20261025.NativeOriginalEndLimit

end -- close an original EOF noncomputable section

end -- close the additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndLimit -/
