import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FixedEndsAvoidAxis
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
def nativePathLength (p : Completion.Surface d.disk) (γ : ℝ → Model 4) : ℝ :=
  ∫ t in (0:ℝ)..1,Real.sqrt (m(p) (γ t) (deriv γ t) (deriv γ t))
theorem wiggle_deriv (γ : ℝ → Model 4) (hc : ContDiff ℝ 1 γ) (w : E2) (t : ℝ) :
    deriv (wiggle γ w) t=deriv γ t + (1-2*t) • normalInclusion w := by
  have h := ((hasDerivAt_id t).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)))
  have e := ((hc.differentiable (by simp) t).hasDerivAt.add (h.smul_const (normalInclusion w))).deriv
  change deriv (wiggle γ w) t = deriv γ t + (1*(1-t)+t*(0-1)) • normalInclusion w at e
  rw [e]; congr 2 <;> ring
theorem nativeLength_wiggle_continuous (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (γ : ℝ → Model 4) (hc : ContDiff ℝ 1 γ) : Continuous (fun w =>nativePathLength x d S p (wiggle γ w)) := by
  have cm := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).continuous
  have cγ := hc.continuous
  have cv := hc.continuous_deriv (by simp)
  let Z (q : E2 × ℝ) := wiggle γ q.1 q.2
  let V (q : E2 × ℝ) := deriv γ q.2 + (1-2*q.2) • normalInclusion q.1
  have cZ : Continuous Z := by dsimp [Z,wiggle]; fun_prop
  have cV : Continuous V := by dsimp [V]; fun_prop
  have cmV : Continuous (fun q=>Real.sqrt (m(p) (Z q) (V q) (V q))) :=
    Real.continuous_sqrt.comp (((cm.comp cZ).clm_apply cV).clm_apply cV)
  unfold nativePathLength
  simp only [wiggle_deriv γ hc]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cmV continuous_const

theorem nativeLength_puncture_approx (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    {U : Set (Model 4)} (hU : IsOpen U) (γ : ℝ → Model 4) (hc : ContDiff ℝ 1 γ)
    (hγ : MapsTo γ (Icc 0 1) U) (h0 : normalProjection (γ 0) ≠ 0) (h1 : normalProjection (γ 1) ≠ 0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ → Model 4, ContDiff ℝ 1 δ ∧ δ 0=γ 0 ∧ δ 1=γ 1 ∧
      MapsTo δ (Icc 0 1) (U ∩ {z | normalProjection z ≠ 0}) ∧
      |nativePathLength x d S p δ-nativePathLength x d S p γ|<ε := by
  let L := fun w=>nativePathLength x d S p (wiggle γ w)
  have eq0 : wiggle γ 0 = γ := funext (fun t=>by simp [wiggle])
  have diff : ∀ᶠ w in 𝓝 (0:E2), |L w-nativePathLength x d S p γ|<ε := by
    have cL := (nativeLength_wiggle_continuous x d S hS p γ hc).continuousAt (x:=(0:E2))
    have HH := (cL.sub (continuousAt_const (y:=nativePathLength x d S p γ))).abs
    exact HH.eventually (Iio_mem_nhds (by simp [eq0,hε]))
  have e := (wiggle_inside_open hU γ hc.continuous hγ).and diff
  obtain ⟨W,hW,wOpen,w0⟩ := mem_nhds_iff.mp e
  obtain ⟨w,avoid,hw⟩ := (dense_axisAvoiding_wiggle γ hc h0 h1).exists_mem_open wOpen ⟨0,w0⟩
  have he := hW hw
  refine ⟨wiggle γ w,?_,(wiggle_ends γ w).1,(wiggle_ends γ w).2,?_,he.2⟩
  · unfold wiggle; fun_prop
  · exact fun t ht => ⟨he.1 ht,avoid t ht⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.nativeLength_puncture_approx
