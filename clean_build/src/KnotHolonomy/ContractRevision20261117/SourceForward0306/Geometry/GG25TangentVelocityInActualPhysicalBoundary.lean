import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalCartanSpatialFibreReadbackOnly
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
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance actualVelocityTestGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualVelocityTestGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance actualVelocityTestGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualVelocityTestGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient

open GG21NativeTransportCoefficient GG21PhysicalODEReadback GG21ConjugationFunctor GG21DiagonalAdjoint
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
theorem any_physical_boundary_tangent_has_test_curve (y : KnotHolonomy.Family.KnotComplement.Complement d.representative)
    (w : TangentSpace (𝓡 3) y) :
    ∃ γ : ℝ→KnotHolonomy.Family.KnotComplement.Complement d.representative, γ 0=y ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ 0 ∧
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) γ 0 1 : Model 3)=w := by
  let c := chartAt (Model 3) y
  let z := c y
  have hz : z∈c.target := c.map_source (mem_chart_source _ _)
  have centre : c.symm z=y := c.left_inv (mem_chart_source _ _)
  have hz' : z∈(extChartAt (𝓡 3) y).target := by simpa [c,z,extChartAt] using hz
  have inv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I:=𝓡 3) (x:=y) hz'
  change mfderivWithin (𝓡 3) (𝓡 3) c.symm (range (𝓡 3)) z ∘SL mfderiv (𝓡 3) (𝓡 3) c (c.symm z)=ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) (c.symm z)) at inv
  rw [show range (𝓡 3)=univ by simp,mfderivWithin_univ,centre] at inv
  let v : Model 3 := (NormedSpace.fromTangentSpace (𝕜:=ℝ) (c y)) (mfderiv (𝓡 3) (𝓡 3) c y w)
  let line : ℝ→Model 3 := fun t=>z+(t • v : Model 3)
  have lin0 : line 0=z := by simp [line]
  have dh : HasDerivAt line v 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const (v : Model 3)).const_add z
  have sm : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞ line 0 := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt
  have cg := (contMDiffOn_chart_symm (I:=𝓡 3) (n:=∞) (x:=y)).contMDiffAt (c.open_target.mem_nhds (lin0 ▸ hz))
  refine ⟨c.symm ∘ line,(congrArg c.symm lin0).trans centre,cg.comp 0 sm,?_⟩
  rw [mfderiv_comp _ (cg.mdifferentiableAt (by simp)) dh.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,dh.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  change mfderiv (𝓡 3) (𝓡 3) c.symm (line 0) ((1:ℝ) • v) = w
  rw [one_smul,lin0]
  exact congrArg (fun L : Model 3 →L[ℝ] Model 3=>L w) inv
#print axioms any_physical_boundary_tangent_has_test_curve
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
