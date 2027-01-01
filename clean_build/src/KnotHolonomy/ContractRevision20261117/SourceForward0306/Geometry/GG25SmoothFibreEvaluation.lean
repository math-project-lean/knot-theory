import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SignedSeamGauge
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
theorem smoothGaugeEval_of_columns {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A B : H → W ≃ₗᵢ[ℝ] E)
    (J : H → E ≃ₗᵢ[ℝ] E) (t : H)
    (hA : ∀v,ContDiffAt ℝ ∞ (fun y=>A y v) t)
    (hB : ∀v,ContDiffAt ℝ ∞ (fun y=>B y v) t)
    (eq : ∀ᶠ y in 𝓝 t,∀ v,J y (A y v)=B y v) (w : E) :
    ContDiffAt ℝ ∞ (fun p : H × E=>J p.1 p.2) (t,w) := by
  let b := (stdOrthonormalBasis ℝ E).map (A t).symm
  have sm : ContDiffAt ℝ ∞ (fun p : H × E =>
      ∑ i,inner ℝ (A p.1 (b i)) p.2 • B p.1 (b i)) (t,w) := by
    apply ContDiffAt.sum
    intro i _
    have ca : ContDiffAt ℝ ∞ (fun p : H × E => A p.1 (b i)) (t,w) :=
      (hA (b i)).comp (f:=Prod.fst) (t,w) contDiffAt_fst
    have cb : ContDiffAt ℝ ∞ (fun p : H × E => B p.1 (b i)) (t,w) :=
      (hB (b i)).comp (f:=Prod.fst) (t,w) contDiffAt_fst
    exact (ca.inner ℝ (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : H × E → E) (t,w))).smul cb
  apply sm.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.continuousAt (x:=(t,w))).tendsto.eventually eq] with p ep
  have he :=  congrArg (J p.1) ((b.map (A p.1)).sum_repr' p.2)
  simpa only [map_sum,map_smul,OrthonormalBasis.map_apply,ep] using he.symm

variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
def actualColumnIso (p : Completion.Surface d.disk) (γ : Model 4→Model 4)
    (o : ∀ s,γ s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
    (e : ∀ s,(coverPoint n (S.atlas.charts p).chart ⟨γ s,o s⟩).val∈actualEndOpen S.completion true)
    (t y : Model 4) : V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  (actualCanonicalPhysicalFrame x d S hS hAb anchor
    (actualNativeParameterLift x d S p γ o e (actualNativeSpatialBranch x d S p γ o e t)
      (actualNativeSpatialBranch_projection x d S p γ o e t) y)).trans ((S.atlas.charts p).fiberIsometry ⟨γ y,o y⟩)
variable (g₁ g₂ : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ g₁ g₂)
include hS hAb hPositive anchor D20 in
theorem actualOutgoing_gauge_jointSmooth (t : Model 4) (w : AdjointModel)
    (c₁ : ContDiffAt ℝ ∞ g₁ t) (c₂ : ContDiffAt ℝ ∞ g₂ t) :
    ContDiffAt ℝ ∞ (fun q : Model 4 × AdjointModel=>
      nativePhysicalChange x d S p₁ p₂ ⟨g₁ q.1,dat.o₁ q.1⟩ ⟨g₂ q.1,dat.o₂ q.1⟩ (dat.eq q.1) q.2) (t,w) := by
  refine smoothGaugeEval_of_columns
    (actualColumnIso x d S hS hAb anchor p₁ g₁ dat.o₁ dat.e₁ t)
    (actualColumnIso x d S hS hAb anchor p₂ g₂ dat.o₂ dat.e₂ t) (fun y=>nativePhysicalChange x d S p₁ p₂ ⟨g₁ y,dat.o₁ y⟩ ⟨g₂ y,dat.o₂ y⟩ (dat.eq y)) t ?_ ?_ ?_ w
  · intro v; exact actualLocalCanonicalNativeColumn_smoothAt x d S hS hAb hPositive anchor D20 p₁ g₁ dat.o₁ dat.e₁ t v c₁
  · intro v; exact actualLocalCanonicalNativeColumn_smoothAt x d S hS hAb hPositive anchor D20 p₂ g₂ dat.o₂ dat.e₂ t v c₂
  · exact Filter.Eventually.of_forall (fun y v=>actualOutgoing_sameSeed x d S p₁ p₂ g₁ g₂ hS hAb anchor dat t y v)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualOutgoing_gauge_jointSmooth
