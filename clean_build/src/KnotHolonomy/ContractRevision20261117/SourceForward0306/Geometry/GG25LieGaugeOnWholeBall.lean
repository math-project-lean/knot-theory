import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25UniquePhysicalAxisOperator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalBracketGauge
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
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)




open GG21AdjointConjugation
local instance newLieFrameNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance newLieFrameNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
open GG16
def axialLieIso (T : ActualModelEnd) (h : ∀ v, ‖T v‖=‖v‖) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  let f : AdjointModel →ₗᵢ[ℝ] AdjointModel := ⟨T.toLinearMap,h⟩
  LinearIsometryEquiv.ofSurjective f (LinearMap.injective_iff_surjective.mp f.injective)

theorem axialGauge_bracket (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v)
    (c : Model 4) (R : ℝ) (A : C(Model 4,ActualModelEnd))
    (reg : ∀ t∈Metric.ball c R, normalProjection t ≠ 0 → ∀ l, A t l = gaugeAlong x d S p₁ p₂ u v dat t l)
    {t : Model 4} (ht : t ∈ Metric.ball c R) (i j : AdjointModel) :
    A t (actualModelBracket i j) = actualModelBracket (A t i) (A t j) := by
  let Q : AdjointModel →ₗ[ℝ] (SU2Model →L[ℂ] SU2Model) :=
    { toFun := AdjointFiber.toEnd SU2Model
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have cq (l : AdjointModel) : Continuous (fun z => Q (A z l)) :=
    Q.continuous_of_finiteDimensional.comp (A.continuous.clm_apply continuous_const)
  let T := Metric.ball c R ∩ {z : Model 4 | normalProjection z ≠ 0}
  have eq : EqOn (fun z => Q (A z (actualModelBracket i j)))
      (fun z => (Q (A z i)).comp (Q (A z j)) - (Q (A z j)).comp (Q (A z i))) T := by
    intro z hz
    change Q (A z (actualModelBracket i j)) = Q (actualModelBracket (A z i) (A z j))
    simp only [reg z hz.1 hz.2]
    exact congrArg Q (nativePhysicalChange_bracket x d S p₁ p₂ _ _ (dat.eq z) i j)
  apply Subtype.ext
  exact eq.closure (cq _) (((cq i).clm_comp (cq j)).sub ((cq j).clm_comp (cq i)))
    (actualNormalComplement_dense.open_subset_closure_inter Metric.isOpen_ball ht)
#print axioms axialGauge_bracket
#print axioms axialLieIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
