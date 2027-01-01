import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25DensePhysicalTripleChange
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
local instance trueTripleNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance trueTripleNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance trueTripleOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance trueTripleOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
theorem three_posting_comp (p₃ : Completion.Surface d.disk) (g₁ h₁ g₂ h₂ g₃ h₃ : Model 4 → Model 4)
    (P : PairedPosting x d S p₁ p₂ g₁ h₁) (Q : PairedPosting x d S p₂ p₃ g₂ h₂) (R : PairedPosting x d S p₁ p₃ g₃ h₃)
    (y z : Model 4) (a : g₁ y=g₃ y) (b : h₁ y=g₂ z) (c : h₂ z=h₃ y) (l : AdjointModel) :
      gaugeAlong x d S p₂ p₃ g₂ h₂ Q z (gaugeAlong x d S p₁ p₂ g₁ h₁ P y l) =
        gaugeAlong x d S p₁ p₃ g₃ h₃ R y l := by
  let u : OffAxisSource (G:=S.completion) n C₁ := ⟨g₁ y,P.o₁ y⟩
  let v : OffAxisSource (G:=S.completion) n C₂ := ⟨h₁ y,P.o₂ y⟩
  let w : OffAxisSource (G:=S.completion) n (S.atlas.charts p₃).chart := ⟨h₂ z,Q.o₂ z⟩
  have ev : v=⟨g₂ z,Q.o₁ z⟩ := Subtype.ext b
  have eu : u=⟨g₃ y,R.o₁ y⟩ := Subtype.ext a
  have ew : w=⟨h₃ y,R.o₂ y⟩ := Subtype.ext c
  have e₁ : coverPoint n C₁ u=coverPoint n C₂ v := P.eq y
  have e₂ : coverPoint n C₂ v=coverPoint n (S.atlas.charts p₃).chart w :=
    (congrArg (coverPoint n C₂) ev).trans (Q.eq z)
  have ab := congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => E l) (nativePhysicalChange_cocycle x d S p₁ p₂ p₃ u v w e₁ e₂)
  change nativePhysicalChange x d S p₂ p₃ _ _ (Q.eq z) (nativePhysicalChange x d S p₁ p₂ u v e₁ l) = nativePhysicalChange x d S p₁ p₃ _ _ (R.eq y) l
  convert ab using 1
  · change _ = nativePhysicalChange x d S p₂ p₃ v w e₂ _
    congr 2 <;> first | exact ev.symm | exact eu.symm | exact ew.symm
  · change _ = nativePhysicalChange x d S p₁ p₃ u w _ _
    congr 2 <;> first | exact ev.symm | exact eu.symm | exact ew.symm
#print axioms three_posting_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
