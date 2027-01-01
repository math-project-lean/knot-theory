import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OffAxisFibre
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
open GG26CanonicalFibre
open GG16 GG26CanonicalFibre GG21AdjointConjugation
theorem sameFibreIso_bracket {q q' : Complement S.completion} (e : q=q')
    (a b : Fiber S.bundle q) :
    sameFibreIso x d S e (originalFibreBracket a b) =
      originalFibreBracket (sameFibreIso x d S e a) (sameFibreIso x d S e b) := by
  subst q'; rfl
theorem nativePhysicalChange_bracket (z : OffAxisSource (G:=S.completion) n C₁)
    (w : OffAxisSource (G:=S.completion) n C₂) (e : coverPoint n C₁ z=coverPoint n C₂ w)
    (v l : AdjointModel) :
    nativePhysicalChange x d S p₁ p₂ z w e (actualModelBracket v l) =
      actualModelBracket (nativePhysicalChange x d S p₁ p₂ z w e v)
        (nativePhysicalChange x d S p₁ p₂ z w e l) := by
  obtain ⟨v,rfl⟩ := ((S.atlas.charts p₁).fiberIsometry z).surjective v
  obtain ⟨l,rfl⟩ := ((S.atlas.charts p₁).fiberIsometry z).surjective l
  rw [←originalChart_bracket S p₁ z]
  simp only [nativePhysicalChange_apply]
  rw [sameFibreIso_bracket,originalChart_bracket]
theorem nativePhysicalChange_volume (z : OffAxisSource (G:=S.completion) n C₁)
    (w : OffAxisSource (G:=S.completion) n C₂) (e : coverPoint n C₁ z=coverPoint n C₂ w)
    (v l u : AdjointModel) :
    (1/2:ℝ)*inner ℝ (actualModelBracket (nativePhysicalChange x d S p₁ p₂ z w e v)
        (nativePhysicalChange x d S p₁ p₂ z w e l)) (nativePhysicalChange x d S p₁ p₂ z w e u) =
      (1/2:ℝ)*inner ℝ (actualModelBracket v l) u := by
  rw [←nativePhysicalChange_bracket,(nativePhysicalChange x d S p₁ p₂ z w e).inner_map_map]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.nativePhysicalChange_volume
