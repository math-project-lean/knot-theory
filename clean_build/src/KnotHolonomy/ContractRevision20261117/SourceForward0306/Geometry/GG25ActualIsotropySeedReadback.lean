import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25IndependentChartSeedGluing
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
local instance chartIsoSeedGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance chartIsoSeedGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance chartIsoSeedGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance chartIsoSeedGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
theorem native_deck_change_readback (i : ℤ) (z w : OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
    (rot : w.val=deckCoordinates n i z.val) (cp : coverPoint n (S.atlas.charts p).chart z=coverPoint n (S.atlas.charts p).chart w)
    (v : AdjointModel) :
    nativePhysicalChange x d S p p z w cp v=(S.atlas.charts p).isotropy i v := by
  have hf := (S.atlas.charts p).deck_fibers i z w rot cp.symm (((S.atlas.charts p).fiberIsometry z).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at hf
  change (S.atlas.charts p).fiberIsometry w (sameFibreIso x d S cp (((S.atlas.charts p).fiberIsometry z).symm v))=_
  rw [←hf]; congr 1
  have tr {q q' : ASDGeometry.Complement S.completion} (h : q=q') (T : Fiber S.bundle q) :
      sameFibreIso x d S h T=(h ▸ T) := by cases h; rfl
  exact tr cp _
include hPositive D20 in
theorem native_deck_rotated_seeds [NeZero n] (i : ℤ) (A B : OriginalColumnSeed x d S hS hAb p)
    (rot : (seedPoint x d S hS hAb B).val=deckCoordinates n i (seedPoint x d S hS hAb A).val) :
    ∃ k : ℕ,k<n ∧ (actualOutgoingPositiveDeck x d S.completion n)^[k] (seedLift x d S hS hAb A)=seedLift x d S hS hAb B ∧
      ∀ l, (S.atlas.charts p).isotropy i (originalCol x d S hS hAb anchor A l A.seed)=
        originalCol x d S hS hAb anchor B (rho S hS hAb anchor (k:ZMod n) l) B.seed := by
  let z := seedPoint x d S hS hAb A
  let w := seedPoint x d S hS hAb B
  have cp : coverPoint n (S.atlas.charts p).chart z=coverPoint n (S.atlas.charts p).chart w := by
    apply Subtype.ext; change uniformizingMap S.completion n (S.atlas.charts p).chart z.val = uniformizingMap S.completion n (S.atlas.charts p).chart w.val
    rw [show w.val=deckCoordinates n i z.val from rot,(S.atlas.charts p).deck_base i z.val z.property.1]
  obtain ⟨k,kn,kp⟩ := actualOutgoingSheet_orbit_positive x d n S.completion (seedLift x d S hS hAb A) (seedLift x d S hS hAb B) (Subtype.ext cp)
  refine ⟨k,kn,kp,?_⟩; intro l
  have ph := actualFrame_iterate_signedForward x d S hS hAb hPositive anchor D20 k (seedLift x d S hS hAb A) l
  rw [kp] at ph
  rw [←native_deck_change_readback x d S i z w rot cp]
  apply change_of_heq
  simp only [original_seed_column_physical,LinearIsometryEquiv.symm_apply_apply,z,w]
  exact ph.symm
#print axioms native_deck_rotated_seeds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
