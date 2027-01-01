import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AllEndpointTransport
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
def nativePieceDistance (p : Completion.Surface d.disk) (U : Set (Model 4)) (z y : Model 4) : ENNReal :=
  sSup (ENNReal.ofReal '' lowerBounds {l | PieceCost x d S p U z y l})
private theorem transport_pieces {a : axisPlane} {r : ℝ} (hS : S.GeometryConditions)
    (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
    {U V : Set (Model 4)} (ou : IsOpen U) (ov : IsOpen V) (fit : U ⊆ {y | boxFits a r y})
    (maps : MapsTo (boxTotal f) U V) {z y : Model 4} {l : ℝ}
    (P : PieceCost x d S p₁ U z y l) (ε : ℝ) (hε : 0<ε) :
    ∃ L, PieceCost x d S p₂ V (boxTotal f z) (boxTotal f y) L ∧ L < l+ε := by
  induction P generalizing ε with
  | arc h => exact transport_actual_arc_all_ends x d S p₁ p₂ hS f post ou ov fit maps h ε hε
  | join h j ih ij =>
    obtain ⟨L,hL,ll⟩ := ih (ε/2) (half_pos hε)
    obtain ⟨K,hK,kk⟩ := ij (ε/2) (half_pos hε)
    exact ⟨_, hL.join hK,by linarith⟩
private theorem pieceLower {a : axisPlane} {r : ℝ} (hS : S.GeometryConditions)
    (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
    {U V : Set (Model 4)} (ou : IsOpen U) (ov : IsOpen V) (fit : U ⊆ {y | boxFits a r y})
    (maps : MapsTo (boxTotal f) U V) (z y : Model 4) :
    lowerBounds {l | PieceCost x d S p₂ V (boxTotal f z) (boxTotal f y) l} ⊆
      lowerBounds {l | PieceCost x d S p₁ U z y l} := by
  intro b hb l h
  by_contra! e
  obtain ⟨L,hL,lt⟩ := transport_pieces x d S p₁ p₂ hS f post ou ov fit maps h (b-l) (sub_pos.mpr e)
  have lb := hb hL
  linarith

theorem exists_actualAllPointDistance (hS : S.GeometryConditions) (a b : axisPlane)
    (ha : a.val∈actualStrictTail S p₁) (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) :
    ∃ r s : ℝ, ∃ (f : C(axisBox a r,Model 4)) (g : C(axisBox b s,Model 4)),
    ∃ U V : Set (Model 4), IsOpen U ∧ IsOpen V ∧ a.val∈U ∧ b.val∈V ∧
      U⊆{y | boxFits a r y} ∧ V⊆{y | boxFits b s y} ∧
      axisBoxPosting x d S p₁ p₂ f ∧ axisBoxPosting x d S p₂ p₁ g ∧
      MapsTo (boxTotal f) U V ∧ MapsTo (boxTotal g) V U ∧
      LeftInvOn (boxTotal g) (boxTotal f) U ∧ LeftInvOn (boxTotal f) (boxTotal g) V ∧
      ∀ z∈U,∀ z'∈U, nativePieceDistance x d S p₂ V (boxTotal f z) (boxTotal f z') =
          nativePieceDistance x d S p₁ U z z' := by
  obtain ⟨r,s,f,g,U,V,ou,ov,au,bv,fu,fv,pf,pg,mf,mg,lt,rt⟩ :=
    exists_actualOpenSeam x d S p₁ p₂ hS.metric.1 a b ha hb hq
  refine ⟨r,s,f,g,U,V,ou,ov,au,bv,fu,fv,pf,pg,mf,mg,lt,rt,?_⟩
  intro z uz z' uz'
  have e₁ := pieceLower x d S p₁ p₂ hS f pf ou ov fu mf z z'
  have e₂ := pieceLower x d S p₂ p₁ hS g pg ov ou fv mg (boxTotal f z) (boxTotal f z')
  rw [lt uz,lt uz'] at e₂
  unfold nativePieceDistance
  rw [Set.Subset.antisymm e₁ e₂]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualAllPointDistance
