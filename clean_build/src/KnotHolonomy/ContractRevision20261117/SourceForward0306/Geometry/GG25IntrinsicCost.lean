import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualOpenSeam
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25MapPuncturedPath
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
def nativePathCosts (p : Completion.Surface d.disk) (U : Set (Model 4)) (z z' : Model 4) : Set ℝ :=
  {l | ∃ γ : ℝ → Model 4, ContDiff ℝ 1 γ ∧ γ 0=z ∧ γ 1=z' ∧
    MapsTo γ (Icc 0 1) U ∧ nativePathLength x d S p γ=l}
def nativeInnerDistance (p : Completion.Surface d.disk) (U : Set (Model 4)) (z z' : Model 4) : ENNReal :=
  sSup (ENNReal.ofReal '' lowerBounds (nativePathCosts x d S p U z z'))
private theorem transport_lower {a : axisPlane} {r : ℝ} (hS : S.GeometryConditions)
    (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
    {U V : Set (Model 4)} (hU : IsOpen U) (hfit : U⊆{y | boxFits a r y})
    (hmap : MapsTo (boxTotal f) U V) {z z' : Model 4} (nz : normalProjection z≠0)
    (nz' : normalProjection z'≠0) :
    lowerBounds (nativePathCosts x d S p₂ V (boxTotal f z) (boxTotal f z')) ⊆
      lowerBounds (nativePathCosts x d S p₁ U z z') := by
  intro b hb l hl
  obtain ⟨γ,hc,h0,h1,hγ,rfl⟩ := hl
  by_contra! e
  let ε := b-nativePathLength x d S p₁ γ
  have hε : 0<ε := sub_pos.mpr e
  obtain ⟨δ,cδ,e₀,e₁,hδ,len⟩ := nativeLength_puncture_approx x d S hS p₁ hU γ hc hγ
    (h0 ▸ nz) (h1 ▸ nz') hε
  obtain ⟨η,cη,hη,lenη⟩ := mapPuncturedPath x d S p₁ p₂ hS f post δ cδ
    (fun t ht=>⟨hfit (hδ ht).1,(hδ ht).2⟩)
  have hi : nativePathLength x d S p₂ η ∈ nativePathCosts x d S p₂ V (boxTotal f z) (boxTotal f z') := by
    refine ⟨η,cη,?_,?_,?_,rfl⟩
    · rw [hη 0 (by simp),e₀,h0]
    · rw [hη 1 (by simp),e₁,h1]
    · intro t ht; rw [hη t ht]; exact hmap (hδ ht).1
  have lb := hb hi
  rw [lenη] at lb
  have ha := (abs_lt.mp len).2
  dsimp [ε] at ha
  linarith

theorem exists_actualNativeInnerDistance (hS : S.GeometryConditions) (a b : axisPlane)
    (ha : a.val∈actualStrictTail S p₁) (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) :
    ∃ r s : ℝ, ∃ (f : C(axisBox a r,Model 4)) (g : C(axisBox b s,Model 4)),
    ∃ U V : Set (Model 4), IsOpen U ∧ IsOpen V ∧ a.val∈U ∧ b.val∈V ∧
      axisBoxPosting x d S p₁ p₂ f ∧ axisBoxPosting x d S p₂ p₁ g ∧
      MapsTo (boxTotal f) U V ∧ MapsTo (boxTotal g) V U ∧
      LeftInvOn (boxTotal g) (boxTotal f) U ∧ LeftInvOn (boxTotal f) (boxTotal g) V ∧
      ∀ z∈U,∀ z'∈U, normalProjection z≠0 → normalProjection z'≠0 →
        nativeInnerDistance x d S p₂ V (boxTotal f z) (boxTotal f z') =
          nativeInnerDistance x d S p₁ U z z' := by
  obtain ⟨r,s,f,g,U,V,ou,ov,au,bv,fu,fv,pf,pg,mf,mg,lt,rt⟩ :=
    exists_actualOpenSeam x d S p₁ p₂ hS.metric.1 a b ha hb hq
  refine ⟨r,s,f,g,U,V,ou,ov,au,bv,pf,pg,mf,mg,lt,rt,?_⟩
  intro z uz z' uz' nz nz'
  have NF (y) (hy : y∈U) (ny : normalProjection y ≠ 0) : normalProjection (boxTotal f y) ≠ 0 := by
    rw [boxTotal_on _ _ (fu hy)]
    exact fun eq=>ny ((pf (boxRestrict y (fu hy))).2.2.2.mp eq)
  have e₁ := transport_lower x d S p₁ p₂ hS f pf ou fu mf nz nz'
  have e₂ := transport_lower x d S p₂ p₁ hS g pg ov fv mg (NF z uz nz) (NF z' uz' nz')
  rw [lt uz,lt uz'] at e₂
  unfold nativeInnerDistance
  rw [Set.Subset.antisymm e₁ e₂]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualNativeInnerDistance
