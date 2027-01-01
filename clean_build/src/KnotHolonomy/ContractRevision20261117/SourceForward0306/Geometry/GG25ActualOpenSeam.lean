import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeLengthAvoidance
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
theorem boxFits_mono {a : axisPlane} {t s : ℝ} (le : t≤s) {y : Model 4} (h : boxFits a t y) :
    boxFits a s y := ⟨lt_of_lt_of_le h.1 le,lt_of_lt_of_le h.2 le⟩
theorem boxFits_post {a : axisPlane} {r : ℝ} (q : axisBox a r) : boxFits a r (boxPost q) := by
  unfold boxFits boxPost
  rw [boxSplit_join]; exact ⟨q.1.property,q.2.property⟩
theorem boxRestrict_post {a : axisPlane} {r : ℝ} (q : axisBox a r) (h : boxFits a r (boxPost q)) :
    boxRestrict (boxPost q) h=q := boxPost_injective (boxPost_restrict _ _)

theorem exists_actualOpenSeam (hn : 0<n) (a b : axisPlane)
    (ha : a.val∈actualStrictTail S p₁) (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) :
    ∃ r s : ℝ, ∃ (f : C(axisBox a r,Model 4)) (g : C(axisBox b s,Model 4)),
    ∃ U V : Set (Model 4), IsOpen U ∧ IsOpen V ∧ a.val∈U ∧ b.val∈V ∧
      U⊆{y | boxFits a r y} ∧ V⊆{y | boxFits b s y} ∧
      axisBoxPosting x d S p₁ p₂ f ∧ axisBoxPosting x d S p₂ p₁ g ∧
      MapsTo (boxTotal f) U V ∧ MapsTo (boxTotal g) V U ∧
      LeftInvOn (boxTotal g) (boxTotal f) U ∧ LeftInvOn (boxTotal f) (boxTotal g) V := by
  obtain ⟨r,s,hr,hs,f,g,fc,gc,hf,hg,fits,left,t,ht,le,back,right⟩ := exists_actualInverseGerms x d S p₁ p₂ hn a b ha hb hq
  let V := {y | boxFits b t y}
  let U := {y | boxFits a r y} ∩ (boxTotal f) ⁻¹' V
  have opV : IsOpen V := boxFits_open _ _
  have opU : IsOpen U := (continuousOn_of_forall_continuousAt (fun y hy=>boxTotal_contAt f y hy)).isOpen_inter_preimage (boxFits_open _ _) opV
  have bV : b.val∈V := boxFits_center _ ht
  have aU : a.val∈U := by
    have ax := boxFits_center a hr
    refine ⟨ax,?_⟩
    change boxTotal f a.val∈V
    rw [boxTotal_on _ _ ax]
    have ep : boxRestrict a.val ax=boxCenter a hr :=
      boxPost_injective ((boxPost_restrict _ _).trans (boxPost_center _ _).symm)
    rwa [ep,fc]
  have hright (y : Model 4) (hy : y∈V) :
      boxFits a r (boxTotal g y) ∧ boxTotal f (boxTotal g y)=y := by
    let q := boxRestrict y hy
    have H := boxFits_mono le hy
    have eq : boxRestrict y H=boxIncl le q := by
      apply boxPost_injective
      exact (boxPost_restrict _ _).trans (boxPost_restrict y hy).symm
    rw [boxTotal_on g y H,eq]
    exact ⟨back q,(boxTotal_on _ _ (back q)).trans ((right q).trans (boxPost_restrict y hy))⟩
  refine ⟨r,s,f,g,U,V,opU,opV,aU,bV,fun _ h=>h.1,fun _ h=>boxFits_mono le h,hf,hg,fun _ h=>h.2,
    fun y hy=>⟨(hright y hy).1,show boxTotal f (boxTotal g y)∈V from by rw [(hright y hy).2]; exact hy⟩,?_,fun y hy=>(hright y hy).2⟩
  intro y hy
  let q := boxRestrict y hy.1
  rw [boxTotal_on f y hy.1,boxTotal_on g _ (fits q)]
  exact (left q).trans (boxPost_restrict _ _)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualOpenSeam
