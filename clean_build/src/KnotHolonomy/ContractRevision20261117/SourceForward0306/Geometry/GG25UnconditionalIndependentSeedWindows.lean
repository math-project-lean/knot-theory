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
local instance indepBothActualGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance indepBothActualGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance indepBothActualGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance indepBothActualGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
include hPositive D20 in
theorem actual_independent_seeds_on_two_charts [NeZero n] (b : axisPlane) (ha : a.val∈actualStrictTail S p₁)
    (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) (he : F₁ a.val∈actualEndOpen S.completion true) :
    ∃ (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a) (r : ℝ)
      (A : OriginalColumnSeed x d S hS hAb p₁) (B : OriginalColumnSeed x d S hS hAb p₂) (k : ℕ),
      MatchesOriginalAtSeed x d S hS hAb anchor A ∧ MatchesOriginalAtSeed x d S hS hAb anchor B ∧ 0<r ∧ A.c=a.val ∧ B.c=b.val ∧ A.seed∈Metric.ball a.val r ∧ normalProjection A.seed≠0 ∧
      boxTotal P.base A.seed=B.seed ∧ k<n ∧
      (actualOutgoingPositiveDeck x d S.completion n)^[k] (seedLift x d S hS hAb A)=seedLift x d S hS hAb B ∧
      ∃ L R : ℝ, 0<L ∧ 0<R ∧
        ∀ (s : Model 4) (hs : s∈Metric.ball A.seed L) (t : Model 4) (ht : t∈Metric.ball B.seed R),
          ∃ (hc : s∈seedBox x d S hS hAb A) (hd : t∈seedBox x d S hS hAb B),
            ∀ y∈Metric.ball a.val r, ∀ l, P.J y (originalCol x d S hS hAb anchor (moveSeed x d S hS hAb A s hc) l y)=
              originalCol x d S hS hAb anchor (moveSeed x d S hS hAb B t hd) (rho S hS hAb anchor (k:ZMod n) l) (boxTotal P.base y) := by
  obtain ⟨P⟩ := actual_outgoing_window x d S p₁ p₂ hS hAb hPositive anchor D20 b ha hb hq he
  let F := boxTotal P.base
  have z := actualBox_post_at x d S p₁ p₂ P.base P.post a.val (P.fits _ P.center)
  have ab : F a.val=b.val := actualStrictTail_axis_fibre_unique x d S p₂ _ _ z.2.1 hb (z.2.2.2.mpr a.property) b.property (z.2.2.1.trans hq)
  let L := fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p₁ a.val ha)
  let R := fixedNativeBox b.val (actualFlatMetricRadius S hS hAb p₂ b.val hb)
  have al : a.val∈L := fixedNativeBox_center _ (actualFlatMetricRadius_pos S hS hAb p₁ a.val ha)
  have br : F a.val∈R := ab ▸ fixedNativeBox_center _ (actualFlatMetricRadius_pos S hS hAb p₂ b.val hb)
  have mem : P.W ∩ (L ∩ F ⁻¹' R) ∈ 𝓝 a.val := inter_mem (P.isOpen.mem_nhds P.center)
    (inter_mem ((fixedNativeBox_isOpen _ _).mem_nhds al) ((P.smooth _ P.center).continuousAt.preimage_mem_nhds ((fixedNativeBox_isOpen _ _).mem_nhds br)))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp mem
  obtain ⟨t,ht,nt⟩ := actualNormalComplement_dense.inter_open_nonempty (Metric.ball a.val r) Metric.isOpen_ball ⟨_,Metric.mem_ball_self hr⟩
  obtain ⟨tw,tl,tr⟩ := sub ht
  have eqs := P.read t tw nt
  have off₁ := P.posting.o₁ t; rw [eqs.1] at off₁
  have off₂ := P.posting.o₂ t; rw [eqs.2.1] at off₂
  have out := P.endW t tw
  have out₂ : F₂ (F t)∈actualEndOpen S.completion true := (actualBox_post_at x d S p₁ p₂ P.base P.post t (P.fits _ tw)).2.2.1 ▸ out
  let A := seeded_original_chart x d S hS hAb p₁ a.val ha t ⟨off₁,out⟩ tl
  let B := seeded_original_chart x d S hS hAb p₂ b.val hb (F t) ⟨off₂,out₂⟩ tr
  obtain ⟨k,kn,kp,kf⟩ := full_signed_frame_equality x d S p₁ p₂ hS hAb hPositive anchor D20 P A B a.val r (fun y hy => sub hy)
    ⟨off₁,out⟩ ⟨off₂,out₂⟩ ht nt rfl
  have ps := actualBox_post_at x d S p₁ p₂ P.base P.post t (P.fits _ tw)
  have la := actual_seed_global_readback x d S hS hAb hPositive anchor D20 A rfl ps.1
  have lb := actual_seed_global_readback x d S hS hAb hPositive anchor D20 B rfl ps.2.1
  have hRA : A.seed∈seedRegion x d S hS hAb A := ⟨⟨actualNativeCoordinateDomain_center x d S p₁ A.U A.z A.zin A.off A.out,A.within⟩,ps.1⟩
  have hRB : B.seed∈seedRegion x d S hS hAb B := ⟨⟨actualNativeCoordinateDomain_center x d S p₂ B.U B.z B.zin B.off B.out,B.within⟩,ps.2.1⟩
  obtain ⟨L,hL,subL⟩ := Metric.isOpen_iff.mp (seedRegion_open x d S hS hAb A).connectedComponentIn A.seed (mem_connectedComponentIn hRA)
  obtain ⟨R,hR,subR⟩ := Metric.isOpen_iff.mp (seedRegion_open x d S hS hAb B).connectedComponentIn B.seed (mem_connectedComponentIn hRB)
  refine ⟨P,r,A,B,k,la,lb,hr,rfl,rfl,ht,nt,rfl,kn,kp,L,R,hL,hR,?_⟩
  intro s hs t' ht'
  have cs : s∈seedComponent x d S hS hAb A := subL hs
  have ct : t'∈seedComponent x d S hS hAb B := subR ht'
  refine ⟨(seed_component_in x d S hS hAb A cs).1.2,(seed_component_in x d S hS hAb B ct).1.2,?_⟩
  intro y hy l
  rw [←full_frame_independent_of_seed_on_component x d S hS hAb hPositive anchor D20 A s cs y (sub hy).2.1,
    ←full_frame_independent_of_seed_on_component x d S hS hAb hPositive anchor D20 B t' ct _ (sub hy).2.2]
  exact kf y hy l
#print axioms actual_independent_seeds_on_two_charts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
