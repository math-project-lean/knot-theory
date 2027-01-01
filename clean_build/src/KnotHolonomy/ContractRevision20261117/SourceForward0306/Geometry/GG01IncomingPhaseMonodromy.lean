import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01DiskPhaseSeparates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ExactGeometricClock

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open GG20
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Topology.CircleFundamentalGroup
open GG20
open SourceNativeProductAngleCover
open SourceNativeDiskRadial SourceNativeDiskWinding SourceNativeNormalWinding SourceNativeAngleCovering SourceCapLocalNativeLift
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Dots.Development.ReferenceConnection

open SourceNativeDiskPositiveLift SourceNativeNormalRadial SourceActualCapNativeCoverTransition
theorem loopClass_of_points {X : Type} [TopologicalSpace X] {b c : X} (P : _root_.Path b b) (Q : _root_.Path c c)
    (e : ∀ t,P t=Q t) : loopClassZ P=loopClassZ Q := by
  have eb : b=c := P.source.symm.trans ((e 0).trans Q.source)
  subst c; rw [show P=Q from Path.ext (funext e)]
theorem targetDiskClock_positive {M : ℝ} (b : puncturedNativeDisk M) :
    loopClassZ (positiveLoop.map (((ordinaryDiskPhase M).comp (nativeDiskCircleSection b)).continuous))=positiveCircleClass := by
  rw [←loopClassZ_map]
  change integralSingularHomologyMap 1 ((ordinaryDiskPhase M).comp (nativeDiskCircleSection b)) positiveCircleClass=_
  rw [integralSingularHomologyMap_comp,LinearMap.comp_apply]
  have eq : integralSingularHomologyMap 1 (nativeDiskRelativePhase b)=integralSingularHomologyMap 1 (ordinaryDiskPhase M) := by
    rw [diskRelative_absolute,integralSingularHomologyMap_comp,circleDivide_homology,LinearMap.id_comp]
  rw [←eq,←LinearMap.comp_apply,←integralSingularHomologyMap_comp,nativeDiskRelativePhase_comp_section,integralSingularHomologyMap_id]; rfl
theorem incomingSeed_of_phase {a : axisPlane} {R M : ℝ} (hn : 0<n)
    (F h : C(punctBox (a:=a) (R:=R),puncturedNativeDisk M))
    (post : ∀ q,nativeDiskCover n M (F q)=h (q.1,nativeDiskCover n R q.2))
    (v : punctBox (a:=a) (R:=R))
    (pos : loopClassZ ((ordinaryNativeTrace n hn v).map ((ordinaryDiskPhase _).comp h).continuous)=positiveCircleClass) :
    F (origPositive n v)=nativeDiskPositiveDeck n M (F v) := by
  let b := nativeDiskCover n M (F v)
  let cov := nativeDiskCover_isCoveringMap n hn M
  let e : nativeDiskCover n M ⁻¹' {b} := ⟨F v,rfl⟩
  let s : nativeDiskCover n M ⁻¹' {b} := ⟨F (origPositive n v),by
    change nativeDiskCover n M (F (origPositive n v))=nativeDiskCover n M (F v)
    rw [post,post]; exact congrArg (fun w=>h (v.1,w)) (nativeDiskPositiveDeck_cover n hn R v.2)⟩
  let t : nativeDiskCover n M ⁻¹' {b} := ⟨nativeDiskPositiveDeck n M (F v),nativeDiskPositiveDeck_cover n hn M (F v)⟩
  let S : _root_.Path e.val s.val := (nativeDiskPositiveLiftPath n v.2).map (F.continuous.comp (continuous_const.prodMk continuous_id))
  let T : _root_.Path e.val t.val := nativeDiskPositiveLiftPath n (F v)
  let proj {y : nativeDiskCover n M ⁻¹' {b}} (P : _root_.Path e.val y.val) : _root_.Path b b :=
    ⟨(nativeDiskCoverMap n M).comp P.toContinuousMap,by change nativeDiskCover n M (P 0)=b; rw [P.source],
      by change nativeDiskCover n M (P 1)=b; rw [P.target]; exact y.property⟩
  have mon {y : nativeDiskCover n M ⁻¹' {b}} (P : _root_.Path e.val y.val) : cov.monodromy ⟦proj P⟧ e=y := by
    apply cov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk P)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext; rfl
  have h1 : loopClassZ ((proj S).map (ordinaryDiskPhase M).continuous)=positiveCircleClass :=
    (loopClass_of_points _ _ (fun u=>congrArg (ordinaryDiskPhase M) (post (v.1,nativeDiskPositiveLiftPath n v.2 u)))).trans pos
  have h2 : loopClassZ ((proj T).map (ordinaryDiskPhase M).continuous)=positiveCircleClass := by
    apply Eq.trans _ (targetDiskClock_positive b)
    apply loopClass_of_points; intro u; apply congrArg (ordinaryDiskPhase M)
    exact nativeDiskPositiveLiftPath_projection n hn (F v) u
  have eq : (⟦proj S⟧ : Path.Homotopic.Quotient b b)=⟦proj T⟧ := diskPhase_based_separates _ _ (h1.trans h2.symm)
  exact congrArg Subtype.val ((mon S).symm.trans (eq ▸ mon T))

theorem incomingAll_of_phase {a : axisPlane} {R M : ℝ} (hn : 0<n)
    (F h : C(punctBox (a:=a) (R:=R),puncturedNativeDisk M))
    (post : ∀ q,nativeDiskCover n M (F q)=h (q.1,nativeDiskCover n R q.2))
    (v : punctBox (a:=a) (R:=R))
    (pos : loopClassZ ((ordinaryNativeTrace n hn v).map ((ordinaryDiskPhase _).comp h).continuous)=positiveCircleClass) :
    ∀ q,F (origPositive n q)=nativeDiskPositiveDeck n M (F q) := by
  letI : PreconnectedSpace (Metric.ball a R) := isPreconnected_iff_preconnectedSpace.mp (convex_ball a R).isPreconnected
  letI := nativeDisk_pathConnected v.2
  have cp : Continuous (origPositive n (a:=a) (R:=R)) := continuous_fst.prodMk ((nativeDiskPositiveDeck n R).continuous.comp continuous_snd)
  have ec (q : punctBox (a:=a) (R:=R)) : nativeDiskCover n M (F (origPositive n q))=
      nativeDiskCover n M (nativeDiskPositiveDeck n M (F q)) := by
    rw [nativeDiskPositiveDeck_cover n hn,post,post]
    exact congrArg (fun w=>h (q.1,w)) (nativeDiskPositiveDeck_cover n hn R q.2)
  exact congrFun ((nativeDiskCover_isCoveringMap n hn M).eq_of_comp_eq (F.continuous.comp cp)
    ((nativeDiskPositiveDeck n M).continuous.comp F.continuous) (funext ec) v (incomingSeed_of_phase n hn F h post v pos))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingSeed_of_phase
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingAll_of_phase
