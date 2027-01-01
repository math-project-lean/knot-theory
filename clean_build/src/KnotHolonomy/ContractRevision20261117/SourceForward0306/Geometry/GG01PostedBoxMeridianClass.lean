import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualMeridianCharacterReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualMeridianSlice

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
def nativeBoxCircle {a : axisPlane} {R : ℝ} (B : C(Circle,Metric.ball a R)) (f : C(Circle,NativePuncturedBall R)) :
    C(Circle,punctBox (a:=a) (R:=R)) :=
  B.prodMk ⟨fun z=>⟨(f z).val,(f z).property.2,(f z).property.1⟩,
    (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
def centerNative {a : axisPlane} {R : ℝ} (hR : 0<R) : C(NativePuncturedBall R,punctBox (a:=a) (R:=R)) :=
  (ContinuousMap.const _ ⟨a,Metric.mem_ball_self hR⟩).prodMk ⟨fun z=>⟨z.val,z.property.2,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩
theorem literalBoxCircleFlatten {a : axisPlane} {R : ℝ} (hR : 0<R) (B : C(Circle,Metric.ball a R))
    (f : C(Circle,NativePuncturedBall R)) :
    (nativeBoxCircle B f).Homotopic ((centerNative (a:=a) hR).comp f) := by
  let b : Metric.ball a R := ⟨a,Metric.mem_ball_self hR⟩
  let bt (v : unitInterval × Circle) : Metric.ball a R := ⟨(1-(v.1:ℝ)) • (B v.2).val + (v.1:ℝ) • b.val,
    (convex_ball a R) (B v.2).property b.property (sub_nonneg.mpr v.1.property.2) v.1.property.1 (by ring)⟩
  have cb : Continuous bt := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp (B.continuous.comp continuous_snd))).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _
  refine ⟨{toFun:= fun v=>(bt v,(nativeBoxCircle B f v.2).2), continuous_toFun:=cb.prodMk (continuous_snd.comp ((nativeBoxCircle B f).continuous.comp continuous_snd)),
           map_zero_left:=?_,map_one_left:=?_}⟩
  · intro v; refine Prod.ext ?_ rfl; apply Subtype.ext; simp [bt,nativeBoxCircle]
  · intro v; refine Prod.ext ?_ rfl; apply Subtype.ext; simp [bt,b,centerNative]
include hS hPositive in
theorem literalPostedBoxMeridianClass (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d.disk) true z 0∈(C).chart.target) (a : axisPlane) (R : ℝ) (hR : 0<R) :
    let F := actualMeridianSlice x d n S p true z
    ∃ ε>0,∀ r (hr : 0<r),r<ε →
    ∃ hc : Continuous (fun v : Circle=>nativeComplexMap F (circleVector r v)),
    ∃ hrR : r<R, ∃ hs : ∀ v : Circle, ‖nativeComplexMap F (circleVector r v)‖<R ∧ nativeComplexMap F (circleVector r v)≠0,
    ∀ B : C(Circle,Metric.ball a R),
    integralSingularHomologyMap 1 (nativeBoxCircle B ((ballToNative R).comp (ballMap R _ hc hs))) positiveCircleClass =
    integralSingularHomologyMap 1 (((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  let F := actualMeridianSlice x d n S p true z
  let N := endNormalTransitionInFrame S.completion C (originalEndTube (d:=d.disk)) true z
  obtain ⟨hd,hi,h0,T,hT,ct⟩ := actualMeridianSlice_differential x d n S p true z hz hp
  let A : Model 2 ≃L[ℝ] Model 2 := ContinuousLinearEquiv.ofBijective N (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have pa : 0<nativeDet A := by rw [nativeDet_ordered_basis]; exact actualPostedOutgoingNormal_positive x d n S hS hPositive p z hz hp
  obtain ⟨ε,hε,hall⟩ := exists_native_bounded_tube_class F h0 A hd pa R hR
  refine ⟨min ε T,lt_min hε hT,?_⟩
  intro r hr he
  let hc := native_restricted_circle_continuous F T ct r hr (he.trans_le (min_le_right _ _))
  obtain ⟨hrR,hs,eq⟩ := hall r hr (he.trans_le (min_le_left _ _)) hc
  refine ⟨hc,hrR,hs,?_⟩
  intro B
  have flat := congrArg (fun L=>L positiveCircleClass) (integralSingularHomologyMap_homotopic 1 (literalBoxCircleFlatten hR B ((ballToNative R).comp (ballMap R _ hc hs))))
  exact flat.trans (eq _ (centerNative (a:=a) hR))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.literalPostedBoxMeridianClass
