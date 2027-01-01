import KnotHolonomy.ContractRevision20261109.SourceCapSignedGaussPairing001
import KnotHolonomy.ContractRevision20261109.SourceCapRawChartPair

/-! The literal ORIGINAL two positive quotient clocks, transported to
Circle × Circle. The raw cap circles give exactly the same B-minus-A
normalized map. No orientation or torus generator is chosen afresh. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCircleTorus001
open KnotHolonomy.Geometry KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Handoff20261011 TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.ContractRevision20261024.SourcePairingContract
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapCoorientation
open SourceCapInteriorMembrane SourceLoopCircle001 SourceCapAngularSphereClass
open SourceCapFiniteLocalNormal SourceCapRawOffsetRibbon SourceCapRawComparisonParameters
open SourceCapRawChartPair SourceCapSignedRawGauss001 SourceCapSignedGaussPairing001
open SourceOriginalRationalTorus001 SourceSphereMembraneCycle001

def originalClockCircle : LoopCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero

def originalTorusCircleHomeomorph : Torus ≃ₜ Circle × Circle :=
  originalClockCircle.prodCongr originalClockCircle

def originalTorusCircleMap : C(Torus,Circle × Circle) :=
  ⟨originalTorusCircleHomeomorph,originalTorusCircleHomeomorph.continuous⟩

theorem originalClockCircle_param (t : unitInterval) :
    originalClockCircle ((t:ℝ):LoopCircle)=positiveCircleParam t :=
  (positiveCircleParam_eq_homeomorph t).symm

theorem loopCircle_original_clock {X : Type*} [TopologicalSpace X]
    {p : X} (γ : Path p p) (z : LoopCircle) :
    loopCircle γ (originalClockCircle z)=closedLoopMap γ z := by
  change loopAddCircle γ (originalClockCircle.symm (originalClockCircle z))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

def originalCircleTorus2ClassQ :=
  SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalTorusCircleMap))
    rationalCoefficient 2 originalTorus2ClassQ

def circleGaussDifference (A B : C(Circle,Fin 3 → ℝ)) : C(Circle × Circle,E3) where
  toFun z:=r3ToE3 (B z.2)-r3ToE3 (A z.1)
  continuous_toFun:=(r3ToE3.continuous.comp (B.continuous.comp continuous_snd)).sub
    (r3ToE3.continuous.comp (A.continuous.comp continuous_fst))

theorem circleGaussDifference_ne_zero (A B : C(Circle,Fin 3 → ℝ))
    (h : ∀c e,A c≠B e) (z : Circle × Circle) : circleGaussDifference A B z≠0 := by
  intro hz
  exact h z.1 z.2 (r3ToE3_injective (sub_eq_zero.mp hz)).symm

def circleGaussMap (A B : C(Circle,Fin 3 → ℝ)) (h : ∀c e,A c≠B e) :
    C(Circle × Circle,Sphere2) :=
  normalizeToSphere2 (circleGaussDifference A B) (circleGaussDifference A B).continuous
    (circleGaussDifference_ne_zero A B h)

theorem circleGaussMap_spec (A B : C(Circle,Fin 3 → ℝ)) (h : ∀c e,A c≠B e)
    (z : Circle × Circle) :
    (circleGaussMap A B h z:E3)=‖circleGaussDifference A B z‖⁻¹ • circleGaussDifference A B z := rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capOriginalInteriorCircle_clock {p : CapSurface x} (γ : Path p p) (z : LoopCircle) :
    capOriginalInteriorCircle x d γ (originalClockCircle z)=
      closedLoopMap (capInteriorLoop x d γ) z := by
  rw [capOriginalInteriorCircle_value,capInteriorCoreCircle_value,loopCircle_original_clock]

theorem capRawFirstCircle_clock {p : CapSurface x} (γ : Path p p) (positive : Bool)
    (z : LoopCircle) :
    capRawFirstCircle x d γ positive (originalClockCircle z)=
      rawNormalOffset x.m (capRawPositive x) (capRawSignedStep x d positive)
        (closedLoopMap (capInteriorLoop x d γ) z) := by
  change capRawInclusion x (capOriginalInteriorCircle x d γ (originalClockCircle z))+
    capRawSignedStep x d positive •
      capRawNormal x (capOriginalInteriorCircle x d γ (originalClockCircle z))=_
  rw [capOriginalInteriorCircle_clock]
  rfl

theorem capRawSecondCircle_clock {p : CapSurface x} (γ : Path p p) (z : LoopCircle) :
    capRawSecondCircle x d γ (originalClockCircle z)=
      capRawInclusion x (closedLoopMap (capInteriorLoop x d γ) z) := by
  change capRawInclusion x (capOriginalInteriorCircle x d γ (originalClockCircle z))=_
  rw [capOriginalInteriorCircle_clock]

theorem capCircleGaussDifference_clock {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive : Bool) (z : Torus) :
    circleGaussDifference (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)
      (originalTorusCircleMap z)=
      sourceLoopGaussDifference x.m (capRawPositive x) (capInteriorLoop x d γ)
        (capInteriorLoop x d η) (capRawSignedStep x d positive) z := by
  change r3ToE3 (capRawSecondCircle x d η (originalClockCircle z.2))-
    r3ToE3 (capRawFirstCircle x d γ positive (originalClockCircle z.1))=_
  rw [capRawFirstCircle_clock,capRawSecondCircle_clock]
  rfl

theorem capCircleGaussMap_original {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive : Bool) :
    (circleGaussMap (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)
      (capRawCircles_disjoint x d γ η positive)).comp originalTorusCircleMap=
      capSignedRawGaussMap x d γ η positive := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (circleGaussMap (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)
    (capRawCircles_disjoint x d γ η positive) (originalTorusCircleMap z):E3)=_
  rw [circleGaussMap_spec,capCircleGaussDifference_clock,capSignedRawGaussMap_spec]

theorem capCircleGaussMap_original_pushforward
    (hraw : KnotHolonomy.ProofContracts20261013.Classical.ActualPairingRealizationGoal)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q) (positive : Bool) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
      (circleGaussMap (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)
        (capRawCircles_disjoint x d γ η positive)))) rationalCoefficient 2
        originalCircleTorus2ClassQ=
      (capSignedSourceForm x positive
        (KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.loopClassZ γ)
        (KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.loopClassZ η):ℚ) •
        sphereMembraneClass (ULift.up (1:ℚ)) := by
  change (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalTorusCircleMap))
    rationalCoefficient 2 ≫ SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
      (circleGaussMap (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)
        (capRawCircles_disjoint x d γ η positive)))) rationalCoefficient 2) originalTorus2ClassQ=_
  rw [←SSet.homologyMap_comp,←TopCat.toSSet.map_comp]
  change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
    ((circleGaussMap (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)
      (capRawCircles_disjoint x d γ η positive)).comp originalTorusCircleMap)))
      rationalCoefficient 2 originalTorus2ClassQ=_
  rw [capCircleGaussMap_original]
  exact capSignedRawGauss_rational_pushforward x d hraw γ η positive

#print axioms capCircleGaussMap_original_pushforward
end KnotHolonomy.ContractRevision20261109.SourceOriginalCircleTorus001
