import CT04ActualPositiveCapFilling
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualAmbientChainClosure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d




private theorem push_comp {A B Q : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Q] (f : C(A,B)) (g : C(B,Q)) (i : ℕ) (z : (chains A).X i) :
    (push (g.comp f)).f i z = (push g).f i ((push f).f i z) :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.f i) (integralSingularChainMap_comp f g)) z

private theorem push_injective {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A,B)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((push f).f n) := by
  let : Mono (TopCat.ofHom f) := (TopCat.mono_iff_injective _).2 hf
  let F := TopCat.toSSet.map (TopCat.ofHom f)
  let : Mono F := Functor.map_mono _ _
  apply (ModuleCat.mono_iff_injective _).1
  change Mono ((SSet.chainComplexMap F (ModuleCat.of ℤ (ULift.{0} ℤ))).f n)
  change Mono ((sigmaConst.obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map (F.app _))
  infer_instance

private theorem push_d {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (i j : ℕ) (z : (chains A).X i) :
    (chains B).d i j ((push f).f i z) = (push f).f j ((chains A).d i j z) :=
  ConcreteCategory.congr_hom ((push f).comm i j) z

/-- Close the actual original ambient fundamental chain by the positive cap
boundary chosen at the same t, and keep its literal signed primal formula.
No local top-class or positivity identification is assumed. -/
theorem actual_CT04_original_ambient_four_chain_closes
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) (t : T) :
    let := actualAmbientTopology x d G
    ∃ (e : (chains J).X 3) (c : C(J,↥V)) (B : (chains ↥V).X 4)
      (P Z : (chains X).X 4),
      (push (singularSubspaceInclusion (J : Set W))).f 3 e =
        (chains W).d 4 3 D.ambientCycle ∧
      (chains J).d 3 2 e = 0 ∧
      (singularSubspaceInclusion V).comp c = actualCT09PositiveBoundaryInX x d G t ∧
      (chains ↥V).d 4 3 B = (push c).f 3 e ∧
      (chains X).d 4 3 P =
        (push (actualCT09PositiveBoundaryInX x d G t)).f 3 e -
          (push ((actualCT09WInX x d G).comp (singularSubspaceInclusion (J : Set W)))).f 3 e ∧
      Z = (push (actualCT09WInX x d G)).f 4 D.ambientCycle + P -
        (push (singularSubspaceInclusion V)).f 4 B ∧
      (chains X).d 4 3 Z = 0 := by
  let := actualAmbientTopology x d G
  let j := singularSubspaceInclusion (J : Set W)
  let jU := singularSubspaceInclusion U
  let jW := actualCT09WInX x d G
  let jV := singularSubspaceInclusion V
  let aT := actualCT09PositiveRetainedBoundary x d G t
  let k := actual_CT01_retained_W_collapse x d G
  let zp := actualCT09PositiveBoundaryInX x d G t
  let zm := jW.comp j
  obtain ⟨e,he⟩ := hz.1
  change (push j).f 3 e = (chains W).d 4 3 D.ambientCycle at he
  have d4 : (chains W).d 3 2 ((chains W).d 4 3 D.ambientCycle) = 0 :=
    ConcreteCategory.congr_hom ((chains W).d_comp_d 4 3 2) D.ambientCycle
  have dE : (chains J).d 3 2 e = 0 := by
    apply push_injective j Subtype.val_injective 2
    rw [← push_d j 3 2,he,d4,map_zero]
  obtain ⟨c,B,hc,hB⟩ := actual_CT04_actual_positive_three_boundary_fills x d G t e dE
  obtain ⟨H,h0,h1⟩ := actual_CT09_canonical_collar_homotopy x d G
  have endE : k.comp aT = j := by
    apply ContinuousMap.ext
    intro b
    exact actual_CT01_retained_W_end_model x d G b _ _
  let F : TopCat.Homotopy (TopCat.ofHom zp) (TopCat.ofHom zm) :=
    { toContinuousMap := (jU.comp H).comp
        (ContinuousMap.fst.prodMk (aT.comp ContinuousMap.snd))
      map_zero_left := fun b => congrArg jU (h0 (aT b))
      map_one_left := fun b =>
        (congrArg jU (h1 (aT b))).trans
          (congrArg jW (congrArg (fun g : C(J,W) => g b) endE)) }
  let L := F.singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hh := L.comm 3
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl)] at hh
  have hP := ConcreteCategory.congr_hom hh e
  let P := (L.hom 3 4) e
  change (push zp).f 3 e = (L.hom 2 3) ((chains J).d 3 2 e) +
      (chains X).d 4 3 P + (push zm).f 3 e at hP
  rw [dE,map_zero,zero_add] at hP
  have pe : (chains X).d 4 3 P = (push zp).f 3 e - (push zm).f 3 e := by
    rw [hP]
    abel
  let Z := (push jW).f 4 D.ambientCycle + P - (push jV).f 4 B
  refine ⟨e,c,B,P,Z,he,dE,hc,hB,pe,rfl,?_⟩
  change ((chains X).d 4 3).hom (_ + _ - _) = 0
  rw [map_sub,map_add]
  change (chains X).d 4 3 ((push jW).f 4 D.ambientCycle) + (chains X).d 4 3 P -
    (chains X).d 4 3 ((push jV).f 4 B) = 0
  rw [push_d jW 4 3,push_d jV 4 3,pe,hB,← he,← push_comp j jW,← push_comp c jV]
  change (push zm).f 3 e + ((push zp).f 3 e - (push zm).f 3 e) -
    (push ((singularSubspaceInclusion V).comp c)).f 3 e = 0
  rw [hc]
  change (push zm).f 3 e + ((push zp).f 3 e - (push zm).f 3 e) - (push zp).f 3 e = 0
  abel

#print axioms actual_CT04_original_ambient_four_chain_closes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualAmbientChainClosure
