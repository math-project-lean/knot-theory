import CT04ActualAmbientChainClosure
import CT06OriginalCapNaturality
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualTopRelativeTransport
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




open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
local notation "E" => ct01CurrentRetainedOpenChart x d G
local notation "M" => capAttachmentOriginalPiece x d G

open CT04ActualAmbientChainClosure

open CT05Packet CT06OriginalCapNaturality CT06NativeCapHomology
open CT06OriginalFrontCap24 CT06OriginalAbsoluteForgetSquare CT06LiteralGlobalPaddingHomotopy
open CT05OriginalWPositiveSeam CT05OriginalInwardPadding CT01CurrentFixedClockSeamHomeomorph

open CT05CompactCutPair

private theorem push_comp {A B Q : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Q] (f : C(A,B)) (g : C(B,Q)) (i : ℕ) (z : (chains A).X i) :
    (push (g.comp f)).f i z = (push g).f i ((push f).f i z) :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.f i) (integralSingularChainMap_comp f g)) z

private theorem mapped_d {A B : ChainComplex (ModuleCat ℤ) ℕ}
    (f : A ⟶ B) (i j : ℕ) (z : A.X i) :
    B.d i j (f.f i z) = f.f j (A.d i j z) :=
  ConcreteCategory.congr_hom (f.comm i j) z

theorem actual_CT04_CT05_positive_padding_boundary (t : T) :
    (paddedOriginalWToX x d G t).comp (singularSubspaceInclusion (J : Set W)) =
      actualCT09PositiveBoundaryInX x d G t := by
  let := actualAmbientTopology x d G
  apply ContinuousMap.ext
  intro b
  have hb := b.property
  change b.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d.disk) at hb
  rw [global_boundary_collar_ends d.disk] at hb
  have pos (side : Bool) (θ : UnitS3) :
      paddedOriginalWToX x d G t (originalBoundaryLabel x d side θ).val =
        actualCT09PositiveBoundaryInX x d G t (originalBoundaryLabel x d side θ) := by
    let c := originalWToPositiveCut x d t (originalBoundaryLabel x d side θ).val
    have h := originalWToPositiveCut_seam x d t side θ
    change ((ct01CurrentRetainedOpenCoreInclusion x d G t) c).val =
      (actualCT09PositiveBoundaryInX x d G t (originalBoundaryLabel x d side θ))
    apply congrArg (fun p => (ct01CurrentRetainedOpenChart x d G p).val)
    exact Subtype.ext h
  rcases hb with ⟨θ,hθ⟩ | ⟨θ,hθ⟩
  · have eq : originalBoundaryLabel x d true θ = b := Subtype.ext hθ
    rw [← eq]
    exact pos true θ
  · have eq : originalBoundaryLabel x d false θ = b := Subtype.ext hθ
    rw [← eq]
    exact pos false θ

/-- Form one shared signed CT04 closure and compare its projection with the
literal native CT05 top chain push. This gives the integral hTop input once
the relative cycles are passed to homology; no preselected positive [X]. -/
theorem actual_CT04_same_primal_relative_top_transport
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    let F := (actualCT05Data x d G K).relativeExcision
    let πW := WP.singularChainComplexπ (coef ℤ)
    let πX := XP.singularChainComplexπ (coef ℤ)
    let f := TopPair.singularChainComplexMap F (coef ℤ)
    ∃ (e : (chains J).X 3) (c : C(J,↥V)) (B : (chains ↥V).X 4)
      (P Z : (chains X).X 4),
      (push (singularSubspaceInclusion (J : Set W))).f 3 e = (chains W).d 4 3 D.ambientCycle ∧
      (singularSubspaceInclusion V).comp c = actualCT09PositiveBoundaryInX x d G K.clock ∧
      (chains ↥V).d 4 3 B = (push c).f 3 e ∧
      (chains X).d 4 3 P =
        (push (actualCT09PositiveBoundaryInX x d G K.clock)).f 3 e -
          (push ((actualCT09WInX x d G).comp (singularSubspaceInclusion (J : Set W)))).f 3 e ∧
      Z = (push (actualCT09WInX x d G)).f 4 D.ambientCycle + P -
        (push (singularSubspaceInclusion V)).f 4 B ∧
      (chains X).d 4 3 Z = 0 ∧
      (WP.singularChainComplex (coef ℤ)).d 4 3 (πW.f 4 D.ambientCycle) = 0 ∧
      ∃ A : (XP.singularChainComplex (coef ℤ)).X 5,
        πX.f 4 Z = f.f 4 (πW.f 4 D.ambientCycle) +
          (XP.singularChainComplex (coef ℤ)).d 5 4 A := by
  let := actualAmbientTopology x d G
  intro _ WP XP F πW πX f
  let j := singularSubspaceInclusion (J : Set W)
  let jV := singularSubspaceInclusion V
  let jW := actualCT09WInX x d G
  let k := paddedOriginalWToX x d G K.clock
  let z := D.ambientCycle
  let dz := (chains W).d 4 3 z
  let H : TopCat.Homotopy (TopCat.ofHom jW) (TopCat.ofHom k) :=
    actual_CT06_same_CT01_clock_absolute_homotopy x d G K
  let L := H.singularChainComplexFunctorObjMap (coef ℤ)
  obtain ⟨e,c,B,_,_,he,_,hc,hB,_,_,_⟩ :=
    actual_CT04_original_ambient_four_chain_closes x d G D hz K.clock
  change (push j).f 3 e = dz at he
  let P := -((L.hom 3 4) dz)
  let Z := (push jW).f 4 z + P - (push jV).f 4 B
  have dz0 : (chains W).d 3 2 dz = 0 :=
    ConcreteCategory.congr_hom ((chains W).d_comp_d 4 3 2) z
  have hh := L.comm 3
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl)] at hh
  have hp := ConcreteCategory.congr_hom hh dz
  change (push jW).f 3 dz = (L.hom 2 3) ((chains W).d 3 2 dz) +
    (chains X).d 4 3 ((L.hom 3 4) dz) + (push k).f 3 dz at hp
  rw [dz0,map_zero,zero_add] at hp
  have dp : (chains X).d 4 3 P = (push k).f 3 dz - (push jW).f 3 dz := by
    change ((chains X).d 4 3).hom (-((L.hom 3 4) dz)) = _
    rw [map_neg,hp]
    abel
  have ps : (chains X).d 4 3 P =
      (push (actualCT09PositiveBoundaryInX x d G K.clock)).f 3 e -
        (push (jW.comp j)).f 3 e := by
    rw [dp,← he,← push_comp j k,← push_comp j jW,actual_CT04_CT05_positive_padding_boundary]
  have zclosed : (chains X).d 4 3 Z = 0 := by
    change ((chains X).d 4 3).hom (_ + _ - _) = 0
    rw [map_sub,map_add]
    change (chains X).d 4 3 ((push jW).f 4 z) + (chains X).d 4 3 P -
      (chains X).d 4 3 ((push jV).f 4 B) = 0
    rw [mapped_d,mapped_d,ps,hB]
    change (push jW).f 3 dz + (_ - _) - (push jV).f 3 ((push c).f 3 e) = 0
    rw [← he,← push_comp j jW,← push_comp c jV]
    change _ + (_ - _) - (push ((singularSubspaceInclusion V).comp c)).f 3 e = 0
    rw [hc]
    abel
  refine ⟨e,c,B,P,Z,he,hc,hB,ps,rfl,zclosed,?_,?_⟩
  · rw [mapped_d πW 4 3]
    change πW.f 3 dz = 0
    rw [← he]
    change (((push j).f 3 ≫ πW.f 3) e) = 0
    rw [← HomologicalComplex.comp_f]
    have ev : push j ≫ πW = 0 := (WP.cokernelCoforkSingularChainComplex (coef ℤ)).condition
    rw [ev]
    rfl
  · let A := (L.hom 4 5) z
    have hh4 := L.comm 4
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 5 4 from rfl)] at hh4
    have jz := ConcreteCategory.congr_hom hh4 z
    change (push jW).f 4 z = (L.hom 3 4) dz + (chains X).d 5 4 A + (push k).f 4 z at jz
    have zz : Z = (push k).f 4 z + (chains X).d 5 4 A - (push jV).f 4 B := by
      dsimp only [Z,P]
      rw [jz]
      abel
    refine ⟨πX.f 5 A,?_⟩
    have ni := TopPair.singularChainComplexπ_pair_naturality F (coef ℤ)
    rw [canonicalCT05_absolute_fst x d G K] at ni
    have ni4 := (ConcreteCategory.congr_hom (congrArg (fun r => r.f 4) ni) z).symm
    simp only [HomologicalComplex.comp_f] at ni4
    change f.f 4 (πW.f 4 z) = πX.f 4 ((push k).f 4 z) at ni4
    have capzero : πX.f 4 ((push jV).f 4 B) = 0 := by
      change (((push jV).f 4 ≫ πX.f 4) B) = 0
      rw [← HomologicalComplex.comp_f]
      have ev : push jV ≫ πX = 0 := (XP.cokernelCoforkSingularChainComplex (coef ℤ)).condition
      rw [ev]
      rfl
    rw [zz]
    change (πX.f 4).hom (_ + _ - _) = _
    rw [map_sub,map_add,← ni4,capzero,sub_zero,mapped_d πX 5 4]
    rfl

#print axioms actual_CT04_CT05_positive_padding_boundary
#print axioms actual_CT04_same_primal_relative_top_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualTopRelativeTransport
