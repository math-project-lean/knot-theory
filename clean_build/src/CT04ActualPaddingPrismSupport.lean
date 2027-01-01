import CT04ActualPaddingBoundaryTrace
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPaddingPrismSupport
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

open CT04ActualTopRelativeTransport

open CT04ActualPaddingBoundaryTrace MonoidalCategory
open scoped Simplicial

private theorem prism_post {A B C : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : ContinuousMap A B) (g : ContinuousMap A B)
    (p : ContinuousMap A C) (q : ContinuousMap A C)
    (i : ContinuousMap B C)
    (H : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g))
    (T₀ : TopCat.Homotopy (TopCat.ofHom p) (TopCat.ofHom q))
    (h : ∀ (u : unitInterval) (a : A), T₀ (u,a) = i (H (u,a))) :
    (T₀.singularChainComplexFunctorObjMap (coef ℤ)).hom 3 4 =
      (H.singularChainComplexFunctorObjMap (coef ℤ)).hom 3 4 ≫ (push i).f 4 := by
  have hw : (𝟙 (TopCat.of A) ▷ _) ≫ T₀.h = H.h ≫ TopCat.ofHom i := by
    ext z
    change A × ULift.{0} unitInterval at z
    exact h z.2.down z.1
  have hw' : T₀.h = H.h ≫ TopCat.ofHom i := by simpa using hw
  have hS : (𝟙 (TopCat.toSSet.obj (TopCat.of A)) ▷ Δ[1]) ≫ T₀.toSSet.h =
      H.toSSet.h ≫ TopCat.toSSet.map (TopCat.ofHom i) := by
    simp [TopCat.Homotopy.toSSet, ← Functor.map_comp, hw']
  have hN := H.toSSet.chainComplexMap_hom_comm T₀.toSSet hS (coef ℤ) 3 4
  have hid : SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj (TopCat.of A))) (coef ℤ) = 𝟙 _ :=
    ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj (coef ℤ)).map_id _
  rw [hid, HomologicalComplex.id_f, Category.id_comp] at hN
  exact hN

/-- It is the exact primitive P=-L₃(∂z₄) used in literal CT05 top transport
that comes from the same fixed puncture, not a replacement prism. -/
theorem actual_CT04_exact_padding_prism_is_puncture_supported
    (K : CT01Data x d G) (q : W) (hq : q ∉ (J : Set W))
    (e : (chains J).X 3) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    let j := singularSubspaceInclusion (J : Set W)
    let H : TopCat.Homotopy (TopCat.ofHom jW) (TopCat.ofHom (paddedOriginalWToX x d G K.clock)) :=
      actual_CT06_same_CT01_clock_absolute_homotopy x d G K
    let L := H.singularChainComplexFunctorObjMap (coef ℤ)
    SupportedIn 4 ({jW q} : Set X)ᶜ (-((L.hom 3 4) ((push j).f 3 e))) := by
  let := actualAmbientTopology x d G
  intro _ jW j H L
  let f := paddedOriginalWToX x d G K.clock
  let Q := ({jW q} : Set X)ᶜ
  let jQ := singularSubspaceInclusion Q
  let i := actual_CT01_retained_W_inclusion x d G
  let k := actual_CT01_retained_W_collapse x d G
  let eta := ct01CurrentRetainedOpenChart x d G
  let Cj : C(unitInterval × J,X) := H.toContinuousMap.comp
    (ContinuousMap.fst.prodMk (j.comp ContinuousMap.snd))
  have havoid (z : unitInterval × J) : Cj z ∈ Q := by
    intro eq
    obtain ⟨mem,read⟩ :=
      actual_CT04_literal_padding_all_parameter_boundary_trace x d G K.clock z.1 z.2
    change H (z.1,z.2.val) = jW q at eq
    change H (z.1,z.2.val) = _ at read
    have e2 := read.symm.trans eq
    have e3 : eta ⟨_,mem⟩ = i q := Subtype.ext e2
    have e4 : k (eta ⟨_,mem⟩) = z.2.val :=
      actual_CT01_retained_W_end_model x d G z.2 _ mem
    have e5 : k (i q) = q := by
      change actual_CT01_retained_W_collapse x d G (eta ⟨ambientCore d.disk q,_⟩) = _
      simp only [actual_CT01_retained_W_collapse,ContinuousMap.comp_apply,
        ContinuousMap.coe_mk,eta,Homeomorph.symm_apply_apply]
      rfl
    rw [e3,e5] at e4
    exact hq (e4.symm ▸ z.2.property)
  let Hj : TopCat.Homotopy (TopCat.ofHom (jW.comp j)) (TopCat.ofHom (f.comp j)) :=
    {toContinuousMap := Cj
     map_zero_left := fun b => H.map_zero_left (j b)
     map_one_left := fun b => H.map_one_left (j b)}
  let phy : C(unitInterval × J,↥Q) := ⟨fun z => ⟨Cj z,havoid z⟩,Cj.continuous.subtype_mk havoid⟩
  let l0 : C(J,↥Q) := phy.comp (ContinuousMap.prodMk (ContinuousMap.const J 0) (ContinuousMap.id J))
  let l1 : C(J,↥Q) := phy.comp (ContinuousMap.prodMk (ContinuousMap.const J 1) (ContinuousMap.id J))
  let Hq : TopCat.Homotopy (TopCat.ofHom l0) (TopCat.ofHom l1) :=
    {toContinuousMap := phy
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl}
  have hS0 := actual_CT09_prism_restriction j jW f (jW.comp j) (f.comp j) H Hj
    (fun _ _ => rfl) 3 4
  have hT0 := prism_post l0 l1 (jW.comp j) (f.comp j) jQ Hq Hj (fun _ _ => rfl)
  let Kq := Hq.singularChainComplexFunctorObjMap (coef ℤ)
  have chain : (L.hom 3 4) ((push j).f 3 e) = (push jQ).f 4 ((Kq.hom 3 4) e) := by
    have hS := ConcreteCategory.congr_hom hS0 e
    have hT := ConcreteCategory.congr_hom hT0 e
    exact hS.trans hT
  refine ⟨-((Kq.hom 3 4) e),?_⟩
  change ((push jQ).f 4).hom (-((Kq.hom 3 4) e)) = _
  rw [map_neg,chain]

#print axioms actual_CT04_exact_padding_prism_is_puncture_supported
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPaddingPrismSupport
