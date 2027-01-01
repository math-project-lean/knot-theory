import CT01ActualSelectedAllPoints
import CT01OriginalSourceAnnulusEuler
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08FourField
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceAnnulusPrism NativeActualOriginalSourceEuler
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualCapIntrinsicCollar
open GP031044Record GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01OriginalClockPrismLocalization CT01OriginalRetainedSignedSuppliers CT01OriginalIncomingExactSeamFill
open CT01OriginalRetainedCylinderRestriction CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusEnds
open CT01OriginalGivenAnnulusPositiveAngularEndpoint CT01OriginalSignedCT08PositivePointedClass
open CT01OriginalIntegralClockRectangle CT01OriginalOutgoingPointedProduct CT01ActualRetainedClockAngleSquare
open CT01OriginalSignedCT08CycleConstruction CT01OriginalSignedCT08SameCutCycle
open CT01ActualOriginalSurfaceRay CT01ActualGlobalSmoothOrientation CT01ActualAffineChartPositive
open CT01ActualOutgoingAbsCoordinate CT01ActualOutgoingPointExcision CT01ActualOutgoingSquarePair
open CT01ActualSelectedPointGivenChart CT01ActualSmoothOrientationSection CT01OriginalSourceAnnulusEuler
open Geometry.GP03.OriginalEulerRanks
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "M" => PuncturedSource d.disk
local notation "Out" => outgoingParameterOpen x d
local notation "B" => unitInterval × Circle

/-- A finite native chain is supported on a compact subset in its literal carrier. -/
private theorem chain_compact_support {X : Type} [TopologicalSpace X]
    (n : ℕ) (z : Chain n X) : ∃ L : Set X, IsCompact L ∧ SupportedIn n L z := by
  classical
  let B₀ := integralSingularChainBasis n X
  let T₀ := (B₀.repr z).support
  let L := ⋃ sig ∈ T₀, range (integralSingularSimplexEquiv n X sig)
  have finite (s : Finset (integralSingularSimplex n X)) :
      IsCompact (⋃ sig ∈ s, range (integralSingularSimplexEquiv n X sig)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert sig s _ ih =>
      have eq : (⋃ tau ∈ insert sig s, range (integralSingularSimplexEquiv n X tau)) =
          range (integralSingularSimplexEquiv n X sig) ∪
          (⋃ tau ∈ s, range (integralSingularSimplexEquiv n X tau)) := by
        ext y
        simp [Finset.mem_insert]
      rw [eq]
      exact (isCompact_range (integralSingularSimplexEquiv n X sig).continuous).union ih
  refine ⟨L,finite T₀,?_⟩
  change z ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion L)).f n).hom
  rw [←integralSingularChainsIn_eq_range,integralSingularChainsIn_eq_span_basis]
  have eq : Finsupp.linearCombination ℤ (fun sig => B₀ sig) (B₀.repr z) = z :=
    B₀.linearCombination_repr z
  rw [←eq,Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  apply Submodule.sum_mem
  intro sig hsig
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨sig,?_,rfl⟩
  intro q hq
  exact mem_iUnion₂.mpr ⟨sig,hsig,hq⟩

/-- Current native integral four-field CT08 producer: original punctured
annulus and SOURCE Euler, both signed literal cap fillings for arbitrary
original normalized z, its actual smooth positive integral class, and actual
filled Euler. The historical rational comparison is not asserted here. -/
theorem original_CT08_integral_four_field_export (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    (Nonempty (M ≃ₜ Circle × unitInterval) ∧ TopologyData.surfaceEuler (d:=d.disk) = 0) ∧
    (∃ orient : SmoothOrientation (n:=2) Y,
       (∀ y w, 0 < orient.topForm y w ↔ actualSigmaRay x d G P y w) ∧
       ∀ (t ti : T) (_ht : t.val < capCollarWidth x d) (η : ℝ) (_hη : 0 < η) (_hlt : η<t.val)
         (z : (chains M).X 2) (_hz : SourceFundamentalCycle d.disk z),
       ∃ a b : (chains Circle).X 1,
         (chains Circle).d 1 0 a = 0 ∧ (chains Circle).d 1 0 b = 0 ∧
         (chains M).d 2 1 z =
           (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b ∧
         ∃ Pi Po : (chains B).X 2, ∃ i : (chains physicalIncomingDisk).X 2, ∃ o : (chains Out).X 2,
           (chains B).d 2 1 Pi = (push (prismEnd 1)).f 1 a - (push (prismEnd 0)).f 1 a ∧
           (chains B).d 2 1 Po = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b ∧
           (chains physicalIncomingDisk).d 2 1 i = -(push (originalIncomingAngleSeam x d ti)).f 1 a ∧
           (chains Out).d 2 1 o = (push (outgoingSeam x d G t)).f 1 b ∧
           let r := (push (exactCT08CoreLift x d G)).f 2 z +
             (push (exactCT08IncomingClock x d G ti)).f 2 Pi + (push (outgoingOriginalCylinder x d G t)).f 2 Po
           let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
             (push (physicalCapMap x d G)).f 2 o
           (∃ L : Set R, IsCompact L ∧ SupportedIn 2 L r) ∧
           ∃ hZ : (chains Y).d 2 1 Z = 0,
             ∀ p : Y, integralAbsoluteToRelative 2 ({p}:Set Y)ᶜ (classOfActualClosedTwoChain x d G Z hZ) =
               literalSmoothPointMark orient p) ∧
    (∀ N ≥ 3, originalFilledEulerCutoff x d G N =
       TopologyData.surfaceEuler (d:=d.disk) + 1 + originalRetainedBandEuler) := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  let := original_sigma_actual_path_connected x d G
  refine ⟨⟨⟨actualSourceAnnulusHomeomorph d.disk⟩,(original_literal_source_band_euler d.disk).1⟩,?_,?_⟩
  · obtain ⟨orient,ray,pos⟩ := actualSigmaSmoothOrientation_positive_clockAngle x d G P
    refine ⟨orient,ray,?_⟩
    intro t ti ht η hη hlt z hz
    obtain ⟨p,hp⟩ := original_source_actual_interior_exists d.disk
    obtain ⟨a,b,ha,hb,hs,Pi,Po,i,o,hPi,hPo,hi,ho,hZ,U,V,hread⟩ :=
      original_CT08_same_cut_closed_and_positive_pointed x d G t ti ht η hη hlt z hz p hp
    let r := (push (exactCT08CoreLift x d G)).f 2 z +
      (push (exactCT08IncomingClock x d G ti)).f 2 Pi + (push (outgoingOriginalCylinder x d G t)).f 2 Po
    let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
      (push (physicalCapMap x d G)).f 2 o
    let w : ℝ × T := (Real.pi,outgoingClock x d t η hη hlt bandMidClock)
    have det := original_affine_chart_transition_positive x d G P t η hη hlt orient (pos w)
    have point := original_signed_class_has_same_q_smooth_mark_of_positive_transition
      x d G P t η hη hlt Z hZ U V hread orient det.1 det.2
    refine ⟨a,b,ha,hb,hs,Pi,Po,i,o,hPi,hPo,hi,ho,chain_compact_support 2 r,hZ,?_⟩
    exact literal_original_absolute_agreement_at_all_points x d G P orient
      (classOfActualClosedTwoChain x d G Z hZ) (sameOutgoingPoint x d G t η hη hlt) point
  · exact originalFilledEulerFormula x d G

#print axioms original_CT08_integral_four_field_export
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08FourField
