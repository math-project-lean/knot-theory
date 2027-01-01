import CT01OriginalCT08RationalFourField
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08SelectedClockReceiver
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
open CT01OriginalCT08FourField CT01OriginalCT08LiteralRationalUniqueness
open CT01LiteralIntegralRationalAbsolute CT01LiteralRationalOriginalPointMark
open CT01ActualSmoothChartSign CT01OriginalOutgoingPositiveIntegralFill
open NativeActualOriginalSourceFundamentalCycle
open CT01OriginalCT08RationalFourField
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "M" => PuncturedSource d.disk
local notation "Out" => outgoingParameterOpen x d
local notation "B" => unitInterval × Circle
local notation "E" => EuclideanSpace ℝ (Fin 2)


/-- Exact historical finite cutoff, on the same literal rational absolute carrier. -/
def literalCT08SigmaEulerCutoff (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.range N, (-1 : ℤ)^k * (Module.finrank ℚ (AbsoluteH Y k) : ℤ)

theorem literalCT08SigmaEulerCutoff_readback (N : ℕ) :
    literalCT08SigmaEulerCutoff x d G N = originalFilledEulerCutoff x d G N := rfl

private theorem push_supported {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A,X)) (z : (chains A).X 2) :
    SupportedIn 2 (range f) ((push f).f 2 z) := by
  let g : C(A,↥(range f)) := ⟨fun p => ⟨f p,mem_range_self p⟩,f.continuous.subtype_mk _⟩
  change (push f).f 2 z ∈ LinearMap.range ((push (singularSubspaceInclusion (range f))).f 2).hom
  refine ⟨(push g).f 2 z,?_⟩
  change ((push g).f 2 ≫ (push (singularSubspaceInclusion (range f))).f 2) z = _
  rw [← HomologicalComplex.comp_f,← integralSingularChainMap_comp]
  rfl

/-- Direct historical selected-clock receiver: the chain on the actual outgoing
trim is signed as minus F, and both retained prisms lie in the literal cylinders. -/
def LiteralCT08SelectedClockCappingFamily (t : T) (w : AbsoluteH Y 2) : Prop :=
  ∀ (z : (chains M).X 2), SourceFundamentalCycle d.disk z →
  ∃ a b : (chains Circle).X 1,
    (chains Circle).d 1 0 a = 0 ∧ (chains Circle).d 1 0 b = 0 ∧
  ∃ pi po : (chains R).X 2, ∃ inc : (chains physicalIncomingDisk).X 2,
    ∃ out : (chains Out).X 2,
      let r := (push (exactCT08CoreLift x d G)).f 2 z + pi + po
      let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 inc -
        (push (physicalCapMap x d G)).f 2 out
      SupportedIn 2 (range (exactCT08IncomingClock x d G t)) pi ∧
      SupportedIn 2 (range (outgoingOriginalCylinder x d G t)) po ∧
      (∃ L : Set R, IsCompact L ∧ SupportedIn 2 L r) ∧
      (chains physicalIncomingDisk).d 2 1 inc = -(push (originalIncomingAngleSeam x d t)).f 1 a ∧
      (chains Out).d 2 1 out = (push (outgoingSeam x d G t)).f 1 b ∧
      (chains Y).d 2 1 ((push (retainedMap x d G)).f 2 r) =
        (push ((incomingMap x d G).comp (originalIncomingAngleSeam x d t))).f 1 a +
        (push ((physicalCapMap x d G).comp (outgoingSeam x d G t))).f 1 b ∧
      ∃ hZ : (chains Y).d 2 1 Z = 0,
        (integerToRationalAbsoluteH Y 2).hom (classOfActualClosedTwoChain x d G Z hZ) = w

theorem original_CT08_literal_selected_clock_direct_receiver (P : GP01Data x d G) (t : T)
    (ht : t.val < capCollarWidth x d) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    (Nonempty (M ≃ₜ Circle × unitInterval) ∧ TopologyData.surfaceEuler (d:=d.disk) = 0) ∧
    (∃ orient : SmoothOrientation (n:=2) Y,
      (∀ p w, 0 < orient.topForm p w ↔ actualSigmaRay x d G P p w) ∧
      ∃ w : AbsoluteH Y 2,
        (∀ (p : Y) (C : E ≃L[ℝ] E),
          0 < C.toContinuousLinearMap.det * physicalSurfaceChartCoefficient orient p p →
          (absoluteRestriction 2 {p}).hom w = rationalOriginalPhysicalPointMark p C) ∧
        LiteralCT08SelectedClockCappingFamily x d G t w) ∧
    (∀ N ≥ 3, literalCT08SigmaEulerCutoff x d G N =
      TopologyData.surfaceEuler (d:=d.disk) + 1 + originalRetainedBandEuler) := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  obtain ⟨ann,⟨orient,ray,w,marks,caps⟩,euler⟩ := original_CT08_rational_four_field_export x d G P
  refine ⟨ann,⟨orient,ray,w,marks,?_⟩,fun N hN =>
    (literalCT08SigmaEulerCutoff_readback x d G N).trans (euler N hN)⟩
  intro z hz
  let η := t.val/2
  have hp : 0 < t.val := t.property.1
  have hη : 0 < η := by dsimp [η]; linarith
  have hlt : η < t.val := by dsimp [η]; linarith
  obtain ⟨a,b,ha,hb,_,Pi,Po,i,o,_,_,hi,ho,hSupp,hZ,global_eq⟩ := caps t t ht η hη hlt z hz
  let p := (push (exactCT08IncomingClock x d G t)).f 2 Pi
  let v := (push (outgoingOriginalCylinder x d G t)).f 2 Po
  let r := (push (exactCT08CoreLift x d G)).f 2 z + p + v
  have hZ' : (chains Y).d 2 1
      ((push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
        (push (physicalCapMap x d G)).f 2 o) = 0 := hZ
  rw [map_sub,map_add,← integralSingularChainMap_boundary,← integralSingularChainMap_boundary,
    ← integralSingularChainMap_boundary,hi,ho,map_neg] at hZ'
  have bdy : (chains Y).d 2 1 ((push (retainedMap x d G)).f 2 r) =
      (push ((incomingMap x d G).comp (originalIncomingAngleSeam x d t))).f 1 a +
      (push ((physicalCapMap x d G).comp (outgoingSeam x d G t))).f 1 b := by
    rw [← integralSingularChainMap_boundary]
    simp only [integralSingularChainMap_comp,HomologicalComplex.comp_f,ConcreteCategory.comp_apply]
    change (push (retainedMap x d G)).f 1 ((chains R).d 2 1 r) =
      (push (incomingMap x d G)).f 1 ((push (originalIncomingAngleSeam x d t)).f 1 a) +
      (push (physicalCapMap x d G)).f 1 ((push (outgoingSeam x d G t)).f 1 b)
    have hh := sub_eq_zero.mp hZ'
    calc
      _ = (push (retainedMap x d G)).f 1 ((chains R).d 2 1 r) +
          -(push (incomingMap x d G)).f 1 ((push (originalIncomingAngleSeam x d t)).f 1 a) +
          (push (incomingMap x d G)).f 1 ((push (originalIncomingAngleSeam x d t)).f 1 a) := by abel
      _ = _ := by rw [hh]; abel
  exact ⟨a,b,ha,hb,p,v,i,o,push_supported _ _,push_supported _ _,hSupp,hi,ho,bdy,hZ,global_eq⟩

#print axioms literalCT08SigmaEulerCutoff_readback
#print axioms original_CT08_literal_selected_clock_direct_receiver
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08SelectedClockReceiver
