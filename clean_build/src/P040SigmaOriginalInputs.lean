import P040SigmaOriginalGeometry

universe uRaw36

/-! The named later TE07 input is only a normalized rank-two Thom class
on the actual original Sigma tube. Its cap projection is not an input.
The TE06 parameter retains the independent positive product class. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 16000
open Set Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07
open P040SigmaModel P040DG05 PD05 PD06
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local instance : ChartedSpace (PD04.V 2) (OriginalSigma x d raw.completion) :=
  originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,PD04.V 2) ∞ (OriginalSigma x d raw.completion) :=
  originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (OriginalSigma x d raw.completion) :=
  originalSigma_compact x d raw.completion
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

/-- Conditional input owned by TE07: the original rank-two class, its
closed representative, and its positive normal-fibre class readback.
There is no fundamental-class cap identity among these fields. -/
structure TE07OriginalNormalizedRankTwo where
  delta : (dualQ (normalTubePair Y (originalSigmaTube x d n raw))).X 2
  closed : ((dualQ (normalTubePair Y (originalSigmaTube x d n raw))).d 2 3).hom delta = 0
  normal_class : ∀ p : Y,
    (TopPair.singularCohomologyMap (originalSigmaNormalFiberPair x d n raw p) 2).hom
      (cohomologyClass2 (normalTubePair Y (originalSigmaTube x d n raw)) delta closed) =
        planeNormalizedClass

theorem TE07OriginalNormalizedRankTwo.degree_one_readback
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Y) :
    ∃ β : (punctureQ 2).X 1 ⟶ coeff,
      (pairChainMap (originalSigmaNormalFiberPair x d n raw p)).f 2 ≫ D.delta =
        P040DG05.planeRationalNormalized + (punctureQ 2).d 2 1 ≫ β := by
  apply (cohomologyClass2_eq_iff planeModelPair
    ((pairChainMap (originalSigmaNormalFiberPair x d n raw p)).f 2 ≫ D.delta)
    P040DG05.planeRationalNormalized
    (pullbackCochain2_closed _ D.delta D.closed) plane_model_closed).mp
  rw [pullbackCochain2_class]
  exact D.normal_class p

theorem TE07OriginalNormalizedRankTwo.positive_literal_two_cube
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Y) :
    (((pairChainMap (originalSigmaNormalFiberPair x d n raw p)).f 2 ≫ D.delta).hom
      (((qSubsetπ ({(0:PD04.V 2)}ᶜ : Set (PD04.V 2))).f 2).hom (P040DG05.cubeQ 2))).down = 1 := by
  obtain ⟨β,hβ⟩ := D.degree_one_readback x d n raw p
  rw [hβ]
  change (P040DG05.planeRationalNormalized.hom _ +
    β.hom (((punctureQ 2).d 2 1).hom _)).down = 1
  rw [modelTwoCube_closed,map_zero,add_zero]
  exact P040DG05.planeRationalNormalized_one

def originalSigmaPositiveProductChart (q : Y × Y) :
    OpenPartialHomeomorph (Y × Y) (PD04.V 4) :=
  PD05.convertChartModel positiveProductCoordinates
    ((originalSigmaPositiveChart x d n raw q.1).prod
      (originalSigmaPositiveChart x d n raw q.2))

theorem originalSigmaPositiveProductChart_mem (q : Y × Y) :
    q ∈ (originalSigmaPositiveProductChart x d n raw q).source :=
  ⟨⟨originalSigmaPositiveChart_mem x d n raw q.1,
    originalSigmaPositiveChart_mem x d n raw q.2⟩,trivial⟩

/-- The independent TE06 chosen positive product class of the same
actual GP03 Sigma. This class is never rescaled to compensate for delta. -/
structure TE06OriginalPositiveProduct where
  productClass : AbsoluteH (Y × Y) 4
  positive : ∀ q : Y × Y,
    (absoluteRestriction (Y × Y) 4 {q}).hom productClass =
      PD05.primitivePointOrientation 4 PD04.literalFourClass
        (originalSigmaPositiveProductChart x d n raw)
        (originalSigmaPositiveProductChart_mem x d n raw) q

theorem TE07OriginalNormalizedRankTwo.actual_local_cap22
    (D : TE07OriginalNormalizedRankTwo x d n raw) (p : Y) :
    (HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 2).hom
      ((PD03Reentry1024.publicHomologyCap (TopCat.of (PD04.V 4)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 2
        ((pairChainMap (normalBoxPair Y (originalSigmaPositiveChart x d n raw)
          (originalSigmaNormalBox x d n raw) p 1)).f 2 ≫ D.delta)
        (pullbackCochain2_closed _ D.delta D.closed)
        (PD04.blockZero_closed false).isOpen_compl (PD04.blockZero_closed true).isOpen_compl 2).hom
        modelPublicCubeClass4) = modelTwoCubeClass :=
  normalBox_public_cap22 Y (originalSigmaPositiveChart x d n raw)
    (originalSigmaNormalBox x d n raw) (originalSigmaPositiveChart_mem x d n raw)
    p D.delta D.closed (D.normal_class p)

#print axioms originalSigmaNormalBox
#print axioms TE07OriginalNormalizedRankTwo.degree_one_readback
#print axioms TE07OriginalNormalizedRankTwo.positive_literal_two_cube
#print axioms TE07OriginalNormalizedRankTwo.actual_local_cap22
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
