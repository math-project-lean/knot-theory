import P040SigmaTE12Call
import PairSign036
import SplittingColumns036
import P040NE02SignedCount
import SectionCoordinates036
import NormalCover036
import CenterDerivative036
import PostedDerivative
import OutgoingWindow
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

universe uRaw36

noncomputable section

set_option quotPrecheck false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold

namespace Knot036.Two

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 GC02 DG01 DG01.RationalCap
open DG07 P040Sigma P040SigmaModel P040DG03

attribute [local instance] GP031045V2.quotientTopology


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local instance : NormedAddCommGroup (PD04.V 2) := inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))
local instance : InnerProductSpace ℝ (PD04.V 2) := inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : NormedSpace ℝ (PD04.V 2) := inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : FiniteDimensional ℝ (PD04.V 2) := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : CompleteSpace (PD04.V 2) := inferInstanceAs (CompleteSpace (EuclideanSpace ℝ (Fin 2)))
local notation "Srg" => Geometry.GP03.OriginalSigma x d raw.completion
local notation "SgT" => ↥(P040Sigma.sigmaTop x d n raw)
local instance : TopologicalSpace (Srg) :=
  inferInstanceAs (TopologicalSpace ↥(Geometry.GP03.quotientPhysicalDivisor x d raw.completion))
local instance : ChartedSpace (PD04.V 2) (Srg) := Geometry.GP03.originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,PD04.V 2) ∞ (Srg) :=
  Geometry.GP03.originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (Srg) := Geometry.GP03.originalSigma_compact x d raw.completion
local instance : T2Space (Srg) := Geometry.GP03.originalSigmaHausdorff x d raw.completion
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (SgT) :=
  Geometry.GP03.originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ (SgT) :=
  Geometry.GP03.originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (SgT) := Geometry.GP03.originalSigma_compact x d raw.completion
local instance : T2Space (SgT) := Geometry.GP03.originalSigmaHausdorff x d raw.completion


local notation "Σ₀" => (↥(Geometry.GP03.quotientPhysicalDivisor x d raw.completion))
local notation "Y" => TopCat.of (Σ₀)
local notation "I2" => 𝓘(ℝ, E2)
local notation "T" => originalSigmaTube x d n raw

local instance : ChartedSpace (E2) (Σ₀) :=
  originalSigmaChartedSpace x d raw.completion
local instance : IsManifold I2 ∞ (Σ₀) :=
  originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (Σ₀) :=
  originalSigma_compact x d raw.completion
local instance : T2Space (Σ₀) :=
  originalSigmaHausdorff x d raw.completion

noncomputable abbrev originalSigmaTangentPair :=
  TauCeti.thomPair (E2) (TangentSpace I2 : (Σ₀) → Type)

noncomputable def originalSigmaModelClassAtRank :
    planeModelPair.singularCohomology coeff ℚ coeff (Module.finrank ℝ (E2)) := by
  exact cast (congrArg (fun j => (planeModelPair.singularCohomology coeff ℚ coeff j : Type)) (show 2 = Module.finrank ℝ E2 from by simp [E2])) P040SigmaModel.planeNormalizedClass

local instance : IsManifold I2 1 (Σ₀) :=
  (show IsManifold I2 ∞ (Σ₀) from inferInstance).of_le (by simp)
local instance : IsManifold I2 1 (SgT) :=
  (show IsManifold I2 ∞ (SgT) from inferInstance).of_le (by simp)

noncomputable def coOrientation :
    KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.SmoothOrientation (n:=2) (Σ₀) :=
  originalSigmaOrientation x d n raw

noncomputable def originalSigmaTangentClassAtRank :
    (originalSigmaTangentPair x d n raw).singularCohomology coeff ℚ coeff
      (Module.finrank ℝ (E2)) :=
  SourceRationalCompactOrientedThom.compactOrientedClass (by simp [E2])
    (P040Orientation.topFormManifoldOrientation (coOrientation x d n raw)).toVectorBundleOrientation
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation originalSigmaModelClassAtRank

noncomputable def originalSigmaTangentClass :
    (originalSigmaTangentPair x d n raw).singularCohomology coeff ℚ coeff 2 := by
  exact cast (congrArg (fun j => ((originalSigmaTangentPair x d n raw).singularCohomology coeff ℚ coeff j : Type)) (show Module.finrank ℝ E2 = 2 from by simp [E2])) (originalSigmaTangentClassAtRank x d n raw)

private theorem cohomologyDegreeCastCompare {P Q Z : TopPair.{0}} (f : Z ⟶ P) (g : Z ⟶ Q)
    {r s : ℕ} (hrs : r = s)
    (a : P.singularCohomology coeff ℚ coeff r) (b : Q.singularCohomology coeff ℚ coeff s)
    (h : (TopPair.singularCohomologyMap f r).hom a =
      (TopPair.singularCohomologyMap g r).hom
        (cast (congrArg (fun j => (Q.singularCohomology coeff ℚ coeff j : Type)) hrs.symm) b)) :
    (TopPair.singularCohomologyMap f s).hom
      (cast (congrArg (fun j => (P.singularCohomology coeff ℚ coeff j : Type)) hrs) a) =
      (TopPair.singularCohomologyMap g s).hom b := by
  subst s
  exact h

theorem originalSigmaTangentClass_positive_coordinates (p : (Σ₀))
    (L : E2 ≃L[ℝ] TangentSpace I2 p)
    (positive : 0 < (coOrientation x d n raw).topForm p
      (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i))) :
    (TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap (E2) (TangentSpace I2) p) 2).hom
        (originalSigmaTangentClass x d n raw) =
      (TopPair.singularCohomologyMap L.symm.complZeroPairIso.hom 2).hom
        P040SigmaModel.planeNormalizedClass := by
  have hor := P040Orientation.topFormManifoldOrientation_positive_coordinates
    (coOrientation x d n raw) p L positive
  have h := SourceRationalCompactOrientedThom.compactOrientedClass_positive_coordinates
    (by simp [E2])
    (P040Orientation.topFormManifoldOrientation (coOrientation x d n raw)).toVectorBundleOrientation
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation originalSigmaModelClassAtRank p L.symm hor
  apply cohomologyDegreeCastCompare
    (Z := TopPair.ofSubset (X := TopCat.of (TangentSpace I2 p)) ({(0:TangentSpace I2 p)}ᶜ))
    (TauCeti.fiberThomPairMap E2 (TangentSpace I2) p) L.symm.complZeroPairIso.hom
    (show Module.finrank ℝ E2 = 2 from by simp [E2])
    (originalSigmaTangentClassAtRank x d n raw) P040SigmaModel.planeNormalizedClass
  k036_done h

noncomputable abbrev originalSigmaNativeTubePair :=
  TopPair.ofSubset (X := TopCat.of (originalSigmaExponentialPair x d n raw).W)
    (fun q => q.val.val.2 ≠ q.val.val.1)

noncomputable abbrev originalSigmaRestrictedTangentPair :=
  TopPair.ofSubset (X := TopCat.of (show Set (TangentBundle I2 (Σ₀)) from (originalSigmaExponentialPair x d n raw).V))
    (fun v => v.val.snd ≠ 0)

noncomputable def originalSigmaAmbientNativePairIso :
    normalTubePair (Y) (T) ≅ originalSigmaNativeTubePair x d n raw := by
  let D := originalSigmaExponentialPair x d n raw
  change tubeDiagonalPair (T) ≅ originalSigmaNativeTubePair x d n raw
  apply TopPair.ofSubsetIso (nativeTubeHomeomorph D).symm
  intro q
  have h : ((nativeTubeHomeomorph D).symm q).val.val = q.val :=
    congrArg Subtype.val ((nativeTubeHomeomorph D).apply_symm_apply q)
  change (q.val.1 ≠ q.val.2) ↔
    ((nativeTubeHomeomorph D).symm q).val.val.2 ≠
      ((nativeTubeHomeomorph D).symm q).val.val.1
  rw [h]
  exact ne_comm

noncomputable def originalSigmaTubeTangentPairIso :
    normalTubePair (Y) (T) ≅ originalSigmaRestrictedTangentPair x d n raw :=
  (originalSigmaAmbientNativePairIso x d n raw).trans
    (DG03.globalPunctureIso (originalSigmaExponentialPair x d n raw)
      (originalSigmaMetric x d n raw).metric_smooth
      (originalSigmaMetric x d n raw).metric_symm
      (originalSigmaMetric x d n raw).metric_pos)

noncomputable def originalSigmaRestrictedTangentInclusion :
    originalSigmaRestrictedTangentPair x d n raw ⟶ originalSigmaTangentPair x d n raw :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (fun v hv => hv)

noncomputable def originalSigmaTubeToTangentPair :
    normalTubePair (Y) (T) ⟶ originalSigmaTangentPair x d n raw :=
  (originalSigmaTubeTangentPairIso x d n raw).hom ≫ originalSigmaRestrictedTangentInclusion x d n raw

noncomputable def originalSigmaTubeThomClass :
    (normalTubePair (sigmaTop x d n raw) (originalSigmaTube x d n raw)).singularCohomology
      coeff ℚ coeff 2 :=
  (TopPair.singularCohomologyMap (originalSigmaTubeToTangentPair x d n raw) 2).hom
    (originalSigmaTangentClass x d n raw)

#print axioms coOrientation
#print axioms originalSigmaTangentPair
#print axioms originalSigmaModelClassAtRank
#print axioms originalSigmaTangentClassAtRank
#print axioms originalSigmaTangentClass
#print axioms originalSigmaTangentClass_positive_coordinates
#print axioms originalSigmaNativeTubePair
#print axioms originalSigmaRestrictedTangentPair
#print axioms originalSigmaAmbientNativePairIso
#print axioms originalSigmaTubeTangentPairIso
#print axioms originalSigmaRestrictedTangentInclusion
#print axioms originalSigmaTubeToTangentPair
#print axioms originalSigmaTubeThomClass

end Knot036.Two
