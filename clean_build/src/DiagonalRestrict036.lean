import K036PhysicalReturn
import CutResidual
import FrozenContinuous
import PulseShift
import AbsolutePair036
import NeutralFourier036
import PlaneThom036
import MapEvaluation036

universe uRaw36
noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold

namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing
open Geometry.GP01 Geometry.GP02 Geometry.GP03
open GC02 GC03 GC04 GC05 GC06 GC07 DG01 DG01.RationalCap DG02 DG07 P040DG03
open P040Sigma
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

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



local notation "E2" => (EuclideanSpace ℝ (Fin 2))
local notation "I2" => 𝓘(ℝ,E2)
local notation "Y" => P040Sigma.sigmaTop x d n raw
local instance : ChartedSpace E2 (Srg) := originalSigmaChartedSpace x d raw.completion
local instance : IsManifold I2 ∞ (Srg) := originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : IsManifold I2 1 (Srg) := (show IsManifold I2 ∞ (Srg) from inferInstance).of_le (by simp)
local instance : IsManifold I2 1 (SgT) := (show IsManifold I2 ∞ (SgT) from inferInstance).of_le (by simp)

local instance : TopologicalSpace (PD04.V 2) := inferInstanceAs (TopologicalSpace E2)
local instance : IsManifold 𝓘(ℝ,PD04.V 2) 1 (Srg) :=
  (show IsManifold 𝓘(ℝ,PD04.V 2) ∞ (Srg) from inferInstance).of_le (by simp)
local instance : TopologicalSpace ↥(originalSigmaExponentialPair x d n raw).V :=
  inferInstanceAs (TopologicalSpace ↥(show Set (TangentBundle I2 (Srg)) from (originalSigmaExponentialPair x d n raw).V))

local instance : TopologicalSpace (TangentBundle 𝓘(ℝ,PD04.V 2) (Srg)) :=
  inferInstanceAs (TopologicalSpace (TangentBundle I2 (Srg)))
local instance : ChartedSpace E2 (PD04.V 2) := inferInstanceAs (ChartedSpace E2 E2)
local instance (v : Srg) : Zero (TangentSpace 𝓘(ℝ,PD04.V 2) v) := inferInstanceAs (Zero E2)

open PD05 PD06 P040SigmaModel
local notation "tube2" => originalSigmaTube x d n raw
local notation "Θ2" => originalSigmaTangentClass x d n raw
local notation "F₂" => originalSigmaFundamentalClass x d n raw
local notation "Dt" => diagonal_two x d n raw
local notation "DD" => originalSigmaAmbientThomClass x d n raw (Dt)
local notation "Dia" => diagonalSupport (Y)
local notation "UT" => originalSigmaExponentialPair x d n raw
local notation "TZ" => TopCat.of (TangentBundle I2 (Srg))
local notation "B₂" => ({v : TangentBundle I2 (Srg) | v.snd = 0})

def diagonalMap (X : TopCat.{0}) : C(X,TopCat.of (X × X)) :=
  ⟨fun y => (y,y),continuous_id.prodMk continuous_id⟩

def tubeMap : C((Y),↥(tube2)) where
  toFun p := ⟨(p,p),originalSigmaTube_diagonal x d n raw p⟩
  continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _

def tubeArrow : supportPair (univ : Set (Y)) ⟶ tubeDiagonalPair (tube2) :=
  TopPair.ofSubsetMap (X:=(Y)) («Y»:=TopCat.of ↥(tube2))
    (TopCat.ofHom (tubeMap x d n raw)) (fun z hz => (hz (mem_univ z)).elim)

theorem diagonal_factor : fullP (diagonalMap (Y)) (Dia) =
    tubeArrow x d n raw ≫ tubeToDiagonalPair (Y) (tube2) := by
  apply TopPair.hom_ext_of_fst
  rfl

theorem tube_log_zero (p : (Srg)) :
    ((UT).pair ((nativeTubeHomeomorph (UT)).symm (tubeMap x d n raw p))).val =
      (⟨p,0⟩ : TangentBundle I2 (Srg)) := by
  let q := (nativeTubeHomeomorph (UT)).symm (tubeMap x d n raw p)
  have hv : q.val.val = (p,p) :=
    congrArg Subtype.val ((nativeTubeHomeomorph (UT)).apply_symm_apply (tubeMap x d n raw p))
  have hb := congrArg (fun a : TangentBundle I2 (Y) => a.proj) ((UT).native_log q)
  change ((UT).pair q).val.proj = q.val.val.1 at hb
  rw [hv] at hb
  have hz := (DG03.global_zero_iff (UT)
    (originalSigmaMetric x d n raw).metric_smooth
    (originalSigmaMetric x d n raw).metric_symm
    (originalSigmaMetric x d n raw).metric_pos q).mpr (by rw [hv])
  apply TotalSpace.ext hb
  exact heq_of_eq hz

theorem zero_factor (g : C((Y),(TZ))) (hg : ∀ y, g y = ⟨y,0⟩) :
    fullP g (B₂) = tubeArrow x d n raw ≫ originalSigmaTubeToTangentPair x d n raw := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro y
  k036_done (hg y).trans (tube_log_zero x d n raw y).symm

theorem diagonal_restrict (g : C((Y),(TZ))) (hg : ∀ y, g y = ⟨y,0⟩) :
    atTwo (diagonalMap (Y)) (Dia) (DD) (F₂) = atTwo g (B₂) (Θ2) (F₂) := by
  refine atTwo_agree _ _ _ _ _ _ _ (tubeDiagonalPair (tube2)) (tubeArrow x d n raw)
    (tubeToDiagonalPair (Y) (tube2)) (originalSigmaTubeToTangentPair x d n raw)
    (diagonal_factor x d n raw) (zero_factor x d n raw g hg) ?_
  k036_done (originalSigmaAmbientThomClass_restrict x d n raw (Dt)).trans
    (diagonal_two_read x d n raw)
#print axioms diagonalMap
#print axioms tubeMap
#print axioms tubeArrow
#print axioms diagonal_factor
#print axioms tube_log_zero
#print axioms zero_factor
#print axioms diagonal_restrict
end Knot036.Two
end
