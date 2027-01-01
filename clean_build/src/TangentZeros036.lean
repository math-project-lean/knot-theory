import CrossInduction036
import TwoThom036
import TwoLog036
import TwoLinear036
import TwoGauge036
import TwoOrientation036
import PlaneThom036
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import InversePath036
import PointSplit036
import SlidePoint036
import TwoLinearAction036
import ModelPairing036
import ThomSign036
import EvalT036
import ZeroPatch036
import ScaledDerivative036
import PatchIndex036
import SectionPath036
import TangentEvaluation036
import PositiveChart036
import MapEvaluation036
import AbsolutePair036
import DiagonalRestrict036
import DiagonalNumber036
import CastTwo036
import RationalAbs036
import AbsRead036
import CastRead036
import UnitCup036
import SurfaceRep036
import ClassEquivalence036
import RawTests036
import RationalReps036
import MiddleSign036
import MiddleTrace036
import RawTest036
import RawSquare036
import SquareLaws036
import TopLine036
import TopTest036
import GridTests036
import TraceTerms036
import PureTerms036
import TraceInduction036
import SurfaceJoin036
import SurfaceRays036
import ChartRay036
import ChangeMark036
import ChartProductDet036
import SurfaceMarks036
import SameSquare036
import DiagonalRaw036
import TestDiagonal036
import TestTrace036
import EulerTrace036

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



local notation "XX" => (Srg)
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
local notation "form2" => originalSigmaOrientation x d n raw
local notation "Θ2" => originalSigmaTangentClass x d n raw
local notation "Θt" => originalSigmaTubeThomClass x d n raw
open Knot036.Chart TE09ActualTangent P040DG11
local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)
local instance : InnerProductSpace ℝ TE09.Plane := inferInstanceAs (InnerProductSpace ℝ Axis2)

local instance : ChartedSpace TE09.Plane (Srg) := originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,TE09.Plane) ∞ (Srg) :=
  originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
variable (hn : 0 < n) (D7 : GG07Data x d n raw hn)
local notation "A₂" => TE09ActualTangent.baseAtlas x d n raw hn D7
local notation "D₂" => TE09Applications.tangent x d n raw hn D7
local notation "F₂" => originalSigmaFundamentalClass x d n raw
local notation "TM₂" => TangentBundle I2 (Srg)
local notation "Z₂" => lowerZero (Srg)
local notation "bas₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "AC" => fixed_atlas x d n raw hn D7
local notation "DC" => fixed_section x d n raw hn D7
local notation "Vf" => TE09.tangentSectionMap (DC).sectionValue
theorem signed_tangent_zero :
    let V := fixed_section x d n raw hn D7
    letI : Fintype ↥V.Z := V.finite_zeros.fintype
    (∑ z : ↥V.Z, (SignType.sign (V.verticalDerivative z).det : ℤ)) = 0 := by
  let V := fixed_section x d n raw hn D7
  letI : Fintype ↥V.Z := V.finite_zeros.fintype
  have h := (te_diagonal_int x d n raw hn D7).symm.trans (euler_trace x d n raw)
  apply (Int.cast_injective (α:=ℚ))
  rw [Int.cast_zero]
  k036_done h
#print axioms signed_tangent_zero
end Knot036.Two
end
