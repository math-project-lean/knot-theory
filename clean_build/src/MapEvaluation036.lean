import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import PositiveChart036
import TwoGauge036
import TangentEvaluation036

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
local notation "Θ2" => originalSigmaTangentClass x d n raw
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
local notation "F₂" => originalSigmaFundamentalClass x d n raw
local notation "TM₂" => TangentBundle I2 (Srg)
local notation "Z₂" => lowerZero (Srg)
local notation "AC" => fixed_atlas x d n raw hn D7
local notation "DC" => fixed_section x d n raw hn D7

noncomputable def te_map (hn : 0<n) (D7 : GG07Data x d n raw hn) :
    C((Srg),TangentBundle I2 (Srg)) := by
  refine ⟨TE09.tangentSectionMap (fixed_section x d n raw hn D7).sectionValue,?_⟩
  letI : ChartedSpace TE09.Plane (GP031050.OriginalSigma x d raw.completion) :=
    GP031050.originalSigmaChartedSpace x d raw.completion
  letI : IsManifold 𝓘(ℝ,TE09.Plane) ∞ (GP031050.OriginalSigma x d raw.completion) :=
    (GP031067.actual_closed_surface_law x d n raw).2.1
  k036_done (TE09ActualTangent.tangent_section_smooth x d n raw hn D7
    (TE09Applications.tangent x d n raw hn D7).sectionValue
    (TE09Applications.tangent x d n raw hn D7).smooth).continuous

local notation "ft" => te_map x d n raw hn D7
theorem te_map_value (y : (Srg)) : (ft) y = ⟨y,(DC).sectionValue y⟩ := rfl

theorem te_actual :
    letI : Fintype ↥(DC).Z := (DC).finite_zeros.fintype
    evalT (M := (Srg)) (Θ2) ((PD06.absoluteRestriction (TopCat.of (TM₂)) 2 (Z₂)).hom
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (ft))) 2).hom (F₂))) =
      ∑ z : ↥(DC).Z, ((SignType.sign ((DC).verticalDerivative z).det : ℤ):ℚ) := by
  k036_done tangent_evaluation (M:=(Srg)) (Θ2) (AC) (DC) (ft) (te_map_value x d n raw hn D7)
    (F₂) (te_fundamental x d n raw hn D7) (te_coefficient x d n raw hn D7)
#print axioms te_map
#print axioms te_map_value
#print axioms te_actual
end Knot036.Two
end
