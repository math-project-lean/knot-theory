import ScaledDerivative036
import ZeroPatch036
import OutgoingRetainedBand
import TwinSquare
import OrdinarySlots
import TwoOrientation036
import ModelPairing036
import TwoLinearAction036
import SlidePoint036
import SectionPath036
import PointSplit036
import TwoThom036
import TwoLinear036
import BallAngles036

universe uRaw36
noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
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
local notation "bas₂" => EuclideanSpace.basisFun (Fin 2) ℝ
def fixed_atlas (_h : 0<n) (_g : GG07Data x d n raw _h) : TE09.PositiveBaseAtlas (Srg) := by
  k036_done TE09ActualTangent.baseAtlas x d n raw _h _g
local notation "AC" => fixed_atlas x d n raw hn D7
def fixed_section : TE09Data (AC).tangentAtlas := by
  k036_done TE09Applications.tangent x d n raw hn D7

theorem te_positive (i : (AC).Index) (y : (Srg)) (hy : y ∈ ((AC).chart i).val.source) :
    0 < ((AC).chart i).volume (coOrientation x d n raw) y := by
  let a : TE09.SmoothBaseChart (Srg) := (AC).chart i
  have h := positive_chart_original_ray x d n raw hn D7 (by k036_done i) (by k036_done y) (by k036_done hy)
  have h' := originalSigmaOrientation_ray x d n raw y
    (fun j => tag_back a y ((bas₂) j))
  apply h'.mpr
  k036_done h

theorem te_fundamental (i : (AC).Index) (y : (Srg))
    (hy : y ∈ ((AC).chart i).val.source) :
    (absoluteRestriction (Y) 2 {y}).hom (F₂) =
      chartPointClass 2 ((AC).chart i).val y hy PD04.literalPlaneTwo := by
  have h := @P040CT08.positive_smooth_chart_point_class (Srg) _ _ _ _
    (coOrientation x d n raw) ((AC).chart i) y hy (te_positive x d n raw hn D7 i y hy)
  have hF := originalSigmaFundamentalClass_positive x d n raw y
  k036_done Eq.trans hF h.symm

theorem te_coefficient (i : (AC).Index) (y : (Srg))
    (hy : y ∈ ((AC).chart i).val.source) :
    (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (lift_plane ((AC).chart i) y) 2).hom (Θ2) = planeNormalizedClass := by
  let L : E2 ≃L[ℝ] TangentSpace I2 y := tag_back ((AC).chart i) y
  have hT := originalSigmaTangentClass_positive_coordinates x d n raw y L
    (te_positive x d n raw hn D7 i y hy)
  have hi : L.complZeroPairIso.hom ≫ L.symm.complZeroPairIso.hom = 𝟙 (@TopPair.ofSubset (TopCat.of (E2)) ({(0:E2)}ᶜ)) := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro v
    exact L.symm_apply_apply v
  have he := congrArg (fun f =>
    TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) f 2) hi
  rw [TopPair.singularCohomologyMap_comp,TopPair.singularCohomologyMap_id] at he
  change (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
    (L.complZeroPairIso.hom ≫ TauCeti.fiberThomPairMap E2 (TangentSpace I2) y) 2).hom (Θ2) = _
  rw [TopPair.singularCohomologyMap_comp,ModuleCat.comp_apply,hT]
  exact ConcreteCategory.congr_hom he planeNormalizedClass
#print axioms fixed_atlas
#print axioms fixed_section
#print axioms te_positive
#print axioms te_fundamental
#print axioms te_coefficient
end Knot036.Two
end
