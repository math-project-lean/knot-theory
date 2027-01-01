import NeckSurjective
import K036SelectedIncomingFields
import SurfaceMarks036
import SurfaceRays036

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
open TE01 TE06 TE03.OriginalSurface
local notation "Op" => (TE01.actualSurfacePacket x d n raw).orientation
local notation "cP" => TE01.surfaceFundamentalClass x d n raw
local notation "cQ" => originalSigmaFundamentalClass x d n raw
local notation "sP" => surfaceSquareClass x d n raw
local notation "sQ" => (originalTE06PositiveProduct x d n raw).productClass
local notation "ΩP" => TE01.actualSurfacePacket x d n raw


theorem same_positive (p : (Srg)) (w : Fin 2 → E2) :
    0 < (originalSigmaOrientation x d n raw).topForm p w ↔
    0 < (ΩP).orientation.topForm p w :=
  packet_rays x d n raw (ΩP) p w

theorem same_surface_class : (cQ) = (cP) := by
  apply originalSigma_homology2_ext x d n raw
  intro p
  have h := equal_surface_marks (M:=(Srg)) (coOrientation x d n raw) (Op) p
    (same_positive x d n raw p)
  have a := originalSigmaFundamentalClass_positive x d n raw p
  have b := TE01.OriginalSurfacePacket.point_readback (ΩP) p
  k036_done a.trans (h.trans b.symm)

def physical_square : AbsoluteH ((Y) × (Y)) 4 := by k036_done (sP)

attribute [local implicit_reducible] TE03.OriginalSurface.SurfaceProduct TE03.OriginalSurface.SigmaTop
local instance : T2Space ↥(SurfaceProduct x d n raw) := by
  k036_done (show T2Space ((Srg) × (Srg)) from inferInstance)

theorem same_square_class : (sQ) = physical_square x d n raw := by
  apply originalSigmaProductClass_ext x d n raw
  intro p
  have a := TE06OriginalPositiveProduct.positive (originalTE06PositiveProduct x d n raw) p
  let q : SurfaceProduct x d n raw := by k036_done p
  have b := surfaceSquareClass_original_positive x d n raw q
  have h := equal_product_marks (M:=(Srg)) (coOrientation x d n raw) (Op) p
    (same_positive x d n raw) (originalSigmaPositiveProductChart_mem x d n raw p)
    (surfacePositiveProductChart_source x d n raw q)
  have hq := read_primitive («E»:=EuclideanSpace ℝ (Fin 4)) 4 PD04.literalFourClass
    (originalSigmaPositiveProductChart x d n raw)
    (originalSigmaPositiveProductChart_mem x d n raw) p
  have hp := mark_four (surfacePositiveProductChart x d n raw)
    (surfacePositiveProductChart_source x d n raw) q
  refine Eq.trans a ?_
  refine Eq.trans hq ?_
  refine Eq.trans h ?_
  k036_done hp.symm.trans b.symm
#print axioms same_positive
#print axioms same_surface_class
#print axioms physical_square
#print axioms same_square_class
end Knot036.Two
end
