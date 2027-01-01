import P040SigmaTE12Call
import PairSign036
import SplittingColumns036
import P040NE02SignedCount
import NativeGradient
import RadialPositive
import RadialMetric
import ZeroTags036
import CapGMatch
import PartialZero
import EndZone
import ReverseMatched
import SelectedOutput
import SectionCoordinates036
import ChartCoefficient036
import OutgoingPosting
import FullEndStar
import NativePack
import ReadOperator
import IncomingPosting
import RegularDetection
import RegularEndExtension
import ZeroEnergy
import DualOnCover
import CylinderHodgeInverse
import PhysicalTrace
import OrdinaryFirst
import CylinderRanks
import AddedFirst
import CenterDerivative036
import CapCoefficients
import AllRanks
import PhysicalQuadrant
import PhysicalCapEnergy
import FixedInverse036
import EndRawFirst
import AddedStar

noncomputable section

open Set Function Filter Manifold IsManifold Bundle
open scoped Topology ContDiff Manifold

namespace Knot036.Two
open Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : NormedAddCommGroup TE09.Plane :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))
local instance : NormedSpace ℝ TE09.Plane :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : FiniteDimensional ℝ TE09.Plane :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : CompleteSpace TE09.Plane :=
  inferInstanceAs (CompleteSpace (EuclideanSpace ℝ (Fin 2)))

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, TE09.Plane)
local notation "Ie" => 𝓘(ℝ,E2)
set_option maxHeartbeats 1600000
theorem inverse_path {M X : Type} [TopologicalSpace M] [ChartedSpace TE09.Plane M]
    [IsManifold I2 ∞ M] [TopologicalSpace X] (a : TE09.SmoothBaseChart M)
    (u v : X → E2) (hu : Continuous u) (hv : Continuous v)
    (ht : ∀ x, u x ∈ a.val.target) :
    let e : OpenPartialHomeomorph M E2 := a.val
    Continuous (fun x =>
      (⟨e.symm (u x), tag_back a (e.symm (u x)) (v x)⟩ : TangentBundle I2 M)) := by
  letI : ChartedSpace E2 M := inferInstanceAs (ChartedSpace TE09.Plane M)
  let e : OpenPartialHomeomorph M E2 := a.val
  let J (x : X) : TangentBundle Ie E2 := ⟨u x,v x⟩
  have hUV : Continuous (fun x => ((u x,v x) : ModelProd E2 E2)) := hu.prodMk hv
  have hJ : Continuous J := (tangentBundleModelSpaceHomeomorph Ie).symm.continuous.comp hUV
  let T := tangentMapWithin Ie I2 (e.symm : E2 → M) e.target
  have ha : e ∈ IsManifold.maximalAtlas I2 ∞ M := a.2
  have hg : ContMDiffOn Ie I2 ∞ (e.symm : E2 → M) e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (I := I2) (e := e) ha
  have hT : ContMDiffOn (Ie).tangent (I2).tangent ∞ T
      {q : TangentBundle Ie E2 | q.proj ∈ e.target} :=
    hg.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_target.uniqueMDiffOn
  have hComp : Continuous (fun x => T (J x)) :=
    hT.continuousOn.comp_continuous hJ (fun x => ht x)
  refine hComp.congr ?_
  intro x
  let y := e.symm (u x)
  have hy : y ∈ e.source := e.map_target (ht x)
  have hBack : e y = u x := e.right_inv (ht x)
  have hFrame : (show E2 →L[ℝ] TangentSpace I2 y from (a.tangentFrame y).symm.toContinuousLinearMap) =
      (show E2 →L[ℝ] TangentSpace I2 y from mfderiv Ie I2 e.symm (u x)) := by
    have hz : (show E2 →L[ℝ] TangentSpace I2 y from (a.tangentFrame y).symm.toContinuousLinearMap) =
        (show E2 →L[ℝ] TangentSpace I2 y from mfderiv Ie I2 e.symm (e y)) := a.tangentFrame_symm_eq hy
    rw [hBack] at hz
    exact hz
  change (⟨y,mfderivWithin Ie I2 e.symm e.target (u x) (v x)⟩ : TangentBundle I2 M) =
    ⟨y,tag_back a y (v x)⟩
  rw [mfderivWithin_of_isOpen e.open_target (ht x)]
  exact congrArg (fun L : E2 →L[ℝ] TangentSpace I2 y =>
    (⟨y,L (v x)⟩ : TangentBundle I2 M)) hFrame.symm

#print axioms inverse_path
end Knot036.Two
end
