import FiniteBranch036
import ProjectedHomotopy036
import NeutralStrip036
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import SC25CenteredCubeGeometry
import CutAtlas036
import KernelCount036
import RestoreCore036
import PointPDE036
import SmoothHarmonic036
import FlatTargetPosting036
import FlatPostedDerivative036
import RetainedLift
import FlatSourceMatch036
import FlatClosedSourceFrame036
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
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
    (E : E4 ≃L[ℝ] N.Model) (F : InvariantForm N 4 → ℝ)

def value (a : InvariantForm N 4) (i : N.Chart) (z : N.Model) : ℝ :=
  (a.coefficient i z (fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j)))).re

def NN (a : InvariantForm N 4) : Prop :=
  ∀ i z, z ∈ N.domain i → 0 ≤ value (N:=N) E a i z

def Inside (U : Set M) (a : InvariantForm N 4) : Prop :=
  ∀ i z, z ∈ N.domain i → N.projection i z ∉ U → a.coefficient i z = 0

def Good (p : M) : Prop :=
  ∃ U ∈ 𝓝 p, ∀ a : InvariantForm N 4, NN (N:=N) E a → Inside U a → 0 ≤ F a

def ReadBox (i : N.Chart) (z : N.Model) (m : ℝ) : Prop :=
  ∃ U ∈ 𝓝 (N.projection i z), ∀ a : InvariantForm N 4, NN (N:=N) E a → Inside U a →
    0 ≤ m * F a ∧ (0 < value (N:=N) E a i z → 0 < m * F a)

def SmoothScalar (N : NativeAtlasData M) (χ : M → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (χ ∘ N.projection i) (N.domain i)

def weight (χ : M → ℝ) (hs : SmoothScalar N χ) (a : InvariantForm N 4) :
    InvariantForm N 4 :=
  .mk (fun i z => χ (N.projection i z) • a.coefficient i z)
    (fun i => (hs i).smul (a.smooth i))
    (fun i g z hz => by
      rw [N.deck_projection i g z hz, ← a.deck_invariant i g z hz]
      rfl)
    (fun α z hz => by
      rw [N.arrow_projection α z hz, ← a.arrow_invariant α z hz]
      rfl)

theorem value_weight (χ : M → ℝ) (hs : SmoothScalar N χ)
    (a : InvariantForm N 4) (i : N.Chart) (z : N.Model) :
    value (N:=N) E (weight χ hs a) i z = χ (N.projection i z) * value (N:=N) E a i z := by
  change Complex.reCLM (χ (N.projection i z) • a.coefficient i z
    (fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j)))) = _
  rw [map_smul]
  rfl

theorem Inside.mono {U V : Set M} {a : InvariantForm N 4}
    (h : Inside U a) (hUV : U ⊆ V) : Inside V a :=
  fun i z hz hn => h i z hz (mt (@hUV _) hn)

#print axioms value
#print axioms NN
#print axioms Inside
#print axioms Good
#print axioms ReadBox
#print axioms SmoothScalar
#print axioms weight
#print axioms value_weight
#print axioms Inside.mono
end Knot036.Box
end
