import NormalCover036
import PostedDerivative
import OutgoingWindow
import InversePath036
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

noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Knot036.Chart DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
open KnotHolonomy.Dots.SharedGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local notation "I₂" => 𝓘(ℝ, TE09.Plane)
variable {M : Type} [TopologicalSpace M] [ChartedSpace TE09.Plane M]
  [IsManifold I₂ ∞ M]
local notation "TM" => TangentBundle I₂ M

def lowerZero (X : Type) [TopologicalSpace X] [ChartedSpace TE09.Plane X] :
    Set (TangentBundle I₂ X) := {w | w.snd = 0}

def lift_plane (a : TE09.SmoothBaseChart M) (p : M) : planeModelPair ⟶ PD05.supportPair (lowerZero M) :=
  (tag_back a p).complZeroPairIso.hom ≫ TauCeti.fiberThomPairMap TE09.Plane (TangentSpace I₂) p

def slide_point
    (a : TE09.SmoothBaseChart M) (p : M) (hp : p ∈ a.val.source)
    (Z : Set M) (f : C(M,TM)) (hf : MapsTo f Zᶜ (lowerZero M)ᶜ)
    (i : C(Axis2,M)) (hit : ∀ w, i w ∈ Z ↔ w = 0)
    (q : C(Axis2,Axis2)) (hq : MapsTo q ({(0:Axis2)}ᶜ) ({(0:Axis2)}ᶜ))
    (hr : ∀ v, f (i v) = ⟨i v, tag_back a (i v) (q v)⟩)
    (hi : ∀ v, i v ∈ a.val.source)
    (ht : let e : OpenPartialHomeomorph M Axis2 := a.val
          ∀ v (t : unitInterval), (1-(t:ℝ)) • e (i v) + (t:ℝ) • e p ∈ e.target) :
    TopPair.Homotopy
      (pointParamPair Z 0 i hit ≫ supportMapPair Z (lowerZero M) f hf)
      (TopPair.ofSubsetMap (TopCat.ofHom q) hq ≫ lift_plane a p) := by
  let e : OpenPartialHomeomorph M Axis2 := a.val
  let u : unitInterval × Axis2 → Axis2 := fun z =>
    (1-(z.1:ℝ)) • e (i z.2) + (z.1:ℝ) • e p
  let v : unitInterval × Axis2 → Axis2 := fun z => q z.2
  have hc : Continuous (fun z : unitInterval × Axis2 => (z.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hd : Continuous (fun z => e (i z)) := e.continuousOn.comp_continuous i.continuous hi
  have hu : Continuous u :=
    ((continuous_const.sub hc).smul (hd.comp continuous_snd)).add (hc.smul continuous_const)
  have hv : Continuous v := q.continuous.comp continuous_snd
  let l : C(Axis2,TM) := f.comp i
  let r : C(Axis2,TM) := ⟨fun z => ⟨p,tag_back a p (q z)⟩,
      (FiberBundle.totalSpaceMk_isInducing TE09.Plane (TangentSpace I₂) p).continuous.comp
        ((tag_back a p).continuous.comp q.continuous)⟩
  let H : l.Homotopy r := {
    toFun := fun z => ⟨e.symm (u z), tag_back a (e.symm (u z)) (v z)⟩
    continuous_toFun := inverse_path a u v hu hv (fun z => ht z.2 z.1)
    map_zero_left := by
      intro z
      have h₀ : e.symm (u (0,z)) = i z := by simpa [u] using e.left_inv (hi z)
      exact (congrArg (fun y => (⟨y,tag_back a y (q z)⟩ : TM)) h₀).trans (hr z).symm
    map_one_left := by
      intro z
      have h₁ : e.symm (u (1,z)) = p := by simpa [u] using e.left_inv hp
      exact congrArg (fun y => (⟨y,tag_back a y (q z)⟩ : TM)) h₁ }
  have haway (t : unitInterval) (z : Axis2) (hz : z ∈ ({(0:Axis2)}ᶜ : Set Axis2)) :
      H (t,z) ∈ (lowerZero M)ᶜ := by
    let y := e.symm (u (t,z))
    change tag_back a y (q z) ≠ 0
    exact fun eq => hq hz ((tag_back a y).injective (eq.trans (map_zero _).symm))
  k036_done TopPair.ofSubsetHomotopy (X:=TopCat.of Axis2) (Y:=TopCat.of (TM))
    (B:={0}ᶜ) (B':=(lowerZero M)ᶜ) (g₀:=TopCat.ofHom l) (g₁:=TopCat.ofHom r) H haway
#print axioms lowerZero
#print axioms lift_plane
#print axioms slide_point
end Knot036.Two
end
