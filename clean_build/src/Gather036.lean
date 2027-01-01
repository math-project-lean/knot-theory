import ViewColour036
import DeckSmooth036
import PositiveQuotient036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

open P043LocalQuotientAtlas
open P037OriginalFlat
variable [T2Space M] {n : ℕ} {ι : Type u} {X : Type u} [TopologicalSpace X]
  (C : ι → Patch M) (base : ZMod n → Diffeomorph (eu) (eu) M M ∞)
  (D : CoverData (eu) C base X)
local notation "A" => P043LocalQuotientAtlas.atlas (eu) C base D
local notation "J" => P043LocalQuotientAtlas.Arrow (ι:=ι) (n:=n)
local notation "ds" => changeMap (eu) C base
local notation "dl" => changeDerivative (eu) C base

open NativeCompactCore
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {B' : NativeAdjointData (P043LocalQuotientAtlas.atlas (eu) C base D) (fun _ => W)}
  (L : W →L[ℝ] ℂ) (χ : ZMod n → ℂ) (hχ : χ 0 = 1)
  (hL : ∀ (a : P043LocalQuotientAtlas.Arrow (ι:=ι) (n:=n)) (z : Plane) (v : W),
    L (B'.transition a z v) = χ a.shift * L v)
include hL hχ

theorem gather_one (R : NativeOrderedTensorData (A) (fun _ => W) B' 1)
    (s : ι → Plane → NativeOrdered 4 1 W)
    (hs : ∀ i, ContDiffOn ℝ ∞ (s i) (C i).target)
    (hc : Compatible (A) (fun _ => NativeOrdered 4 1 W) R.toNativeLinearTransport s) :
    ∃ b : NForm M 1, (∀ i z, z ∈ (C i).target → coord (C i) b.val z = view1 L (s i z)) ∧
      ∀ l, pb (base l).contMDiff 1 b = χ l • b := by
  apply from_deck C base D (fun i z => view1 L (s i z)) χ hχ
    (fun i => (view1 L).contDiff.comp_contDiffOn (hs i))
  intro l i j z hz v
  let a : J := ⟨i,j,l⟩
  have he : s j ((ds) l i j z) = R.overlap a z (s i z) := hc.2 a z hz
  rw [view1_value,view1_value,he]
  refine (congrArg L (R.overlap_apply a z hz (s i z) ((dl) l i j z ∘ v))).trans ?_
  rw [hL]
  have hv : (fun m => ((A).derivative a z).symm (((dl) l i j z ∘ v) m)) = v := by
    funext m
    exact ((dl) l i j z).symm_apply_apply _
  rw [hv]; rfl

theorem gather_two (R : NativeAlternatingTensorData (A) (fun _ => W) B' 2)
    (s : ι → Plane → NativeAlternating 4 2 W)
    (hs : ∀ i, ContDiffOn ℝ ∞ (s i) (C i).target)
    (hc : Compatible (A) (fun _ => NativeAlternating 4 2 W) R.toNativeLinearTransport s) :
    ∃ b : NForm M 2, (∀ i z, z ∈ (C i).target → coord (C i) b.val z = view2 L (s i z)) ∧
      ∀ l, pb (base l).contMDiff 2 b = χ l • b := by
  apply from_deck C base D (fun i z => view2 L (s i z)) χ hχ
    (fun i => (view2 L).contDiff.comp_contDiffOn (hs i))
  intro l i j z hz v
  let a : J := ⟨i,j,l⟩
  have he : s j ((ds) l i j z) = R.overlap a z (s i z) := hc.2 a z hz
  rw [view2_value,view2_value,he]
  refine (congrArg L (R.overlap_apply a z hz (s i z) ((dl) l i j z ∘ v))).trans ?_
  rw [hL]
  have hv : (fun m => ((A).derivative a z).symm (((dl) l i j z ∘ v) m)) = v := by
    funext m
    exact ((dl) l i j z).symm_apply_apply _
  rw [hv]; rfl

theorem gather_zero (R : NativeOrderedTensorData (A) (fun _ => W) B' 0)
    (s : ι → Plane → W)
    (hs : ∀ i, ContDiffOn ℝ ∞ (s i) (C i).target)
    (hc : Compatible (A) (fun _ => NativeOrdered 4 0 W) R.toNativeLinearTransport
      (fun i z => (continuousMultilinearCurryFin0 ℝ Plane W).symm (s i z))) :
    ∃ b : NForm M 0, (∀ i z, z ∈ (C i).target → coord (C i) b.val z = view0 L (s i z)) ∧
      ∀ l, pb (base l).contMDiff 0 b = χ l • b := by
  apply from_deck C base D (fun i z => view0 L (s i z)) χ hχ
    (fun i => (view0 L).contDiff.comp_contDiffOn (hs i))
  intro l i j z hz v
  let a : J := ⟨i,j,l⟩
  have he : (continuousMultilinearCurryFin0 ℝ Plane W).symm (s j ((ds) l i j z)) =
      R.overlap a z ((continuousMultilinearCurryFin0 ℝ Plane W).symm (s i z)) := hc.2 a z hz
  let t := fun r : NativeOrdered 4 0 W => r Fin.elim0
  have hr := congrArg t he
  unfold t at hr
  have hee := hr.trans (R.overlap_apply a z hz _ Fin.elim0)
  change s j ((ds) l i j z) = B'.transition a z (s i z) at hee
  rw [view0_value,view0_value,hee,hL]

#print axioms gather_one
#print axioms gather_two
#print axioms gather_zero
end Knot036.Tail
end
