import ViewColour036
import TopLocal036
import PullPower036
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
  (R : NativeAlternatingTensorData (P043LocalQuotientAtlas.atlas (eu) C base D) (fun _ => W) B' 2)
  (T : ℂ →L[ℝ] W)
  (χ : ZMod n → ℂ)
local notation "Alt" => fun _ : ι => NativeAlternating 4 2 W
local notation "KT" => Core (A) (Alt) R.toNativeLinearTransport

def embed2 (a : NForm M 2) (i : ι) : Plane → NativeAlternating 4 2 W :=
  (C i).target.indicator fun z => T.compContinuousAlternatingMap (coord (C i) a.val z)

theorem embed2_at (a : NForm M 2) (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    embed2 C T a i z = T.compContinuousAlternatingMap (coord (C i) a.val z) :=
  indicator_of_mem hz _

theorem embed2_smooth (a : NForm M 2) (i : ι) :
    ContDiffOn ℝ ∞ (embed2 C T a i) (C i).target :=
  (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ Plane ℂ W (Fin 2) T).contDiff).comp_contDiffOn (coord_smooth a (C i))).congr (embed2_at C T a i)

theorem embed2_transform (a : NForm M 2) (h : ∀ l, pb (base l).contMDiff 2 a = χ l • a)
    (l : ZMod n) (i j : ι) (z : Plane) (hz : z ∈ ((ds) l i j).source)
    (t : W ≃L[ℝ] W) (ht : ∀ w, t (T w) = T (χ l * w))
    (v : Fin 2 → Plane) :
    embed2 C T a j ((ds) l i j z) v =
      t (embed2 C T a i z (fun k => ((dl) l i j z).symm (v k))) := by
  obtain ⟨hi,hj⟩ := (change_source _ _ _ _ _ _ _).mp hz
  have hj' : (ds) l i j z ∈ (C j).target := (C j).toPartialEquiv.map_source hj
  let u := fun k => ((dl) l i j z).symm (v k)
  have hu : (dl) l i j z ∘ u = v := funext fun k => ((dl) l i j z).apply_symm_apply (v k)
  have he := deck_values C base a χ h l i j z hz u
  rw [hu] at he
  rw [embed2_at _ _ _ _ _ hj',embed2_at _ _ _ _ _ hi]
  change T (coord (C j) a.val ((ds) l i j z) v) = t (T (coord (C i) a.val z u))
  rw [he,ht]

#print axioms embed2
#print axioms embed2_at
#print axioms embed2_smooth
#print axioms embed2_transform
end Knot036.Tail
end
