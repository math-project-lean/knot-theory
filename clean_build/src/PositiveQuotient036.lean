import MetricDen036
import LocalArrows036
import WindowPush036
import ReadTop036
import ChartVolume036
import OutgoingNativeVolume036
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
theorem positive_quotient (g : NativeMetricData (A)) :
    positive_coords C (fun i z => density4 (g.tensor i z)) := by
  refine ⟨D.chart_cover,fun i => density4_cont.comp_continuousOn (g.smooth i).continuousOn,
    fun i z hz => density4_pos _ (g.symmetric i z hz) (g.positive i z hz),?_⟩
  intro i j e z hz
  let a : J := ⟨i,j,0⟩
  let t := changeMap (eu) C base 0 i j
  have ht : z ∈ t.source := by
    rw [show t.source = (changeMap (eu) C base 0 i j).source from rfl,change_source,D.base_zero]
    exact hz
  have he : ⇑t = ⇑e := by
    funext y
    change C j (base 0 ((C i).symm y)) = C j ((C i).symm y)
    rw [D.base_zero]
  let L : Plane →L[ℝ] Plane := (changeDerivative (eu) C base 0 i j z).toContinuousLinearMap
  have hl : L = fderiv ℝ e z := by
    rw [← he]
    exact changeDerivative_fderiv _ _ _ _ _ _ _ ht
  have hp : 0 < L.det := D.orientation 0 i j z ht
  have ha := density4_pull L (g.tensor i z) (g.tensor j (t z)) (g.arrow_covariant a z ht)
  rwa [abs_of_pos hp,hl,he] at ha

#print axioms positive_quotient
end Knot036.Tail
end
