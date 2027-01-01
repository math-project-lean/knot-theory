import PathChart036
import FrameDensity036
import EnergyBook036
import WalkVelocity036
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
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
local notation "metricV" => (V →L[ℝ] V →L[ℝ] ℝ)

variable [CompactSpace Y] [T2Space M]
theorem transported_frames (h : collared e γ r) (hs : straight_end C R e)
    (s : ℝ) (i j : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hp : 0 < r ((C i).symm z)) (ht : 0 < r ((C i).symm z)+s)
    (hy : walk e γ s ((C i).symm z) ∈ (C j).source) :
    let L := fderiv ℝ (pathChart e γ s (C i) (C j)) z
    let u := pathChart e γ s (C i) (C j) z
    ∃ H : Metric4,
      (∀ l k, H (frameVector (R j u) l) (frameVector (R j u) k) = if l=k then 1 else 0) ∧
      ∀ l k, H (L (frameVector (R i z) l)) (L (frameVector (R i z) k)) = if l=k then 1 else 0 := by
  obtain ⟨G,g,hG,hg⟩ := hs
  intro L u
  have he : (C j).symm u = walk e γ s ((C i).symm z) := (C j).toPartialEquiv.left_inv hy
  let A := vel (eu) (eu) (C j).symm u
  refine ⟨(G ((C j).symm u)).bilinearComp A A,hG j u ((C j).toPartialEquiv.map_source hy),?_⟩
  intro l k
  have hv (v : Plane) : A (L v) =
      vel (eu) (eu) (walk e γ s) ((C i).symm z) (vel (eu) (eu) (C i).symm z v) :=
    path_vel e r h s _ _ z hz hy v
  change G ((C j).symm u) (A (L _)) (A (L _)) = _
  rw [he,hv,hv,walk_metric e r h G g hg s _ hp ht]
  exact hG i z hz l k

theorem transported_volume (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (s : ℝ) (i j : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hp : 0 < r ((C i).symm z)) (ht : 0 < r ((C i).symm z)+s)
    (hy : walk e γ s ((C i).symm z) ∈ (C j).source) :
    ρ i z = |(fderiv ℝ (pathChart e γ s (C i) (C j)) z).det| *
      ρ j (pathChart e γ s (C i) (C j) z) := by
  obtain ⟨H,h1,h2⟩ := transported_frames C R e r h hs s i j z hz hp ht hy
  have hy' := (C j).toPartialEquiv.map_source hy
  exact frame_density H _ _ _ h1 h2 _ _ (hb.1.2.2.1 _ z hz) (hb.1.2.2.1 _ _ hy')
    (hb.2.2.1 _ z hz) (hb.2.2.1 _ _ hy')

#print axioms transported_frames
#print axioms transported_volume
end Knot036.Tail
end
