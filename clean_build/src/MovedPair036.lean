import PathMetric036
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
def moved (e : Dr) (r : M → ℝ) (h : collared e γ r) (s : ℝ) (a : NForm M k) :=
  pb (walk_smooth e r h s) k a

theorem moved_coord (h : collared e γ r) (s : ℝ) (a : NForm M k)
    (c d : Patch M) (z : Plane) (hz : z ∈ c.target) (hy : walk e γ s (c.symm z) ∈ d.source) :
    coord c (moved e r h s a).val z =
      (coord d a.val (pathChart e γ s c d z)).compContinuousLinearMap
        (fderiv ℝ (pathChart e γ s c d) z) := by
  let f := walk e γ s ∘ (c.symm : Plane → M)
  have hf : MDifferentiableAt (eu) (eu) f z :=
    ((walk_smooth e r h s).mdifferentiable (by simp) (c.symm z)).comp z
      (c.symm.mdifferentiableAt (by simp) hz)
  have hh : coord c (moved e r h s a).val z = face f a.val z := by
    apply ContinuousAlternatingMap.ext
    intro v
    unfold coord
    rw [face_at,face_at]
    unfold f
    rw [mfderiv_comp z ((walk_smooth e r h s).mdifferentiable (by simp) (c.symm z))
      (c.symm.mdifferentiableAt (by simp) hz)]
    rfl
  rw [hh]
  have he : ((d.symm : Plane → M) ∘ ((d : M → Plane) ∘ f)) =ᶠ[𝓝 z] f := by
    filter_upwards [hf.continuousAt.eventually (d.open_source.mem_nhds hy)] with y hy'
    exact d.toPartialEquiv.left_inv hy'
  rw [← face_germ he]
  exact face_comp d.symm (pathChart e γ s c d) _ z
    (d.symm.mdifferentiableAt (by simp) (d.toPartialEquiv.map_source hy))
    ((path_smooth e r h s c d z hz hy).differentiableAt (by simp))

theorem moved_pair (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (s : ℝ) (a b : NForm M 1) (p : M) (hp : 0 < r p) (ht : 0 < r p+s) :
    field_pair C R (moved e r h s a) (moved e r h s b) p =
      field_pair C R a b (walk e γ s p) := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ hb.1 p
  obtain ⟨j,hy⟩ := hb.1.1 (walk e γ s ((C i).symm z))
  obtain ⟨g,h1,h2⟩ := transported_frames C R e r h hs s i j z hz hp ht hy
  have he := field_pair_chart C ρ R hb a b j _ ((C j).toPartialEquiv.map_source hy)
  rw [show (C j).symm ((C j) (walk e γ s ((C i).symm z))) = walk e γ s ((C i).symm z) from
      (C j).toPartialEquiv.left_inv hy] at he
  rw [he,field_pair_chart C ρ R hb _ _ i z hz,moved_coord e r h s a _ _ _ hz hy,
    moved_coord e r h s b _ _ _ hz hy]
  exact one_invariant _ _ _ _ _ _ _ g h1 h2 (by
    intro v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    apply congrArg (coord (C j) a.val (pathChart e γ s (C i) (C j) z))
    funext i
    fin_cases i
    rfl) (by
    intro v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    apply congrArg (coord (C j) b.val (pathChart e γ s (C i) (C j) z))
    funext i
    fin_cases i
    rfl)

#print axioms moved
#print axioms moved_coord
#print axioms moved_pair
end Knot036.Tail
end
