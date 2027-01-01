import P053E29OriginalNativeCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07TensorPolynomial

/-! Smoothness and compact support of the actual global-coordinate
readback of a native auxiliary core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing NativeInvariantSmoothing

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

local notation "V" => InitialFibre x d S hS hAb anchor

theorem globalField_smooth :
    ContDiff ℝ ∞ (globalField x d S hS hAb anchor I C covers s L) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨i,hi⟩ := covers (L.symm z)
  let e := globalChart I C L i
  have hz : z ∈ e.source := ⟨mem_univ z,hi⟩
  have he : ContDiffOn ℝ ∞ e e.source := e.contMDiffOn_toFun.contDiffOn
  have hread : ContDiffOn ℝ ∞ (fun y=>s.val i (e y)) e.source :=
    (NativeCompactCore.core_smooth s i).comp he (fun y hy=>(C i).map_source hy.2)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) e.source := by
    intro y hy
    exact ((he.contDiffAt (e.open_source.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
  have hp : ContDiffOn ℝ ∞
      (fun y=>(s.val i (e y)).compContinuousLinearMap (fun _=>fderiv ℝ e y)) e.source :=
    orderedPullback_smooth m q V e.source (fun y=>s.val i (e y)) (fderiv ℝ e) hread hd
  apply (hp.contDiffAt (e.open_source.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hz] with y hy
  apply ContinuousMultilinearMap.ext
  intro v
  exact globalField_chart x d S hS hAb anchor I C covers s L i y hy v

theorem globalField_support :
    ∃ K : Set (NativeE m), IsCompact K ∧
      ∀ z, z ∉ K → globalField x d S hS hAb anchor I C covers s L z=0 := by
  obtain ⟨K,hK,hzero⟩ := NativeCompactCore.core_compactlySupported s
  refine ⟨L '' K,hK.image L.continuous,?_⟩
  intro z hz
  have hp : L.symm z ∉ K := by
    intro hk
    exact hz ⟨L.symm z,hk,L.apply_symm_apply z⟩
  let i := Classical.choose (covers (L.symm z))
  have hi : L.symm z ∈ (C i).source := Classical.choose_spec (covers (L.symm z))
  have hv := hzero i (C i (L.symm z)) ((C i).map_source hi)
    (by
      change (C i).symm (C i (L.symm z)) ∉ K
      erw [(C i).left_inv hi]
      exact hp)
  apply ContinuousMultilinearMap.ext
  intro v
  change s.val i (C i (L.symm z))
    (fun j=>mfderiv I 𝓘(ℝ,NativeE m) (C i) (L.symm z)
      (mfderiv 𝓘(ℝ,NativeE m) I L.symm z (v j))) = 0
  rw [hv]
  rfl

theorem globalField_hasCompactSupport :
    HasCompactSupport (globalField x d S hS hAb anchor I C covers s L) := by
  obtain ⟨K,hK,hzero⟩ := globalField_support x d S hS hAb anchor I C covers s L
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro z hz
  by_contra hn
  exact hz (hzero z hn)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
