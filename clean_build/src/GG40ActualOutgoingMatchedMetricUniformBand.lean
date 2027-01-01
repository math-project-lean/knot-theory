import GG40ActualOutgoingClosedCoreAndTail

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
open Set Function Filter Topology Metric Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapQuotientNeighborhood
open SourceCapMatchedCollarMetric
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

include hn in
private theorem originalClosedNativeProjection_uniformShortBand
    (V : TopologicalSpace.Opens ClosedBall4)
    (hV : ∀ y : ClosedBall4, ‖y.val‖ = 1 → y ∈ V) :
    ∃ δ : ℝ, 0<δ ∧ δ≤outgoingTrimWidth x d ∧
      ∀ p : OriginalClosedNativeBoundaryBand x d n, p.2.val ≤ δ →
        originalClosedNativeProjection x d n p ∈ V := by
  letI := originalOutgoingNativeBoundary_compact x d n hn
  let s₀ : OriginalClosedCapTime x d :=
    ⟨0, ⟨le_refl (0:ℝ), (capAttachmentWidth_pos x d).le⟩⟩
  let U : Set (OriginalClosedNativeBoundaryBand x d n) :=
    (originalClosedNativeProjection x d n) ⁻¹' (V : Set ClosedBall4)
  have hu : IsOpen U := V.isOpen.preimage (originalClosedNativeProjection x d n).continuous
  have hzero : (univ : Set (originalFullBoundary x d n)) ×ˢ
      ({s₀} : Set (OriginalClosedCapTime x d)) ⊆ U := by
    intro p hp
    have ht' : p.2 = s₀ := hp.2
    have ht : p.2.val = 0 := congrArg (fun t : OriginalClosedCapTime x d => t.val) ht'
    apply hV
    rw [originalClosedNativeProjection_at_zero x d n p ht]
    exact mem_sphere_zero_iff_norm.mp p.1.val.2.property
  obtain ⟨A,B,hoA,hoB,hA,hB,hAB⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (originalFullBoundary x d n)))
    (show IsCompact ({s₀} : Set (OriginalClosedCapTime x d)) from isCompact_singleton) hu hzero
  have hB' : B ∈ 𝓝 s₀ := hoB.mem_nhds (hB (mem_singleton s₀))
  obtain ⟨ε,hε,heB⟩ := Metric.mem_nhds_iff.mp hB'
  let δ := min (outgoingTrimWidth x d) (ε/2)
  refine ⟨δ,lt_min (outgoingTrimWidth_pos x d) (by positivity), min_le_left _ _,?_⟩
  intro p hp
  have ht : p.2.val < ε := (hp.trans (min_le_right _ _)).trans_lt (by linarith)
  have hball : p.2 ∈ Metric.ball s₀ ε := by
    change dist p.2.val (0:ℝ) < ε
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg p.2.property.1] using ht
  exact hAB ⟨hA (mem_univ p.1),heB hball⟩

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem actualOutgoingOriginalMatchedMetric_uniformShortBand (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ∃ g : ∀ z : CapFilledCarrier x d n,
       TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ,
      (∀ z (u : TangentSpace (𝓡∂ 4) z), u ≠ 0 → 0 < g z u u) ∧
      ∃ δ : ℝ, 0<δ ∧ δ≤outgoingTrimWidth x d ∧
        ∀ p : OriginalClosedNativeBoundaryBand x d n, p.2.val≤δ →
          g (originalClosedNativeCapFamily x d n p) =
            capMatchedCollarTensor x d n hn S k (originalClosedNativeCapFamily x d n p) := by
  letI := capFilledChartedSpace x d n hn
  obtain ⟨g,hgs,hgp,hgq,hgd,hrho,htr,hInt,σ,hfinite,hdeck,hσ,hunique,
    ν,hν,hνfinite,hscale,hνInt,W,V,hBW,hWU,hWD,hBV,hVW,hgW,hrhoW⟩ :=
    exists_capInvariantMatchedMetric_quotient_neighborhood x d n hn S hS k
  obtain ⟨δ, hδp, hδb, hV⟩ := originalClosedNativeProjection_uniformShortBand x d n hn V hBV
  refine ⟨g,hgp,δ,hδp,hδb,?_⟩
  intro p hp
  have hv := hV p hp
  apply hgW
  apply hVW
  change capBranchedProjection x d n (originalClosedNativeCapFamily x d n p) ∈ V
  rw [originalClosedNativeCapFamily_project]
  exact hv

#print axioms actualOutgoingOriginalMatchedMetric_uniformShortBand
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
