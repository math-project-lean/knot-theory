import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyTemporalPartition

/-! Genuine joint regularity of the constructed temporal coefficients. The
proof first freezes the actual finite list of spatial path words and then uses
true native tangent evaluation of each fixed temporal anchor form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {X T : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [ChartedSpace H X]
  [TopologicalSpace T] [ChartedSpace H' T]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H') [IsManifold J ∞ T]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : T → (FundamentalGroup X b →* SU2))
  (hsmooth : ∀ γ, ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))

include hsmooth in
/-- The actual fixed spatial transition word is genuinely smooth in parameter. -/
theorem familyTransition_temporal_contMDiff (i k : ι) (x : X) :
    ContMDiff J 𝓘(ℝ, Matrix2) ∞
      (fun t => (familyRepresentationTransition (G := SU2) C p ρ i k (x, t) : Matrix2)) := by
  simpa only [familyRepresentationTransition, representationTransition] using!
    hsmooth (frameChangeLoop (localFrameAt p (C.simplyConnected i) x)
      (localFrameAt p (C.simplyConnected k) x))

include hsmooth in
/-- True tangent-evaluation smoothness of the existing anchor follows from
the native gauge of zero and the actual smooth full SU2 transition. -/
theorem familyTemporalAnchorForm_contMDiff (i k : ι) (x : X) :
    ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J T => familyTemporalAnchorForm C p ρ J i k x z.proj z.2) := by
  apply manifoldGaugeTransform_contMDiff J 0
    (fun t => (familyRepresentationTransition C p ρ i k (x, t))⁻¹)
  · exact contMDiff_const
  · exact su2Inverse_contMDiff J _ (familyTransition_temporal_contMDiff J C p ρ hsmooth i k x)

variable (φ : SmoothPartitionOfUnity ι I X univ) (hφ : φ.IsSubordinate C.baseSet)
include hsmooth hφ

/-- The actual weighted temporal form is jointly smooth in space and in the
native parameter tangent variable on each genuine spatial patch. -/
theorem familyTemporalPartitionForm_contMDiffAt (i : ι) {z : X × TangentBundle J T}
    (hz : z.1 ∈ C.baseSet i) :
    ContMDiffAt (I.prod J.tangent) 𝓘(ℝ, Matrix2) ∞
      (fun w : X × TangentBundle J T =>
        familyTemporalPartitionForm I J C p ρ φ i w.1 w.2.proj w.2.2) z := by
  classical
  have he : (fun w : X × TangentBundle J T =>
      familyTemporalPartitionForm I J C p ρ φ i w.1 w.2.proj w.2.2) =ᶠ[𝓝 z]
      (fun w => ∑ k ∈ φ.fintsupport z.1, φ k w.1 •
        familyTemporalAnchorForm C p ρ J i k z.1 w.2.proj w.2.2) := by
    have hg := continuous_fst.continuousAt.eventually
      (familyTemporalPartitionForm_finite_germ I J C p ρ φ hφ i hz)
    filter_upwards [hg] with w hw
    rw [hw]
    simp [Finset.sum_apply]
  have hs : ContMDiff (I.prod J.tangent) 𝓘(ℝ, Matrix2) ∞
      (fun w : X × TangentBundle J T => ∑ k ∈ φ.fintsupport z.1, φ k w.1 •
        familyTemporalAnchorForm C p ρ J i k z.1 w.2.proj w.2.2) := by
    apply ContMDiff.sum
    intro k hk
    exact ((φ k).contMDiff.comp contMDiff_fst).smul
      ((familyTemporalAnchorForm_contMDiff J C p ρ hsmooth i k z.1).comp contMDiff_snd)
  exact hs.contMDiffAt.congr_of_eventuallyEq he

/-- The joint smoothness statement is on the literal product patch and true
parameter tangent bundle, not on an assumed coefficient-space smoothness field. -/
theorem familyTemporalPartitionForm_contMDiffOn (i : ι) :
    ContMDiffOn (I.prod J.tangent) 𝓘(ℝ, Matrix2) ∞
      (fun w : X × TangentBundle J T =>
        familyTemporalPartitionForm I J C p ρ φ i w.1 w.2.proj w.2.2)
      {z | z.1 ∈ C.baseSet i} :=
  fun _ hz => (familyTemporalPartitionForm_contMDiffAt I J C p ρ hsmooth φ hφ i hz).contMDiffWithinAt

end KnotHolonomy.Dots.Development.FlatCorrespondence
