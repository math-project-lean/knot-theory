import KnotHolonomy.Dots.Development.FlatCorrespondence.OpenIntervalCoefficient
import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyTemporalRegularity

/-! The constructed spatial partition now supplies literal real-time native
coefficients and their genuine fixed finite spatial germs on an open interval. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X]
  [LocallyPathConnectedSpace X] [ChartedSpace H X] (I : ModelWithCorners ℝ E H)
  (S : TopologicalSpace.Opens ℝ) (a : S)
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : S → (FundamentalGroup X b →* SU2))
  (hsmooth : ∀ γ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))
  (φ : SmoothPartitionOfUnity ι I X univ)

include hsmooth in
/-- At every fixed spatial point, the actual finite partition sum is smooth
in the native time tangent, directly from its genuine anchor formula. -/
theorem familyTemporalPartitionForm_fixed_all_contMDiff (i : ι) (x : X) :
    ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle 𝓘(ℝ, ℝ) S =>
        familyTemporalPartitionForm I 𝓘(ℝ, ℝ) C p ρ φ i x z.proj z.2) := by
  simp only [familyTemporalPartitionForm_apply]
  apply ContMDiff.sum
  intro k hk
  have hw : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle 𝓘(ℝ, ℝ) S => φ k x) := contMDiff_const
  exact hw.smul
    (familyTemporalAnchorForm_contMDiff 𝓘(ℝ, ℝ) C p ρ hsmooth i k x)

/-- True real coefficient of the existing native temporal form. -/
def familyIntervalCoefficient (i : ι) (x : X) (t : ℝ) : Matrix2 :=
  openIntervalCoefficient S a (familyTemporalPartitionForm I 𝓘(ℝ, ℝ) C p ρ φ i x) t

include hsmooth in
theorem familyIntervalCoefficient_contDiffOn (i : ι) (x : X) :
    ContDiffOn ℝ ∞ (familyIntervalCoefficient I S a C p ρ φ i x) S :=
  openIntervalCoefficient_contDiffOn S a _
    (familyTemporalPartitionForm_fixed_all_contMDiff I S C p ρ hsmooth φ i x)

include hsmooth in
theorem familyIntervalCoefficient_mem_su2 (i : ι) (x : X) (t : ℝ) :
    familyIntervalCoefficient I S a C p ρ φ i x t ∈ su2 :=
  familyTemporalPartitionForm_mem_su2 I 𝓘(ℝ, ℝ) C p ρ φ
    (fun γ => (hsmooth γ).mdifferentiable (by simp)) i x _ _

/-- One fixed finite collection of actual native anchor coefficients works
on a spatial neighborhood, uniformly at every real coordinate parameter. -/
theorem familyIntervalCoefficient_finite_germ (hφ : φ.IsSubordinate C.baseSet)
    (i : ι) {x : X} (hx : x ∈ C.baseSet i) :
    ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
      familyIntervalCoefficient I S a C p ρ φ i y t =
        ∑ k ∈ φ.fintsupport x, φ k y • openIntervalCoefficient S a
          (familyTemporalAnchorForm C p ρ 𝓘(ℝ, ℝ) i k x) t := by
  filter_upwards [familyTemporalPartitionForm_finite_germ I 𝓘(ℝ, ℝ) C p ρ φ hφ i hx] with y hy
  intro t
  unfold familyIntervalCoefficient
  rw [hy, openIntervalCoefficient_sum]

end KnotHolonomy.Dots.Development.FlatCorrespondence
