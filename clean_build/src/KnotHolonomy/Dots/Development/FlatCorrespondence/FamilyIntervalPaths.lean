import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyIntervalCoefficients
import KnotHolonomy.Dots.Development.FlatCorrespondence.IntervalPathSmooth

/-! Actual joint Banach-path regularity of the constructed temporal family.
The finite list of anchor time functions comes from the proved spatial germs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X]
  [LocallyPathConnectedSpace X] [ChartedSpace H X] (I : ModelWithCorners ℝ E H)
  (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : S → (FundamentalGroup X b →* SU2))
  (hsmooth : ∀ γ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))
  (φ : SmoothPartitionOfUnity ι I X univ)

/-- The existing constructed native temporal coefficient along the actual
signed segment, as a genuine continuous matrix path. -/
def familyIntervalPath (i : ι) (z : X × S) : C(unitInterval, Matrix2) :=
  (z.2 : ℝ) • rescaledIntervalPath S hS h0
    (familyIntervalCoefficient I S ⟨0, h0⟩ C p ρ φ i z.1)
    (familyIntervalCoefficient_contDiffOn I S ⟨0, h0⟩ C p ρ hsmooth φ i z.1).continuousOn z.2

theorem familyIntervalPath_apply (i : ι) (z : X × S) (s : unitInterval) :
    familyIntervalPath I S hS h0 C p ρ hsmooth φ i z s =
      (z.2 : ℝ) • familyIntervalCoefficient I S ⟨0, h0⟩ C p ρ φ i z.1 ((s : ℝ) * z.2) := by
  simp only [familyIntervalPath, ContinuousMap.smul_apply,
    rescaledIntervalPath_apply hS h0 _ _ z.2.property]

theorem familyIntervalPath_mem_su2 (i : ι) (z : X × S) (s : unitInterval) :
    familyIntervalPath I S hS h0 C p ρ hsmooth φ i z s ∈ su2 := by
  rw [familyIntervalPath_apply]
  exact su2.smul_mem _ (familyIntervalCoefficient_mem_su2 I S ⟨0, h0⟩ C p ρ hsmooth φ i z.1 _)

/-- Fixed native time anchors produce genuine smooth path-valued functions
on the actual open interval, not only pointwise smooth matrix coefficients. -/
theorem nativeIntervalPath_contMDiff (B : ℝ → Matrix2) (hB : ContDiffOn ℝ ∞ B S) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, C(unitInterval, Matrix2)) ∞
      (fun t : S => (t : ℝ) • rescaledIntervalPath S hS h0 B hB.continuousOn t) := by
  intro t
  apply (contMDiffAt_subtype_iff (f := fun t : ℝ =>
    t • rescaledIntervalPath S hS h0 B hB.continuousOn t)).mpr
  exact (((rescaledIntervalCoefficient_contDiffOn hS S.isOpen h0 B hB) t t.property).contDiffAt
    (S.isOpen.mem_nhds t.property)).contMDiffAt

/-- The actual family path varies jointly smoothly in space and signed time
in the original continuous-path norm on every genuine spatial chart. -/
theorem familyIntervalPath_contMDiffAt (hφ : φ.IsSubordinate C.baseSet) (i : ι)
    {z : X × S} (hz : z.1 ∈ C.baseSet i) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, C(unitInterval, Matrix2)) ∞
      (familyIntervalPath I S hS h0 C p ρ hsmooth φ i) z := by
  classical
  let B := fun k => openIntervalCoefficient S ⟨0, h0⟩
    (familyTemporalAnchorForm C p ρ 𝓘(ℝ, ℝ) i k z.1)
  have hB : ∀ k, ContDiffOn ℝ ∞ (B k) S := fun k =>
    openIntervalCoefficient_contDiffOn S ⟨0, h0⟩ _
      (familyTemporalAnchorForm_contMDiff 𝓘(ℝ, ℝ) C p ρ hsmooth i k z.1)
  let P : X × S → C(unitInterval, Matrix2) := fun w =>
    ∑ k ∈ φ.fintsupport z.1, φ k w.1 •
      ((w.2 : ℝ) • rescaledIntervalPath S hS h0 (B k) (hB k).continuousOn w.2)
  have hP : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, C(unitInterval, Matrix2)) ∞ P := by
    apply ContMDiff.sum
    intro k hk
    exact ((φ k).contMDiff.comp contMDiff_fst).smul
      ((nativeIntervalPath_contMDiff S hS h0 (B k) (hB k)).comp contMDiff_snd)
  apply hP.contMDiffAt.congr_of_eventuallyEq
  have he := continuous_fst.continuousAt.eventually
    (familyIntervalCoefficient_finite_germ I S ⟨0, h0⟩ C p ρ φ hφ i hz)
  filter_upwards [he] with w hw
  apply ContinuousMap.ext
  intro s
  rw [familyIntervalPath_apply, hw]
  simp only [P, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    rescaledIntervalPath_apply hS h0 _ _ w.2.property, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact smul_comm (w.2 : ℝ) (φ k w.1) (B k ((s : ℝ) * w.2))

end KnotHolonomy.Dots.Development.FlatCorrespondence
