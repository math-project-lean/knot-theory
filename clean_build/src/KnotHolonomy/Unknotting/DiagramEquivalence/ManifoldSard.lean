import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Sard's theorem for second-countable manifolds

The countable chart cover is constructed from second countability. Applying
finite-dimensional Sard on each open chart target makes the full set of
critical values Haar-null; no countable cover or chartwise nullity is assumed.
-/

noncomputable section

open Set Function MeasureTheory MeasureTheory.Measure Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

section Measure

variable [MeasurableSpace F] [BorelSpace F]
  (ν : Measure F) [IsAddHaarMeasure ν]
  {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)

include hf

/-- Critical values contributed by a single chart source are Haar-null. -/
private theorem addHaar_image_criticalPoints_inter_chart_eq_zero (p : M) :
    ν (f '' ((chartAt H p).source ∩
      {x | ¬ Surjective (mfderiv I 𝓘(ℝ, F) f x)})) = 0 := by
  let e := extChartAt I p
  have hopen : IsOpen e.target := isOpen_extChartAt_target p
  let g : E → F := f ∘ e.symm
  have he : ∀ y ∈ e.target,
      ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm y := by
    intro y hy
    exact (contMDiffOn_extChartAt_symm (I := I) p).contMDiffAt
      (hopen.mem_nhds hy)
  have hg : ∀ y ∈ e.target, ContDiffAt ℝ ∞ g y := by
    intro y hy
    exact (hf.contMDiffAt.comp y (he y hy)).contDiffAt
  have hnull : ν (g '' (e.target ∩ {y | ¬ Surjective (fderiv ℝ g y)})) = 0 :=
    TauCeti.addHaar_image_criticalPoints_eq_zero ν hopen hg (WithTop.coe_le_coe.mpr le_top)
  apply measure_mono_null _ hnull
  rintro z ⟨x, ⟨hxs, hxc⟩, rfl⟩
  have hx : x ∈ e.source := by simpa only [e, extChartAt_source] using hxs
  refine ⟨e x, ⟨e.map_source hx, ?_⟩, ?_⟩
  · intro hsurj
    have hsurjM : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g (e x)) := by
      rw [mfderiv_eq_fderiv]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g (e x))).symm.surjective.comp
        (hsurj.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).surjective)
    have hchain := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I)
      (I'' := 𝓘(ℝ, F)) (e x) (hf.mdifferentiableAt (by simp))
      ((he (e x) (e.map_source hx)).mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g (e x) = _ at hchain
    rw [hchain] at hsurjM
    have hs : Surjective (mfderiv I 𝓘(ℝ, F) f (e.symm (e x))) :=
      Surjective.of_comp hsurjM
    rw [e.left_inv hx] at hs
    exact hxc hs
  · exact congrArg f (e.left_inv hx)

/-- **Sard's theorem for smooth second-countable manifolds without boundary.**
The image of all points where the manifold derivative is not surjective has
zero additive Haar measure. The source need not be compact. -/
theorem addHaar_image_manifold_criticalPoints_eq_zero [SecondCountableTopology M] :
    ν (f '' {x | ¬ Surjective (mfderiv I 𝓘(ℝ, F) f x)}) = 0 := by
  obtain ⟨s, hsc, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun p : M => chart_source_mem_nhds H p)
  have hnull : ν (⋃ p ∈ s, f '' ((chartAt H p).source ∩
      {x | ¬ Surjective (mfderiv I 𝓘(ℝ, F) f x)})) = 0 :=
    (measure_biUnion_null_iff hsc).2 fun p _ =>
      addHaar_image_criticalPoints_inter_chart_eq_zero ν hf p
  apply measure_mono_null _ hnull
  rintro y ⟨x, hxc, rfl⟩
  have hx : x ∈ ⋃ p ∈ s, (chartAt H p).source := by rw [hcover]; trivial
  obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨p, hp, ⟨x, ⟨hpx, hxc⟩, rfl⟩⟩

end Measure

/-- Regular values of a smooth map from a second-countable finite-dimensional
manifold to a finite-dimensional real normed space are dense. -/
theorem dense_compl_image_manifold_criticalPoints [SecondCountableTopology M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    Dense (f '' {x | ¬ Surjective (mfderiv I 𝓘(ℝ, F) f x)})ᶜ := by
  borelize F
  exact interior_eq_empty_iff_dense_compl.1 <| Measure.interior_eq_empty_of_null <|
    addHaar_image_manifold_criticalPoints_eq_zero (ν := addHaar) hf

/-- Equivalent regular-value formulation: every preimage has surjective derivative.
This includes values outside the range of the map. -/
theorem dense_manifold_regularValues [SecondCountableTopology M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    Dense {y : F | ∀ x : M, f x = y → Surjective (mfderiv I 𝓘(ℝ, F) f x)} := by
  classical
  have hset : {y : F | ∀ x : M, f x = y → Surjective (mfderiv I 𝓘(ℝ, F) f x)} =
      (f '' {x | ¬ Surjective (mfderiv I 𝓘(ℝ, F) f x)})ᶜ := by
    ext y
    constructor
    · intro h ⟨x, hxc, hxy⟩
      exact hxc (h x hxy)
    · intro h x hxy
      by_contra hxc
      exact h ⟨x, hxc, hxy⟩
  rw [hset]
  exact dense_compl_image_manifold_criticalPoints hf

end KnotHolonomy.Unknotting.DiagramEquivalence
