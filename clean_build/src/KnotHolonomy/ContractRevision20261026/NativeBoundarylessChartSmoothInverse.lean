import KnotHolonomy.ContractRevision20261025.NativeActualGeometryPrerequisitesBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Two calculus steps for the actual normal-map continuation. The first proves
that invertibility of the ACTUAL manifold derivative persists locally, using
the existing tangent-bundle trivializations. The second proves smoothness of
an ALREADY CONSTRUCTED inverse by conjugating the actual open partial
homeomorphism through the original preferred extended charts and applying
the model-space smooth inverse theorem to that exact conjugate.

No new charted-space structure, tangent norm, metric, formal inverse, or
inverse-regularity premise is introduced. These are calculus helpers; the
separate actual relative-normal module supplies all geometric hypotheses
from G and constructs the final inverse on a neighborhood containing every
original zero and both entire original open-radius ends.

Candidate source. No native, strict, restoration, or adoption claim.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle ChartedSpace IsManifold Topology
open scoped Topology ContDiff Manifold Bundle

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeBoundarylessChartSmoothInverse.mfderiv_isInvertible_eventually,
    `KnotHolonomy.ContractRevision20261026.NativeBoundarylessChartSmoothInverse.openPartialHomeomorph_contMDiffAt_symm
  ] do
    if env.contains name then
      throwError "Actual chart smooth-inverse declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeBoundarylessChartSmoothInverse

variable {E E' H H' M M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M']

/-- The genuine derivative is invertible near a point where it is invertible.
Only its existing tangent-coordinate representation is a normed linear-map
space. Both source and target trivializations are kept on their actual base
sets when coordinate invertibility is transported back to the tangent map. -/
theorem mfderiv_isInvertible_eventually
    [IsManifold I 1 M] [IsManifold J 1 M']
    {f : M → M'} {a : M} (hf : ContMDiffAt I J ∞ f a)
    (hinv : (mfderiv I J f a).IsInvertible) :
    ∀ᶠ x in 𝓝 a, (mfderiv I J f x).IsInvertible := by
  let C : M → E →L[ℝ] E' := fun x =>
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J)
      a x (f a) (f x) (mfderiv I J f x)
  have hCcont : ContinuousAt C a :=
    (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have hCa : (C a).IsInvertible := by
    dsimp [C]
    rw [ContinuousLinearMap.inCoordinates_eq
      (FiberBundle.mem_baseSet_trivializationAt' a)
      (FiberBundle.mem_baseSet_trivializationAt' (f a))]
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (hinv.comp ContinuousLinearMap.isInvertible_equiv)
  have hCevent : ∀ᶠ x in 𝓝 a, (C x).IsInvertible :=
    hCcont hCa.eventually_nhds
  have hsrc : ∀ᶠ x in 𝓝 a,
      x ∈ (trivializationAt E (TangentSpace I) a).baseSet :=
    (trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' a)
  have htgt : ∀ᶠ x in 𝓝 a,
      f x ∈ (trivializationAt E' (TangentSpace J) (f a)).baseSet :=
    hf.continuousAt
      ((trivializationAt E' (TangentSpace J) (f a)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f a)))
  filter_upwards [hCevent, hsrc, htgt] with x hx hs ht
  dsimp [C] at hx
  rw [ContinuousLinearMap.inCoordinates_eq hs ht] at hx
  simpa only [ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv] using hx

/-- Smoothness of the actual inverse in the ORIGINAL manifold structures.
The actual derivative is transported through exactly the casts appearing
in HasMFDerivAt. The model inverse is the conjugate of the same e.symm;
it is not an independently supplied local inverse or a new chart structure. -/
theorem openPartialHomeomorph_contMDiffAt_symm
    [I.Boundaryless] [J.Boundaryless]
    (e : OpenPartialHomeomorph M M') {a : M} (ha : a ∈ e.source)
    (hf : ContMDiffAt I J ∞ e a)
    (hinv : (mfderiv I J e a).IsInvertible) :
    ContMDiffAt J I ∞ e.symm (e a) := by
  obtain ⟨L, hL⟩ := hinv
  have hfL : HasMFDerivAt I J e a
      (L : TangentSpace I a →L[ℝ] TangentSpace J (e a)) := by
    rw [hL]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  let c : OpenPartialHomeomorph M E :=
    (chartAt H a).trans I.toHomeomorph.toOpenPartialHomeomorph
  let d : OpenPartialHomeomorph M' E' :=
    (chartAt H' (e a)).trans J.toHomeomorph.toOpenPartialHomeomorph
  have hac : a ∈ c.source := ⟨mem_chart_source H a, trivial⟩
  have had : e a ∈ d.source := ⟨mem_chart_source H' (e a), trivial⟩
  let A : E ≃L[ℝ] E' :=
    ((tangentSpaceCastModel I a).symm.trans L).trans
      (tangentSpaceCastModel J (e a))
  have hA : (A : E →L[ℝ] E') =
      (tangentSpaceCastModel J (e a)).toContinuousLinearMap ∘L
        L.toContinuousLinearMap ∘L
        (tangentSpaceCastModel I a).symm.toContinuousLinearMap := by
    ext v
    rfl
  have hchart : ContDiffAt ℝ ∞ (d ∘ e ∘ c.symm) (c a) := by
    change ContDiffAt ℝ ∞
      (extChartAt J (e a) ∘ e ∘ (extChartAt I a).symm) (extChartAt I a a)
    simpa only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
      using (contMDiffAt_iff.mp hf).2
  have hchart' : HasFDerivAt (d ∘ e ∘ c.symm)
      (A : E →L[ℝ] E') (c a) := by
    rw [hA]
    change HasFDerivAt (writtenInExtChartAt I J a e)
      ((tangentSpaceCastModel J (e a)).toContinuousLinearMap ∘L
        L.toContinuousLinearMap ∘L
        (tangentSpaceCastModel I a).symm.toContinuousLinearMap)
      (extChartAt I a a)
    simpa only [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] using hfL.2
  let h : OpenPartialHomeomorph E E' := (c.symm.trans e).trans d
  have htarget : d (e a) ∈ h.target := by
    refine ⟨d.map_source had, ?_⟩
    change d.symm (d (e a)) ∈ e.target ∧
      e.symm (d.symm (d (e a))) ∈ c.source
    rw [d.left_inv had, e.left_inv ha]
    exact ⟨e.map_source ha, hac⟩
  have hcenter : h.symm (d (e a)) = c a := by
    change c (e.symm (d.symm (d (e a)))) = c a
    rw [d.left_inv had, e.left_inv ha]
  have hforward : HasFDerivAt h (A : E →L[ℝ] E') (h.symm (d (e a))) := by
    rw [hcenter]
    exact hchart'
  have hsmooth : ContDiffAt ℝ ∞ h (h.symm (d (e a))) := by
    rw [hcenter]
    exact hchart
  have hinverse : ContDiffAt ℝ ∞ h.symm (d (e a)) :=
    h.contDiffAt_symm htarget hforward hsmooth
  apply contMDiffAt_iff.mpr
  refine ⟨e.symm.continuousAt (e.map_source ha), ?_⟩
  rw [e.left_inv ha]
  change ContDiffWithinAt ℝ ∞ (c ∘ e.symm ∘ d.symm) (range J) (d (e a))
  have hfunction : (h.symm : E' → E) = c ∘ e.symm ∘ d.symm := by
    funext y
    rfl
  have hinverse' : ContDiffAt ℝ ∞ (c ∘ e.symm ∘ d.symm) (d (e a)) := by
    rw [← hfunction]
    exact hinverse
  simpa only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using hinverse'

end KnotHolonomy.ContractRevision20261026.NativeBoundarylessChartSmoothInverse
end
