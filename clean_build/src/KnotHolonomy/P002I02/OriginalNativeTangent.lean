import KnotHolonomy.P002I02.OriginalNativeDensity
import KnotHolonomy.P002I02.OriginalNormalChartMetricChange

/-!
The actual physical tangent of each original full chart on its physical
complement. The same tangent is used for regular and singular coefficient
readbacks. Every actual coloured arrow satisfies the chain rule from its
literal base agreement; no tangent naturality premise is introduced.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalRegularPoint_contMDiffAt (a : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ originalRegularDomain S a) :
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (originalRegularPoint S a) x := by
  have ht : x ∈ (extChartAt (𝓡 4) a).target := by simpa using hx.1
  exact (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds ht)

theorem originalNativeProjection_contMDiffAt (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (originalNativeProjection S i) z.val := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  cases i with
  | inl p =>
      exact ASDGeometry.uniformizingMap_contMDiffAt S.completion nu (S.atlas.charts p).chart
        z.property.1 (originalOffAxis_normalProjection_ne_zero S.bundle (S.atlas.charts p)
          ⟨z.val, z.property⟩)
  | inr a =>
      exact (contMDiff_subtype_val (I := 𝓡 4) (n := ∞)
        (originalRegularPoint S a z.val)).comp z.val
          (originalRegularPoint_contMDiffAt S a z.val z.property.1)

def originalNativeTangent (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    Model 4 →L[ℝ] TangentSpace (𝓡 4) (originalNativePoint S i z) := by
  cases i with
  | inl p => exact ASDAdjoint.coverTangent nu (S.atlas.charts p).chart ⟨z.val, z.property⟩
  | inr a => exact originalPreferredChartTangentMap S a z.val

theorem originalNativeTangent_singular (p : Completion.Surface d)
    (z : OriginalNativeOffAxis S (Sum.inl p)) :
    originalNativeTangent S (Sum.inl p) z =
      ASDAdjoint.coverTangent nu (S.atlas.charts p).chart ⟨z.val, z.property⟩ := rfl

theorem originalNativeTangent_regular (a : ASDGeometry.Complement S.completion)
    (z : OriginalNativeOffAxis S (Sum.inr a)) :
    originalNativeTangent S (Sum.inr a) z = originalPreferredChartTangentMap S a z.val := rfl

/-- Uniform readback of both cases as the derivative of the exact projection
followed by the inverse derivative of the original open inclusion. -/
theorem originalNativeTangent_eq_projection (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    originalNativeTangent S i z =
      (ASDGeometry.inclusionDerivativeInverse S.completion (originalNativePoint S i z)).comp
        ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (originalNativeProjection S i) z.val).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm.toContinuousLinearMap) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  cases i with
  | inl p => rfl
  | inr a =>
      let e := originalInclusionPartialHomeomorph S a
      let q := originalNativePoint S (Sum.inr a) z
      have hq : q.val ∈ e.target := by
        rw [originalInclusionPartialHomeomorph_target]
        exact q.property
      have hi := (originalInclusionPartialHomeomorph_symm_contMDiffAt S a q.val hq).mdifferentiableAt
        (by simp)
      have hp := (originalNativeProjection_contMDiffAt S (Sum.inr a) z).mdifferentiableAt (by simp)
      have heq : e.symm ∘ originalNativeProjection S (Sum.inr a) = originalRegularPoint S a := by
        funext y
        exact e.left_inv (show originalRegularPoint S a y ∈ e.source from by trivial)
      have hc := mfderiv_comp z.val hi hp
      rw [heq] at hc
      rw [originalInclusionDerivativeInverse_eq S a q]
      ext v
      exact congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) hc

def originalNativeArrowPoint (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) :
    OriginalNativeOffAxis S F.targetChart :=
  ⟨F.change z.val, by
    constructor
    · exact F.target_subset (F.change.map_source hz)
    · rw [F.base_agreement z.val hz]
      exact z.property.2⟩

theorem originalNativeArrowPoint_base (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) :
    originalNativePoint S F.targetChart (originalNativeArrowPoint S F z hz) =
      originalNativePoint S F.sourceChart z :=
  Subtype.ext (F.base_agreement z.val hz)

theorem originalNativeTangent_arrow (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) (v : Model 4) :
    let w := originalNativeArrowPoint S F z hz
    let hbase := originalNativeArrowPoint_base S F z hz
    (hbase.symm ▸ originalNativeTangent S F.sourceChart z v) =
      originalNativeTangent S F.targetChart w (fderiv ℝ F.change z.val v) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let w := originalNativeArrowPoint S F z hz
  let hbase := originalNativeArrowPoint_base S F z hz
  have ht := (originalNativeProjection_contMDiffAt S F.targetChart w).mdifferentiableAt (by simp)
  have hf := (F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).contMDiffAt.mdifferentiableAt
    (by simp)
  have he : (originalNativeProjection S F.targetChart ∘ F.change) =ᶠ[𝓝 z.val]
      originalNativeProjection S F.sourceChart :=
    Filter.eventuallyEq_of_mem (F.change.open_source.mem_nhds hz) (fun y hy => F.base_agreement y hy)
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp (f := (F.change : Model 4 → Model 4))
    (g := originalNativeProjection S F.targetChart) z.val ht hf] at hd
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) hd
  rw [mfderiv_eq_fderiv] at hv
  change (hbase.symm ▸ originalNativeTangent S F.sourceChart z v) = _
  refine (originalComplementTangent_transport (G := S.completion) hbase.symm
    (originalNativeTangent S F.sourceChart z v)).trans ?_
  rw [originalNativeTangent_eq_projection, originalNativeTangent_eq_projection]
  change ASDGeometry.inclusionDerivativeInverse S.completion (originalNativePoint S F.sourceChart z)
      ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (originalNativeProjection S F.sourceChart) z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) =
    ASDGeometry.inclusionDerivativeInverse S.completion (originalNativePoint S F.targetChart w)
      ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (originalNativeProjection S F.targetChart) w.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm (fderiv ℝ F.change z.val v)))
  rw [hbase]
  exact congrArg (ASDGeometry.inclusionDerivativeInverse S.completion
    (originalNativePoint S F.sourceChart z)) hv.symm

theorem originalNativeTangent_arrow_within (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) (v : Model 4) :
    let w := originalNativeArrowPoint S F z hz
    let hbase := originalNativeArrowPoint_base S F z hz
    (hbase.symm ▸ originalNativeTangent S F.sourceChart z v) =
      originalNativeTangent S F.targetChart w (fderivWithin ℝ F.change F.change.source z.val v) := by
  rw [fderivWithin_of_isOpen F.change.open_source hz]
  exact originalNativeTangent_arrow S F z hz v

#print axioms originalNativeTangent_eq_projection
#print axioms originalNativeTangent_arrow

end KnotHolonomy.P002I02
