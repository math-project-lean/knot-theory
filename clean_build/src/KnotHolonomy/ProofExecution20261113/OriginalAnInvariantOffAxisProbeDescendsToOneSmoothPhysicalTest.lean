import KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open private actual_axis_ball_branch from KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalAnInvariantOffAxisProbeDescendsToOneSmoothPhysicalTest

universe u

-- Take the preimage in the off-axis subtype before applying the
-- physical map. This uses the inclusion of the whole closed support.
private theorem compact_probe_image
    {P : Type u} [TopologicalSpace P] {D : Set (Model 4)}
    (φ : D → P) (hφ : Continuous φ) (F : Model 4 → ℝ)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ D) :
    IsCompact {q | ∃ z : D, z.val ∈ tsupport F ∧ φ z = q} := by
  let T : Set D := {z | z.val ∈ tsupport F}
  have hval : Subtype.val '' T = tsupport F := by
    apply Set.Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      exact hz
    · intro x hx
      exact ⟨⟨x, hs hx⟩, hx, rfl⟩
  have hT : IsCompact T := by
    rw [Subtype.isCompact_iff, hval]
    exact hc.isCompact
  exact hT.image hφ

-- Zero extension across the complement of the range uses a choice
-- only within each nonempty fiber. Invariance removes that choice.
private theorem physical_extension
    {P : Type u} [TopologicalSpace P] [T2Space P] {D : Set (Model 4)}
    (φ : D → P) (F : Model 4 → ℝ)
    (hinv : ∀ z w : D, φ z = φ w → F z.val = F w.val)
    (hc : IsCompact {q | ∃ z : D, z.val ∈ tsupport F ∧ φ z = q}) :
    ∃ χ : P → ℝ, HasCompactSupport χ ∧
      tsupport χ ⊆ {q | ∃ z : D, z.val ∈ tsupport F ∧ φ z = q} ∧
      ∀ z : D, χ (φ z) = F z.val := by
  let χ (q : P) : ℝ :=
    if h : ∃ z : D, φ z = q then F (Classical.choose h).val else 0
  have hval (z : D) : χ (φ z) = F z.val := by
    have h : ∃ w : D, φ w = φ z := ⟨z, rfl⟩
    unfold χ
    rw [dite_eq_left h]
    exact hinv _ z (Classical.choose_spec h)
  have hs : tsupport χ ⊆ {q | ∃ z : D, z.val ∈ tsupport F ∧ φ z = q} := by
    apply closure_minimal _ hc.isClosed
    intro q hq
    change χ q ≠ 0 at hq
    by_cases h : ∃ z : D, φ z = q
    · obtain ⟨z, rfl⟩ := h
      rw [hval] at hq
      exact ⟨z, subset_closure (show z.val ∈ Function.support F from hq), rfl⟩
    · exfalso
      apply hq
      unfold χ
      rw [dite_eq_right h]
  exact ⟨χ, hc.of_isClosed_subset (isClosed_tsupport χ) hs, hs, hval⟩

-- The forward branch is continuous at its center in the ambient
-- vector space. Restriction to the subtype gives continuity of φ.
private theorem continuous_off_axis_map
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) :
    Continuous (ASDAdjoint.coverPoint ν C) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let D := ASDAdjoint.OffAxisSource (G := G) ν C
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨e, L, hL, hzL, _, _, _, he, hforward, _, _, _⟩ :=
    actual_axis_ball_branch G hν C univ isOpen_univ z (mem_univ _)
  have hsub : ContinuousAt (Subtype.val : D → Model 4) z :=
    continuous_subtype_val.continuousAt
  have hgerm : ASDAdjoint.coverPoint ν C =ᶠ[𝓝 z] e ∘ Subtype.val := by
    filter_upwards [hsub.preimage_mem_nhds (hL.mem_nhds hzL)] with w hw
    exact (he w hw).symm
  exact (hforward.continuousAt.comp hsub).congr hgerm.symm

-- Local inverse branches prove smoothness on the image. The forward
-- germ then computes the derivative on the original tangent map.
private theorem read_physical_extension
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (F : Model 4 → ℝ) (hF : ContDiff ℝ ∞ F)
    (χ : ASDGeometry.Complement G → ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ := ASDAdjoint.coverPoint ν C
    let j := ASDAdjoint.coverTangent ν C
    (∀ z : D, χ (φ z) = F z.val) →
    ∀ z : D, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ (φ z) ∧
      ∀ v : Model 4, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D φ j hval z
  obtain ⟨e, L, hL, hzL, hLD, _, hLE, he, hforward, hback, htan, _⟩ :=
    actual_axis_ball_branch G hν C univ isOpen_univ z (mem_univ _)
  have hpoint : e z.val = φ z := he z hzL
  have hopen := e.isOpen_image_of_subset_source hL hLE
  have hmem : φ z ∈ e '' L := ⟨z.val, hzL, hpoint⟩
  have hgerm : χ =ᶠ[𝓝 (φ z)] F ∘ e.symm := by
    filter_upwards [hopen.mem_nhds hmem] with q hq
    obtain ⟨x, hx, rfl⟩ := hq
    let w : D := ⟨x, hLD hx⟩
    change χ (e x) = F (e.symm (e x))
    rw [e.left_inv (hLE hx), he w hx]
    exact hval w
  have hlift : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) ∞ F (e.symm (φ z)) :=
    hF.contDiffAt.contMDiffAt
  have hχ : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ (φ z) :=
    (hlift.comp (φ z) hback).congr_of_eventuallyEq hgerm
  refine ⟨hχ, ?_⟩
  intro v
  have hpull : (χ ∘ e) =ᶠ[𝓝 z.val] F := by
    filter_upwards [hL.mem_nhds hzL] with x hx
    let w : D := ⟨x, hLD hx⟩
    change χ (e x) = F x
    rw [he w hx]
    exact hval w
  have hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) χ (e z.val) := by
    rw [hpoint]
    exact hχ.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply z.val hd (hforward.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  rw [mfderiv_eq_fderiv, hpull.fderiv_eq, htan v, hpoint] at hc
  exact hc.symm

theorem an_invariant_off_axis_probe_descends_to_one_smooth_physical_test :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        ∀ F : E → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F → tsupport F ⊆ D →
          (∀ z w : D, φ z = φ w → F z.val = F w.val) →
          ∃ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
            HasCompactSupport χ ∧
            tsupport χ ⊆ {q | ∃ z : D, z.val ∈ tsupport F ∧ φ z = q} ∧
            (∀ z : D, χ (φ z) = F z.val) ∧
            ∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν s C D φ j E F hF hc hs hinv
  have hφ : Continuous φ :=
    continuous_off_axis_map G (Nat.ne_of_gt hν) C
  obtain ⟨χ, hcompact, hsupport, hval⟩ :=
    physical_extension φ F hinv (compact_probe_image φ hφ F hc hs)
  have hlocal := read_physical_extension G (Nat.ne_of_gt hν) C F hF χ hval
  refine ⟨χ, ?_, hcompact, hsupport, hval, fun z => (hlocal z).2⟩
  intro q
  by_cases hq : q ∈ tsupport χ
  · obtain ⟨z, _, rfl⟩ := hsupport hq
    exact (hlocal z).1
  · have hzero : χ =ᶠ[𝓝 q] (fun _ : P => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hq
    have hc₀ : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => (0 : ℝ)) q :=
      contMDiffAt_const
    exact hc₀.congr_of_eventuallyEq hzero

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        ∀ F : E → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F → tsupport F ⊆ D →
          (∀ z w : D, φ z = φ w → F z.val = F w.val) →
          ∃ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
            HasCompactSupport χ ∧
            tsupport χ ⊆ {q | ∃ z : D, z.val ∈ tsupport F ∧ φ z = q} ∧
            (∀ z : D, χ (φ z) = F z.val) ∧
            ∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v := an_invariant_off_axis_probe_descends_to_one_smooth_physical_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnInvariantOffAxisProbeDescendsToOneSmoothPhysicalTest
