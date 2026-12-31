import KnotHolonomy.ProofExecution20261113.OriginalAnInvariantOffAxisProbeDescendsToOneSmoothPhysicalTest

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

namespace KnotHolonomy.ProofExecution20261113.OriginalACompleteFiniteOrbitOfOnePuncturedProbeGivesTheSamePhysicalTest

universe u

theorem a_complete_finite_orbit_of_one_punctured_probe_gives_the_same_physical_test :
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
        ∀ (Ω : Set E) (Γ : Subgroup ((E ≃ₗᵢ[ℝ] E) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Γ],
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : E, O δ (O γ y) = O (δ * γ) y) →
          (∀ δ, O δ '' Ω = Ω) →
          (∀ δ, MapsTo (O δ) D D) →
          (∀ z w : D, φ z = φ w ↔ ∃ δ, O δ z.val = w.val) →
          ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
            let F := fun z : E => ∑ γ : Γ, f (O γ z)
            ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω ∩ D ∧
            ∃ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
              HasCompactSupport χ ∧
              tsupport χ ⊆ {q | ∃ z : D, z.val ∈ tsupport F ∧ φ z = q} ∧
              (∀ z : D, χ (φ z) = F z.val) ∧
              ∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν s C D φ j E Ω Γ instΓ O hmul hΩ hD hfib f hf hc hs F
  have hO (γ : Γ) : ContDiff ℝ ∞ (O γ) :=
    γ.val.1.toContinuousLinearEquiv.contDiff
  have hF : ContDiff ℝ ∞ F :=
    ContDiff.sum (s := Finset.univ) (f := fun γ x => f (O γ x))
      fun γ _ => hf.comp (hO γ)
  -- Use the finite union before closing the support of the sum.
  -- The original window need not be closed or open.
  let T : Set E := ⋃ γ : Γ, (O γ) ⁻¹' tsupport f
  have hT : IsCompact T :=
    isCompact_iUnion fun γ : Γ => (O γ).isCompact_preimage.mpr hc.isCompact
  have hFT : tsupport F ⊆ T := by
    apply closure_minimal _ hT.isClosed
    intro x hx
    change (∑ γ : Γ, f (O γ x)) ≠ 0 at hx
    by_contra hout
    apply hx
    refine Finset.sum_eq_zero ?_
    intro γ _
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    apply hout
    exact Set.mem_iUnion.mpr ⟨γ, ht⟩
  have hFc : HasCompactSupport F :=
    hT.of_isClosed_subset (isClosed_tsupport F) hFT
  have hFs : tsupport F ⊆ Ω ∩ D := by
    intro x hx
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp (hFT hx)
    have hm : O γ x ∈ Ω ∩ D := hs hγ
    have hinv : O γ⁻¹ (O γ x) = x := by
      exact (hmul γ⁻¹ γ x).trans (Eq.trans (congrArg (fun δ : Γ => O δ x) (inv_mul_cancel γ)) rfl)
    constructor
    · have himg : x ∈ O γ⁻¹ '' Ω := ⟨O γ x, hm.1, hinv⟩
      rwa [hΩ] at himg
    · have hback := hD γ⁻¹ hm.2
      rwa [hinv] at hback
  -- Right multiplication permutes the whole subgroup even if the
  -- projection onto its first factor has a nontrivial kernel.
  have hinvariant : ∀ z w : D, φ z = φ w → F z.val = F w.val := by
    intro z w heq
    obtain ⟨δ, hδ⟩ := (hfib z w).mp heq
    rw [← hδ]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight δ)
      (fun γ => f (O γ (O δ z.val))) (fun γ => f (O γ z.val)) ?_
    intro γ
    exact congrArg f (hmul γ δ z.val)
  refine ⟨hF, hFc, hFs, ?_⟩
  exact OriginalAnInvariantOffAxisProbeDescendsToOneSmoothPhysicalTest.an_invariant_off_axis_probe_descends_to_one_smooth_physical_test.{u}
    S hν s F hF hFc (fun _ hx => (hFs hx).2) hinvariant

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
        ∀ (Ω : Set E) (Γ : Subgroup ((E ≃ₗᵢ[ℝ] E) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Γ],
          let O := fun γ : Γ => γ.val.1.toHomeomorph;
          (∀ δ γ : Γ, ∀ y : E, O δ (O γ y) = O (δ * γ) y) →
          (∀ δ, O δ '' Ω = Ω) →
          (∀ δ, MapsTo (O δ) D D) →
          (∀ z w : D, φ z = φ w ↔ ∃ δ, O δ z.val = w.val) →
          ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω ∩ D →
            let F := fun z : E => ∑ γ : Γ, f (O γ z)
            ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω ∩ D ∧
            ∃ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
              HasCompactSupport χ ∧
              tsupport χ ⊆ {q | ∃ z : D, z.val ∈ tsupport F ∧ φ z = q} ∧
              (∀ z : D, χ (φ z) = F z.val) ∧
              ∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v := a_complete_finite_orbit_of_one_punctured_probe_gives_the_same_physical_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalACompleteFiniteOrbitOfOnePuncturedProbeGivesTheSamePhysicalTest
