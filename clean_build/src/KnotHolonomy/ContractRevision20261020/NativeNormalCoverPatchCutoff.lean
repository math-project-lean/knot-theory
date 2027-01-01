import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCompactLp
import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs

/-! A full-cover cutoff for a genuine ambient neighborhood. Every sheet
over a compact inner normal-coordinate neighborhood is covered by the
same cutoff. Its outer support is kept inside any specified ambient open
set, so the later physical energy lies in the required enlarged slab. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverPatchCutoff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeNormalComplementChart NativeNormalCoverCompactLp
open NativeNormalCoverSections

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualNormalCover_ambient_patch_cutoff (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) (q₀ : ASDGeometry.Complement G)
    (p : Completion.Ambient d) (hp : p ∈ C.chart.target)
    (A : Set (Completion.Ambient d)) (hA : IsOpen A) (hpA : p ∈ A) :
    ∃ Q : Set (Model 4), IsCompact Q ∧ Q ⊆ C.chart.source ∧
      ∃ psi : Model 4 → ℝ, ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧
        tsupport psi ⊆ ASDGeometry.uniformizingSource G nu C ∧
        (actualNormalComplementChart G C q₀ ''
          actualCompactNormalCoordinates G nu C q₀ (tsupport psi)) ⊆
            (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' A ∧
        ∃ V : Set (Completion.Ambient d), IsOpen V ∧ p ∈ V ∧
          (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' V =
            actualNormalComplementChart G C q₀ ''
              (interior Q ∩ (actualNormalComplementChart G C q₀).source) ∧
          ∀ z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
            (interior Q ∩ (actualNormalComplementChart G C q₀).source), psi z = 1 := by
  let y := C.chart.symm p
  let O := C.chart.source ∩ C.chart ⁻¹' A
  have hO : IsOpen O := C.chart.isOpen_inter_preimage hA
  have hy : y ∈ O := ⟨C.chart.map_target hp,by
    change C.chart (C.chart.symm p) ∈ A
    rwa [C.chart.right_inv hp]⟩
  obtain ⟨Q,hQ,hyQ,hQO⟩ := exists_compact_between isCompact_singleton hO
    (singleton_subset_iff.mpr hy)
  have hQsource : Q ⊆ C.chart.source := hQO.trans inter_subset_left
  have hP : IsCompact (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' Q) :=
    actualNormalUniformizingCoordinates_preimage_isCompact nu Q hQ
  have hU : IsOpen (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' O) :=
    hO.preimage (ASDGeometry.normalUniformizingCoordinates_continuous nu)
  obtain ⟨psi,hpsi,hcompact,hsub,hone,hrange⟩ := nativeCompactCutoff_exists
    (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' Q)
    (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' O) hP hU (preimage_mono hQO)
  refine ⟨Q,hQ,hQsource,psi,hpsi,hcompact,?_,?_,C.chart '' interior Q,?_,?_,?_,?_⟩
  · exact hsub.trans (preimage_mono inter_subset_left)
  · rintro q ⟨w,⟨⟨z,hz,rfl⟩,hw⟩,rfl⟩
    change (actualNormalComplementChart G C q₀
      (ASDGeometry.normalUniformizingCoordinates nu z)).val ∈ A
    rw [actualNormalComplementChart_val G C q₀ _ hw]
    exact (hsub hz).2
  · exact C.chart.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hQsource)
  · exact ⟨y,hyQ (mem_singleton y),C.chart.right_inv hp⟩
  · ext q
    constructor
    · rintro ⟨w,hw,he⟩
      have hws : w ∈ (actualNormalComplementChart G C q₀).source := by
        rw [actualNormalComplementChart_source]
        refine ⟨hQsource (interior_subset hw),?_⟩
        change C.chart w ∉ range (Completion.surfaceMap d)
        rw [he]
        exact q.property
      refine ⟨w,⟨hw,hws⟩,?_⟩
      apply Subtype.ext
      exact (actualNormalComplementChart_val G C q₀ w hws).trans he
    · rintro ⟨w,⟨hw,hws⟩,rfl⟩
      exact ⟨w,hw,(actualNormalComplementChart_val G C q₀ w hws).symm⟩
  · intro z hz
    apply hone z
    change ASDGeometry.normalUniformizingCoordinates nu z ∈ Q
    exact interior_subset hz.1

#print axioms actualNormalCover_ambient_patch_cutoff

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverPatchCutoff
