import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

open OriginalOneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightSeparatesThePlateauFromThePuncturedRadius

variable {K : Representative} {disk : ImmersedDisk K}

/-- The ambient plateau can be chosen before fixing any scale. Specialize
the ambient replacement to the identity and the zero covector so that the
neighbourhood in its conclusion is available on the entire surface. -/
private theorem ambient_plateau (G : Completion.Geometry disk)
    (V : Set (Completion.Ambient disk)) (hV : IsOpen V)
    (hs : range (Completion.surfaceMap disk) ⊆ V) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let M := Completion.Ambient disk
    ∃ (σ : M → ℝ) (U : Set M),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V ∧
      IsOpen U ∧ range (Completion.surfaceMap disk) ⊆ U ∧ closure U ⊆ V ∧
      (∀ y ∈ closure U, σ y = 1) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro M
  let b : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ := fun _ => 0
  have hb : ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun t : TangentBundle (𝓡 4) M => b t.proj t.2) := by
    change ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun _ : TangentBundle (𝓡 4) M => (0 : ℝ))
    exact contMDiff_const
  have hid : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (id : M → M) V :=
    contMDiff_id.contMDiffOn
  obtain ⟨σ, _, U, hσ, hbounds, hsupp, ho, hAxis, hUV, _, _, _, hone, _⟩ :=
    oneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface
      G V hV hs id hid b hb ∅ (fun _ hy => False.elim hy.1)
  exact ⟨σ, U, hσ, hbounds, hsupp, ho, hAxis, hUV, fun y hy => (hone y hy).1⟩

/-- An ambient compact set can be pulled back to the open complement
after excising an open set containing the axis. -/
private theorem lift_excised (G : Completion.Geometry disk)
    (C U : Set (Completion.Ambient disk))
    (hc : IsCompact C) (ho : IsOpen U)
    (hs : range (Completion.surfaceMap disk) ⊆ U) :
    let P := ASDGeometry.Complement G
    let ι := fun q : P => q.val
    let D := ι ⁻¹' (C \ U)
    IsCompact D ∧ ι '' D = C \ U := by
  intro P ι D
  have he : ι '' D = C \ U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact hq
    · intro x hx
      have hn : x ∉ range (Completion.surfaceMap disk) :=
        fun h => hx.2 (hs h)
      let q : P := ⟨x, hn⟩
      exact ⟨q, hx, rfl⟩
  refine ⟨?_, he⟩
  apply Subtype.isCompact_iff.mpr
  change IsCompact (ι '' D)
  rw [he]
  exact hc.diff ho

/-- The lower bound only uses continuity on the portion of the tube
where the radius is defined geometrically. The compact set may be empty. -/
private theorem transition_gap (G : Completion.Geometry disk)
    (C U Ω : Set (Completion.Ambient disk)) (hc : IsCompact C)
    (ho : IsOpen U) (hs : range (Completion.surfaceMap disk) ⊆ U)
    (hC : C ⊆ Ω) (R : ASDGeometry.Complement G → ℝ) :
    let P := ASDGeometry.Complement G
    let ι := fun q : P => q.val
    let D := ι ⁻¹' (C \ U)
    ContinuousOn R (ι ⁻¹' Ω) → (∀ q, ι q ∈ Ω → 0 < R q) →
    ∃ δ : ℝ, 0 < δ ∧ IsCompact D ∧ ι '' D = C \ U ∧
      (∀ q ∈ D, δ ≤ R q) ∧
      (∀ q : P, ι q ∈ C → R q < δ → ι q ∈ U) := by
  intro P ι D hR hp
  obtain ⟨hd, he⟩ := lift_excised G C U hc ho hs
  have hsub : D ⊆ ι ⁻¹' Ω := fun _ hq => hC hq.1
  have hpos (q : P) (hq : q ∈ D) : 0 < R q := hp q (hsub hq)
  obtain ⟨δ, hδ, hlow⟩ := hd.exists_forall_le' (hR.mono hsub) hpos
  refine ⟨δ, hδ, hd, he, hlow, ?_⟩
  intro q hq hlt
  by_contra hn
  exact (not_lt_of_ge (hlow q ⟨hq, hn⟩)) hlt

/-- The radius need not have a continuous extension outside the tube.
Only its limits in the filters pulled back from points of the axis enter
the construction of the open inner neighbourhood. -/
private theorem inner_neighbourhood (G : Completion.Geometry disk)
    (U : Set (Completion.Ambient disk)) (ho : IsOpen U)
    (hs : range (Completion.surfaceMap disk) ⊆ U)
    (R : ASDGeometry.Complement G → ℝ) :
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let ι := fun q : P => q.val
    let S := range (Completion.surfaceMap disk)
    (∀ x ∈ S, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) →
    ∀ a : ℝ, 0 < a → ∃ W : Set M, IsOpen W ∧ S ⊆ W ∧ W ⊆ U ∧
      ∀ q : P, ι q ∈ W → R q < a := by
  intro M P ι S hlim a ha
  have hl : ∀ᶠ y in 𝓝ˢ S, y ∈ U ∧ ∀ q : P, ι q = y → R q < a := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have hsmall : ι ⁻¹' U ∈ comap ι (𝓝 x) :=
      preimage_mem_comap (ho.mem_nhds (hs hx))
    have ht : R ⁻¹' Iio a ∈ comap ι (𝓝 x) :=
      hlim x hx (Iio_mem_nhds ha)
    obtain ⟨W, hw, hW⟩ := mem_comap.mp (inter_mem hsmall ht)
    filter_upwards [ho.mem_nhds (hs hx), hw] with y hy hz
    refine ⟨hy, ?_⟩
    intro q he
    have hq : ι q ∈ W := he.symm ▸ hz
    exact (hW (show q ∈ ι ⁻¹' W from hq)).2
  obtain ⟨W, hw, hsw, hprop⟩ := eventually_nhdsSet_iff_exists.mp hl
  exact ⟨W, hw, hsw, fun _ hy => (hprop _ hy).1,
    fun q hq => (hprop _ hq).2 q rfl⟩

/-- All transition shells on the retained side are compact in the open
manifold. First remove a smaller open neighbourhood in the ambient space,
then impose the two closed radial inequalities on that compact piece. -/
private theorem compact_shell (G : Completion.Geometry disk)
    (C W Ω : Set (Completion.Ambient disk)) (hc : IsCompact C)
    (hw : IsOpen W) (hs : range (Completion.surfaceMap disk) ⊆ W)
    (hC : C ⊆ Ω) (R : ASDGeometry.Complement G → ℝ) (r b : ℝ) :
    let P := ASDGeometry.Complement G
    let ι := fun q : P => q.val
    let H := actualCompletedHeight disk
    ContinuousOn R (ι ⁻¹' Ω) →
    (∀ q : P, ι q ∈ W → R q < r / 2) →
    let L := {q : P | ι q ∈ C ∧ H (ι q) ≤ b ∧ R q ∈ Icc (r / 2) r}
    IsCompact L ∧ IsCompact (ι '' L) := by
  intro P ι H hR hsmall L
  let D := ι ⁻¹' (C \ W)
  have hd : IsCompact D := (lift_excised G C W hc hw hs).1
  have hi : Continuous ι := continuous_subtype_val
  have ht : Continuous (H ∘ ι) := (actualCompletedHeight_continuous disk).comp hi
  have hdR : ContinuousOn R D := hR.mono (fun _ hq => hC hq.1)
  have hclosed : IsClosed (D ∩ R ⁻¹' Icc (r / 2) r) :=
    hdR.preimage_isClosed_of_isClosed hd.isClosed isClosed_Icc
  have hc₁ : IsCompact (D ∩ R ⁻¹' Icc (r / 2) r) :=
    hd.of_isClosed_subset hclosed inter_subset_left
  have hc₂ : IsCompact ((D ∩ R ⁻¹' Icc (r / 2) r) ∩ (H ∘ ι) ⁻¹' Iic b) :=
    hc₁.inter_right (isClosed_Iic.preimage ht)
  have heq : L = (D ∩ R ⁻¹' Icc (r / 2) r) ∩ (H ∘ ι) ⁻¹' Iic b := by
    ext q
    constructor
    · intro h
      have hn : ι q ∉ W := fun hq => (not_lt_of_ge h.2.2.1) (hsmall q hq)
      exact ⟨⟨⟨h.1, hn⟩, h.2.2⟩, h.2.1⟩
    · intro h
      exact ⟨h.1.1.1, h.2, h.1.2⟩
  rw [heq]
  exact ⟨hc₂, hc₂.image hi⟩

/-- A profile can be changed after the ambient cutoff has been chosen.
The proof at a point outside its closed support never differentiates the
arbitrary values of R on the other side of the tube boundary. -/
private theorem smooth_profile (G : Completion.Geometry disk)
    (Ω : Set (Completion.Ambient disk)) (ho : IsOpen Ω)
    (σ : Completion.Ambient disk → ℝ)
    (R : ASDGeometry.Complement G → ℝ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let ι := fun q : P => q.val
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ → tsupport σ ⊆ Ω →
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ R (ι ⁻¹' Ω) →
    (∀ q : P, ι q ∉ tsupport σ → (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 0) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (σ ∘ ι) ∧
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      let ψ := fun q : P => 1 - σ (ι q) * χ (R q)
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
      (∀ q : P, ι q ∉ tsupport σ → ψ =ᶠ[𝓝 q] fun _ => 1) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P ι hσ hs hR hoff
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ ι :=
    contMDiff_subtype_val (U := G.complementOpen)
  have hσi := hσ.comp hi
  refine ⟨hσi, ?_⟩
  intro χ hχ ψ
  have hout (q : P) (hq : ι q ∉ tsupport σ) : ψ =ᶠ[𝓝 q] fun _ => 1 := by
    filter_upwards [hoff q hq] with p hp
    change σ (ι p) = 0 at hp
    change 1 - σ (ι p) * χ (R p) = 1
    rw [hp, zero_mul, sub_zero]
  refine ⟨?_, hout⟩
  intro q
  have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => (1 : ℝ)) q :=
    contMDiffAt_const
  by_cases hq : ι q ∈ tsupport σ
  · have hmem : q ∈ ι ⁻¹' Ω := hs hq
    have hr := hR.contMDiffAt ((ho.preimage hi.continuous).mem_nhds hmem)
    have hc := (hχ.contMDiff (R q)).comp q hr
    exact h1.sub ((hσi q).mul hc)
  · exact h1.congr_of_eventuallyEq (hout q hq)

theorem physical_height_separates_the_plateau_from_the_punctured_radius :
∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
    letI := G.ambientCharts; letI := G.ambientManifold
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let H := actualCompletedHeight disk
    let sigmaSet := range (Completion.surfaceMap disk)
    let ι := fun q : P => q.val
    ∀ V Ω : Set M, IsOpen V → sigmaSet ⊆ V → IsOpen Ω → V ⊆ Ω →
    ∀ R : P → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ R (ι ⁻¹' Ω) →
    (∀ q, ι q ∈ Ω → 0 < R q) →
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) →
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
      let C := {y : M | H y ≤ 7 / 4} ∩ tsupport σ
      let D := ι ⁻¹' (C \ U)
      IsCompact C ∧ IsCompact D ∧ ι '' D = C \ U ∧
      (∀ q ∈ D, δ ≤ R q) ∧
      (∀ q : P, ι q ∉ tsupport σ → (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 0) ∧
      (∀ q : P, ι q ∈ U → (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ q : P, ι q ∈ C → R q < δ → ι q ∈ U) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (σ ∘ ι) ∧
      (∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        let ψ := fun q : P => 1 - σ (ι q) * χ (R q)
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
        (∀ q : P, ι q ∉ tsupport σ → ψ =ᶠ[𝓝 q] fun _ => 1)) ∧
      (∀ a : ℝ, 0 < a →
        ∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
          ∀ q : P, ι q ∈ W → 0 < R q ∧ R q < a ∧ σ (ι q) = 1) ∧
      ∀ r : ℝ, 0 < r → r < δ →
        ∀ b : ℝ, b ≤ 7 / 4 →
        let L := {q : P | H (ι q) ≤ b ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
        IsCompact L ∧ IsCompact (ι '' L) ∧
        ι '' L ⊆ U ∧ ι '' L ⊆ V ∧
        ∀ q ∈ L, ι q ∈ U ∧ (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ R q ∧ 0 < R q := by
  intro K disk G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro M P H sigmaSet ι V Ω hV hAxis hΩ hVΩ R hR hp hlim
  obtain ⟨σ, U, hσ, hb, hs, ho, hsu, hcl, hone⟩ := ambient_plateau G V hV hAxis
  let C := {y : M | H y ≤ 7 / 4} ∩ tsupport σ
  have hK : IsCompact {y : M | H y ≤ 7 / 4} :=
    actualCompletedHeight_sublevel_isCompact disk (7 / 4) (by norm_num)
  have hc : IsCompact C := hK.inter_right (isClosed_tsupport σ)
  have hC : C ⊆ Ω := fun _ hy => hVΩ (hs hy.2)
  have hUV : U ⊆ V := subset_closure.trans hcl
  obtain ⟨δ, hδ, hd, he, hlow, hgap⟩ :=
    transition_gap G C U Ω hc ho hsu hC R hR.continuousOn hp
  have hi : Continuous ι := continuous_subtype_val
  have hoff (q : P) (hq : ι q ∉ tsupport σ) :
      (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 0 := by
    have hz : ∀ᶠ y in 𝓝 (ι q), σ y = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hq
    exact (hi.tendsto q).eventually hz
  have hon (q : P) (hq : ι q ∈ U) :
      (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1 := by
    filter_upwards [(ho.preimage hi).mem_nhds (show q ∈ ι ⁻¹' U from hq)] with p h
    exact hone (ι p) (subset_closure h)
  have hinner (a : ℝ) (ha : 0 < a) :
      ∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
        ∀ q : P, ι q ∈ W → 0 < R q ∧ R q < a ∧ σ (ι q) = 1 := by
    obtain ⟨W, hw, hsw, hwu, hsmall⟩ := inner_neighbourhood G U ho hsu R hlim a ha
    refine ⟨W, hw, hsw, hwu, ?_⟩
    intro q hq
    have hu := hwu hq
    exact ⟨hp q (hVΩ (hUV hu)), hsmall q hq, hone _ (subset_closure hu)⟩
  obtain ⟨hσi, hprof⟩ := smooth_profile G Ω hΩ σ R hσ (hs.trans hVΩ) hR hoff
  refine ⟨σ, U, δ, hσ, hb, hs, ho, hsu, hcl, hone, hδ, hc, hd, he,
    hlow, hoff, hon, hgap, hσi, hprof, hinner, ?_⟩
  intro r hr hrd b hble L
  obtain ⟨W, hw, hsw, _, hwR⟩ := hinner (r / 2) (half_pos hr)
  have hsmall (q : P) (hq : ι q ∈ W) : R q < r / 2 := (hwR q hq).2.1
  have hcompat : L = {q : P | ι q ∈ C ∧ H (ι q) ≤ b ∧ R q ∈ Icc (r / 2) r} := by
    ext q
    constructor
    · intro h
      exact ⟨⟨le_trans h.1 hble, h.2.1⟩, h.1, h.2.2⟩
    · intro h
      exact ⟨h.2.1, h.1.2, h.2.2⟩
  have hboth : IsCompact L ∧ IsCompact (ι '' L) := by
    rw [hcompat]
    exact compact_shell G C W Ω hc hw hsw hC R r b hR.continuousOn hsmall
  have hplateau (q : P) (hq : q ∈ L) : ι q ∈ U := by
    have hy : ι q ∈ C := ⟨le_trans hq.1 hble, hq.2.1⟩
    exact hgap q hy (lt_of_le_of_lt hq.2.2.2 hrd)
  have hsub : ι '' L ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    exact hplateau q hq
  refine ⟨hboth.1, hboth.2, hsub, hsub.trans hUV, ?_⟩
  intro q hq
  have hu := hplateau q hq
  have hmem : q ∈ ι ⁻¹' Ω := hVΩ (hUV hu)
  exact ⟨hu, hon q hu, hR.contMDiffAt ((hΩ.preimage hi).mem_nhds hmem), hp q hmem⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
    letI := G.ambientCharts; letI := G.ambientManifold
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let H := actualCompletedHeight disk
    let sigmaSet := range (Completion.surfaceMap disk)
    let ι := fun q : P => q.val
    ∀ V Ω : Set M, IsOpen V → sigmaSet ⊆ V → IsOpen Ω → V ⊆ Ω →
    ∀ R : P → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ R (ι ⁻¹' Ω) →
    (∀ q, ι q ∈ Ω → 0 < R q) →
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) →
    ∃ (σ : M → ℝ) (U : Set M) (δ : ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ ∧
      (∀ y, 0 ≤ σ y ∧ σ y ≤ 1) ∧ tsupport σ ⊆ V ∧
      IsOpen U ∧ sigmaSet ⊆ U ∧ closure U ⊆ V ∧
      (∀ y ∈ closure U, σ y = 1) ∧ 0 < δ ∧
      let C := {y : M | H y ≤ 7 / 4} ∩ tsupport σ
      let D := ι ⁻¹' (C \ U)
      IsCompact C ∧ IsCompact D ∧ ι '' D = C \ U ∧
      (∀ q ∈ D, δ ≤ R q) ∧
      (∀ q : P, ι q ∉ tsupport σ → (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 0) ∧
      (∀ q : P, ι q ∈ U → (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ q : P, ι q ∈ C → R q < δ → ι q ∈ U) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (σ ∘ ι) ∧
      (∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        let ψ := fun q : P => 1 - σ (ι q) * χ (R q)
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
        (∀ q : P, ι q ∉ tsupport σ → ψ =ᶠ[𝓝 q] fun _ => 1)) ∧
      (∀ a : ℝ, 0 < a →
        ∃ W : Set M, IsOpen W ∧ sigmaSet ⊆ W ∧ W ⊆ U ∧
          ∀ q : P, ι q ∈ W → 0 < R q ∧ R q < a ∧ σ (ι q) = 1) ∧
      ∀ r : ℝ, 0 < r → r < δ →
        ∀ b : ℝ, b ≤ 7 / 4 →
        let L := {q : P | H (ι q) ≤ b ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
        IsCompact L ∧ IsCompact (ι '' L) ∧
        ι '' L ⊆ U ∧ ι '' L ⊆ V ∧
        ∀ q ∈ L, ι q ∈ U ∧ (σ ∘ ι) =ᶠ[𝓝 q] (fun _ => 1) ∧
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ R q ∧ 0 < R q := physical_height_separates_the_plateau_from_the_punctured_radius

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightSeparatesThePlateauFromThePuncturedRadius
