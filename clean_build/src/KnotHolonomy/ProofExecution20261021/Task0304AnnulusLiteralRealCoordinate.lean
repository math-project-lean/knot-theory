import KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPlaneDifferential
import KnotHolonomy.ProofExecution20261021.Task0304NativeCircleChartClockFactor
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.Instances.Icc

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304AnnulusLiteralRealCoordinate

open Task0304NativeSeamPlaneDifferential

abbrev ActualAnnulus := Circle × ↥(Icc (-1 : ℝ) 1)

abbrev ActualAnnulusInterior : Set ActualAnnulus :=
  {p | -1 < p.2.val ∧ p.2.val < 1}

private abbrev RealInterior : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private def actualInteriorProduct : ↥ActualAnnulusInterior ≃ₜ Circle × ↥RealInterior where
  toFun p := (p.val.1, ⟨p.val.2.val, p.property⟩)
  invFun p := ⟨(p.1, ⟨p.2.val, p.2.property.1.le, p.2.property.2.le⟩), p.2.property⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun :=
    continuous_subtype_val.fst.prodMk
      ((continuous_subtype_val.snd.subtype_val).subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk ((continuous_snd.subtype_val).subtype_mk _)).subtype_mk _

/-- The native circle chart is retained; the annulus parameter is literally its real value.
This is an actual partial homeomorphism and coordinate formula, not an orientation or
maximal-atlas membership assertion. -/
theorem actual_annulus_chart_with_literal_real_coordinate (z0 : Circle) :
    let E := extChartAt (𝓡 1) z0
    ∃ chi : OpenPartialHomeomorph ↥ActualAnnulusInterior (EuclideanSpace ℝ (Fin 2)),
      chi.source = {p | p.val.1 ∈ E.source} ∧
      chi.target = seam_plane_to_native_model ⁻¹' (E.target ×ˢ Ioo (-1 : ℝ) 1) ∧
      (∀ p : ↥ActualAnnulusInterior,
        chi p = seam_plane_to_native_model.symm (E p.val.1, p.val.2.val)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x ∈ chi.target →
        ((chi.symm x).val.1, (chi.symm x).val.2.val) =
          (E.symm ((seam_plane_to_native_model x).1),
            (seam_plane_to_native_model x).2)) ∧
      (∀ p : ↥ActualAnnulusInterior, p.val.1 = z0 → p ∈ chi.source) := by
  let E := extChartAt (𝓡 1) z0
  have hT : Nonempty ↥RealInterior := ⟨⟨0, by constructor <;> norm_num⟩⟩
  let R : OpenPartialHomeomorph ↥RealInterior ℝ :=
    RealInterior.openPartialHomeomorphSubtypeCoe hT
  let C : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)) :=
    chartAt (EuclideanSpace ℝ (Fin 1)) z0
  have hC : C.toPartialEquiv = E := by
    simp [C, E, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv]
  have hCsource : C.source = E.source := congrArg PartialEquiv.source hC
  have hCtarget : C.target = E.target := congrArg PartialEquiv.target hC
  let P := C.prod R
  let chi : OpenPartialHomeomorph ↥ActualAnnulusInterior (EuclideanSpace ℝ (Fin 2)) :=
    (actualInteriorProduct.toOpenPartialHomeomorph.trans P).transHomeomorph
      seam_plane_to_native_model.symm.toHomeomorph
  have hsource : chi.source = {p | p.val.1 ∈ E.source} := by
    ext p
    change (True ∧ (p.val.1 ∈ C.source ∧ (actualInteriorProduct p).2 ∈ R.source)) ↔
      p.val.1 ∈ E.source
    rw [hCsource]
    simp [R]
  have hPtarget : P.target = E.target ×ˢ Ioo (-1 : ℝ) 1 := by
    simp [P, R, OpenPartialHomeomorph.prod_target, hCtarget]
  have htarget : chi.target =
      seam_plane_to_native_model ⁻¹' (E.target ×ˢ Ioo (-1 : ℝ) 1) := by
    ext x
    change ((seam_plane_to_native_model x) ∈ P.target ∧
      P.symm (seam_plane_to_native_model x) ∈ (Set.univ : Set (Circle × ↥RealInterior))) ↔ _
    rw [hPtarget]
    simp
  have hforward (p : ↥ActualAnnulusInterior) :
      chi p = seam_plane_to_native_model.symm (E p.val.1, p.val.2.val) := by
    change seam_plane_to_native_model.symm (C p.val.1, p.val.2.val) = _
    rw [show C p.val.1 = E p.val.1 from congrArg (fun e => e p.val.1) hC]
  refine ⟨chi, hsource, htarget, hforward, ?_, ?_⟩
  · intro x hx
    have hq := chi.map_target hx
    rw [hsource] at hq
    have hright := congrArg seam_plane_to_native_model (chi.right_inv hx)
    rw [hforward] at hright
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hright
    apply Prod.ext
    · have hfirst := congrArg Prod.fst hright
      have hfirst' := congrArg E.symm hfirst
      simpa only [E.left_inv hq] using hfirst'
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) × ℝ => v.2) hright
  · intro p hp
    rw [hsource]
    change p.val.1 ∈ E.source
    rw [hp]
    exact mem_extChartAt_source z0

/-- At every actual interior center the native Icc chart is the left chart.
Its real coordinate is exactly r+1; the affine extension has derivative one. -/
theorem actual_native_icc_interior_coordinate
    (r0 : ↥(Icc (-1 : ℝ) 1)) (hr0 : r0.val < 1) :
    letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
    (∀ r : ↥(Icc (-1 : ℝ) 1),
      ((extChartAt (𝓡∂ 1) r0) r) 0 = r.val + 1) ∧
    (∀ t : ℝ, HasDerivAt (fun r : ℝ => r + 1) 1 t) := by
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  constructor
  · intro r
    simp [extChartAt, Icc_chartedSpaceChartAt_of_le_top hr0, IccLeftChart_apply]
  · intro t
    simpa using (hasDerivAt_id t).add_const 1

/-- The two identity-map inputs are precisely the two conclusions supplied for the SAME
chosen cAI by
`Task0304OriginalSliceAnnulusInteriorOrdinaryAtlas.original_slice_annulus_interior_ordinary_atlas`
and `Task0304AnnulusInteriorOrdinaryImmersion.annulus_interior_ordinary_immersion`.
The native-chart equality input is also their exact public conclusion for that same cAI.
They add no orientation or sign hypothesis to the original geometric problem. -/
theorem actual_annulus_chart_with_literal_real_coordinate_smooth
    (hAIOpen : IsOpen ActualAnnulusInterior)
    (cAI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥ActualAnnulusInterior)
    (hOrdinaryToNative :
      letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
      letI : ChartedSpace
          (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
          ↥ActualAnnulusInterior :=
        (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus).instChartedSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥ActualAnnulusInterior := cAI
      ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) ∞
        (id : ↥ActualAnnulusInterior → ↥ActualAnnulusInterior))
    (hNativeToOrdinary :
      letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
      letI : ChartedSpace
          (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
          ↥ActualAnnulusInterior :=
        (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus).instChartedSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥ActualAnnulusInterior := cAI
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞
        (id : ↥ActualAnnulusInterior → ↥ActualAnnulusInterior))
    (hNativeChart :
      letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
      letI : ChartedSpace
          (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
          ↥ActualAnnulusInterior :=
        (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus).instChartedSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥ActualAnnulusInterior := cAI
      ∀ p : ↥ActualAnnulusInterior,
        (chartAt (EuclideanSpace ℝ (Fin 2)) p).toPartialEquiv =
          (extChartAt ((𝓡 1).prod (𝓡∂ 1)) p).transEquiv
            Task0304InteriorProductSurfaceOrdinaryAtlas.nativeProductToPlane.toHomeomorph.toEquiv) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥ActualAnnulusInterior := cAI
    ∀ z0 : Circle,
      let E := extChartAt (𝓡 1) z0
      ∃ chi : OpenPartialHomeomorph ↥ActualAnnulusInterior (EuclideanSpace ℝ (Fin 2)),
        chi.source = {p | p.val.1 ∈ E.source} ∧
        chi.target = seam_plane_to_native_model ⁻¹' (E.target ×ˢ Ioo (-1 : ℝ) 1) ∧
        (∀ p : ↥ActualAnnulusInterior,
          chi p = seam_plane_to_native_model.symm (E p.val.1, p.val.2.val)) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), x ∈ chi.target →
          ((chi.symm x).val.1, (chi.symm x).val.2.val) =
            (E.symm ((seam_plane_to_native_model x).1),
              (seam_plane_to_native_model x).2)) ∧
        ContMDiffOn (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ chi chi.source ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ chi.symm chi.target ∧
        (∀ p : ↥ActualAnnulusInterior, p.val.1 = z0 →
          ∀ q : ↥ActualAnnulusInterior,
            (chartAt (EuclideanSpace ℝ (Fin 2)) p) q =
              chi q + EuclideanSpace.single 1 1) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2),
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) =>
            y + EuclideanSpace.single 1 1)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x) := by
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  letI : ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
      ↥ActualAnnulusInterior :=
    (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus).instChartedSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥ActualAnnulusInterior := cAI
  intro z0
  let E := extChartAt (𝓡 1) z0
  obtain ⟨chi, hs, ht, hf, hi, hc⟩ :=
    actual_annulus_chart_with_literal_real_coordinate z0
  have hinc : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun p : ↥ActualAnnulusInterior => p.val) := by
    have hsub : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
        (Subtype.val :
          (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus) →
            ActualAnnulus) := contMDiff_subtype_val
    simpa only [Function.comp_def, id_eq] using hsub.comp hOrdinaryToNative
  have hz : ContMDiff (𝓡 2) (𝓡 1) ∞
      (fun p : ↥ActualAnnulusInterior => p.val.1) := contMDiff_fst.comp hinc
  have hr : ContMDiff (𝓡 2) 𝓘(ℝ) ∞
      (fun p : ↥ActualAnnulusInterior => p.val.2.val) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp hinc)
  have hangle : ContMDiffOn (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun p : ↥ActualAnnulusInterior => E p.val.1) chi.source := by
    apply (contMDiffOn_extChartAt (I := 𝓡 1) (x := z0)).comp hz.contMDiffOn
    intro p hp
    rw [hs] at hp
    change p.val.1 ∈ E.source at hp
    change p.val.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) z0).source
    simpa only [E, extChartAt_source] using hp
  have hlinear : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ seam_plane_to_native_model.symm :=
    seam_plane_to_native_model.symm.contDiff.contMDiff
  have hforward : ContMDiffOn (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      chi chi.source := by
    have hpair := hangle.prodMk hr.contMDiffOn
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hpair
    have h := hlinear.comp_contMDiffOn hpair
    have heq : (chi : ↥ActualAnnulusInterior → EuclideanSpace ℝ (Fin 2)) =
        (fun p => seam_plane_to_native_model.symm (E p.val.1, p.val.2.val)) := funext hf
    simpa only [heq, Function.comp_def] using h
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨chi.target, chi.open_target⟩
  let inv : U → ↥ActualAnnulusInterior := fun x => chi.symm x.val
  have hInvCont : Continuous inv := continuousOn_iff_continuous_restrict.mp chi.continuousOn_symm
  have hseam : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ)) ∞
      (fun x : U => seam_plane_to_native_model x.val) := by
    have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) ∞
        (fun x : U => seam_plane_to_native_model x.val) :=
      seam_plane_to_native_model.contDiff.contMDiff.comp contMDiff_subtype_val
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hInvFirst : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞
      (fun x : U => (inv x).val.1) := by
    have h := (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) z0).comp_contMDiff
      (contMDiff_fst.comp hseam) (by
        intro x
        have hx := x.property
        change x.val ∈ chi.target at hx
        rw [ht] at hx
        exact hx.1)
    have heq : (fun x : U => (inv x).val.1) =
        (fun x : U => E.symm ((seam_plane_to_native_model x.val).1)) := by
      funext x
      exact congrArg Prod.fst (hi x.val x.property)
    rw [heq]
    simpa only [Function.comp_def, E] using h
  have hInvSecond : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 1) ∞
      (fun x : U => (inv x).val.2) := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    refine ⟨hInvCont.subtype_val.snd, ?_⟩
    have heq : (fun x : U => (inv x).val.2.val) =
        (fun x : U => (seam_plane_to_native_model x.val).2) := by
      funext x
      exact congrArg Prod.snd (hi x.val x.property)
    simpa only [Function.comp_def, heq] using (contMDiff_snd.comp hseam)
  have hInvNative : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((𝓡 1).prod (𝓡∂ 1)) ∞ inv := by
    apply (ContMDiff.subtypeVal_comp_iff
      (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus) inv).mp
    exact hInvFirst.prodMk hInvSecond
  have hInvOrdinary := hNativeToOrdinary.comp hInvNative
  have hback : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞
      chi.symm chi.target := by
    intro x hx
    have h := hInvOrdinary.contMDiffAt (x := (⟨x, hx⟩ : U))
    exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt
  refine ⟨chi, hs, ht, hf, hi, hforward, hback, ?_, ?_⟩
  · intro p hp q
    have h := congrArg
      (fun e : PartialEquiv ↥ActualAnnulusInterior (EuclideanSpace ℝ (Fin 2)) => e q)
      (hNativeChart p)
    change (chartAt (EuclideanSpace ℝ (Fin 2)) p).toPartialEquiv q = _
    rw [h, hf q]
    ext i
    fin_cases i
    · change ((extChartAt (𝓡 1) p.val.1) q.val.1) 0 =
        ((extChartAt (𝓡 1) z0) q.val.1) 0 + 0
      simp only [hp, add_zero]
    · change ((extChartAt (𝓡∂ 1) p.val.2) q.val.2) 0 = q.val.2.val + 1
      exact (actual_native_icc_interior_coordinate p.val.2 p.property.2).1 q.val.2
  · intro x
    simpa using (hasFDerivAt_id x).add_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

end KnotHolonomy.ProofExecution20261021.Task0304AnnulusLiteralRealCoordinate
