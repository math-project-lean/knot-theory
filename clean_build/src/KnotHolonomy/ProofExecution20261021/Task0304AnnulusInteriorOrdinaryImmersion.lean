import KnotHolonomy.Unknotting.SphereChart
import KnotHolonomy.ProofExecution20261021.Task0304InteriorProductSurfaceOrdinaryAtlas
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.NormNum

noncomputable section
open Set Function _root_.Topology Manifold IsManifold
open scoped _root_.Topology Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0304AnnulusInteriorOrdinaryImmersion
open KnotHolonomy.Unknotting.SphereChart (E4)

local instance : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

/-- On the actual strict interior of the given native annulus, the actual
restricted map remains smooth with injective differential in the ordinary
plane model. The native chart is exactly the inherited `Opens` chart. -/
theorem annulus_interior_ordinary_immersion
    (F : (Circle × ↥(Set.Icc (-1 : ℝ) 1)) → E4)
    (hF : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞ F)
    (hFImm : ∀ p : Circle × ↥(Set.Icc (-1 : ℝ) 1),
      Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) F p)) :
    let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
    let AI : Set A := {p | -1 < p.2.val ∧ p.2.val < 1}
    ∃ hAIOpen : IsOpen AI,
      letI : ChartedSpace
          (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) ↥AI :=
        (⟨AI, hAIOpen⟩ : TopologicalSpace.Opens A).instChartedSpace
      ∃ cAI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥AI,
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥AI := cAI
        IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ ↥AI ∧
        (∀ p : ↥AI, ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint p) ∧
        IsManifold (𝓡 2) ∞ ↥AI ∧
        ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ (id : ↥AI → ↥AI) ∧
        ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) ∞ (id : ↥AI → ↥AI) ∧
        (∀ p : ↥AI,
          (chartAt (EuclideanSpace ℝ (Fin 2)) p).toPartialEquiv =
            (extChartAt ((𝓡 1).prod (𝓡∂ 1)) p).transEquiv
              Task0304InteriorProductSurfaceOrdinaryAtlas.nativeProductToPlane.toHomeomorph.toEquiv) ∧
        ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ (fun p : ↥AI => F p.val) ∧
        (∀ p : ↥AI,
          Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) (fun q : ↥AI => F q.val) p)) := by
  intro A AI
  have hAIOpen : IsOpen AI := by
    change IsOpen ((fun p : A => p.2.val) ⁻¹' Set.Ioo (-1 : ℝ) 1)
    exact isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
  let U : TopologicalSpace.Opens A := ⟨AI, hAIOpen⟩
  letI : ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) ↥AI :=
    U.instChartedSpace
  letI hNative : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ ↥AI :=
    inferInstanceAs (IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ U)
  have hInterior : ∀ p : ↥AI, ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint p := by
    intro p
    have ht : (𝓡∂ 1).IsInteriorPoint p.val.2 :=
      Icc_isInteriorPoint_interior p.property
    have hc : (𝓡 1).IsInteriorPoint p.val.1 :=
      _root_.BoundarylessManifold.isInteriorPoint
    have hA : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint p.val := by
      change p.val ∈ ((𝓡 1).prod (𝓡∂ 1)).interior A
      rw [ModelWithCorners.interior_prod]
      exact ⟨hc, ht⟩
    exact (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val
      (I := (𝓡 1).prod (𝓡∂ 1)) (u := U) (x := p)).2 hA
  obtain ⟨cAI, hcAI⟩ :=
    Task0304InteriorProductSurfaceOrdinaryAtlas.interior_product_ordinary_atlas
      (↥AI) hInterior
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥AI := cAI
  rcases hcAI with ⟨hOrdinary, hNO, hON, hChart⟩
  letI : IsManifold (𝓡 2) ∞ ↥AI := hOrdinary
  have hVal : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (Subtype.val : U → A) :=
    contMDiff_subtype_val (U := U)
  have hValImm : ∀ p : U,
      Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1))
        (Subtype.val : U → A) p) := by
    intro p
    exact (IsImmersionOfComplement.of_opens.{_, _, _, _, 0}
      (I := (𝓡 1).prod (𝓡∂ 1)) (n := ∞) U).mfderiv_injective (by simp) p
  have hRestricted : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞
      (fun p : ↥AI => F p.val) := hF.comp hVal
  have hRestrictedImm : ∀ p : ↥AI,
      Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4)
        (fun q : ↥AI => F q.val) p) := by
    intro p
    change Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4)
      (F ∘ (Subtype.val : U → A)) p)
    rw [mfderiv_comp p (hF.mdifferentiableAt (by simp))
      (hVal.mdifferentiableAt (by simp))]
    exact (hFImm p.val).comp (hValImm p)
  have hONImm : ∀ p : ↥AI,
      Injective (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) (id : ↥AI → ↥AI) p) := by
    intro p
    have hLeft :
        (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (id : ↥AI → ↥AI) p).comp
          (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) (id : ↥AI → ↥AI) p) =
            ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p) := by
      have hComp :
          mfderiv (𝓡 2) (𝓡 2) (id : ↥AI → ↥AI) p =
            (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (id : ↥AI → ↥AI) p).comp
              (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) (id : ↥AI → ↥AI) p) :=
        mfderiv_comp (I := 𝓡 2) (I' := (𝓡 1).prod (𝓡∂ 1)) (I'' := 𝓡 2)
          (f := (id : ↥AI → ↥AI)) (g := (id : ↥AI → ↥AI)) p
          (hNO.mdifferentiableAt (by simp)) (hON.mdifferentiableAt (by simp))
      exact hComp.symm.trans (mfderiv_id (I := 𝓡 2) (x := p))
    intro v w hvw
    have heq := congrArg
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (id : ↥AI → ↥AI) p) hvw
    change
      ((mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (id : ↥AI → ↥AI) p).comp
        (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) (id : ↥AI → ↥AI) p)) v =
      ((mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (id : ↥AI → ↥AI) p).comp
        (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) (id : ↥AI → ↥AI) p)) w at heq
    simpa only [hLeft, ContinuousLinearMap.id_apply] using heq
  refine ⟨hAIOpen, cAI, hNative, hInterior, hOrdinary, hNO, hON, hChart,
    hRestricted.comp hON, ?_⟩
  intro p
  change Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4)
    ((fun q : ↥AI => F q.val) ∘ (id : ↥AI → ↥AI)) p)
  rw [mfderiv_comp p (hRestricted.mdifferentiableAt (by simp))
    (hON.mdifferentiableAt (by simp))]
  exact (hRestrictedImm p).comp (hONImm p)

end KnotHolonomy.ProofExecution20261021.Task0304AnnulusInteriorOrdinaryImmersion