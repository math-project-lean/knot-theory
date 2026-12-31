import KnotHolonomy.ProofExecution20261113.OriginalRadialProductSplitsOverBorelCorePieces
import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.PolarCoord
noncomputable section
open Set Function MeasureTheory
open scoped MeasureTheory Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalRadialProductSplitsOverBorelCorePieces

namespace KnotHolonomy.ProofExecution20261113.OriginalModelFourSplitsOverTheProperSource

private theorem split :
    ∃ e : Model 4 ≃L[ℝ] E2 × ℂ,
      (∀ y, e y = (WithLp.toLp 2 ![y 0,y 1], ⟨y 2,y 3⟩)) ∧
      MeasurePreserving e volume (volume.prod volume) := by
  let L : Model 4 →ₗ[ℝ] E2 × ℂ :=
    { toFun := fun y => (WithLp.toLp 2 ![y 0,y 1], ⟨y 2,y 3⟩)
      map_add' := by
        intro x y
        apply Prod.ext
        · ext i
          fin_cases i <;> rfl
        · rfl
      map_smul' := by
        intro c y
        apply Prod.ext
        · ext i
          fin_cases i <;> rfl
        · apply Complex.ext <;> simp }
  let T : Model 4 →ₗᵢ[ℝ] WithLp 2 (E2 × ℂ) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (E2 × ℂ)).symm.toLinearMap.comp L
      norm_map' := by
        intro x
        change ‖WithLp.toLp 2 (L x)‖ = ‖x‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.toLp 2 ![x 0,x 1] : E2)‖ ^ 2 + ‖(⟨x 2,x 3⟩ : ℂ)‖ ^ 2 = _
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Complex.sq_norm, Complex.normSq_apply]
        ring }
  have ht : Surjective T := by
    intro w
    refine ⟨WithLp.toLp 2 ![w.fst 0,w.fst 1,w.snd.re,w.snd.im],?_⟩
    apply (WithLp.linearEquiv 2 ℝ (E2 × ℂ)).injective
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  let I := LinearIsometryEquiv.ofSurjective T ht
  let e := I.toContinuousLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (E2 × ℂ)).toContinuousLinearEquiv
  exact ⟨e,fun _ => rfl,(WithLp.volume_preserving_ofLp E2 ℂ).comp I.measurePreserving⟩

theorem the_model_four_integral_splits_over_the_proper_source :
  ∀ {K : Representative} (d : ImmersedDisk K),
    ∃ e : Model 4 ≃L[ℝ] E2 × ℂ,
      (∀ y, e y = (WithLp.toLp 2 ![y 0,y 1], ⟨y 2,y 3⟩)) ∧
      MeasurePreserving e volume (volume.prod volume) ∧
      (∀ (C : Set (PuncturedSource d)) (Z : Set ℂ),
        MeasurableSet C → MeasurableSet Z →
        let D := e ⁻¹' ((Subtype.val '' C) ×ˢ Z)
        MeasurableSet D ∧ ∀ G : Model 4 → ℝ,
          (∫ y in D, G y) = ∫ x in C ×ˢ Z, G (e.symm (x.1.val,x.2))
            ∂(properSourceAreaMeasure d).prod volume) ∧
      ∀ U : ℕ → Set (PuncturedSource d), (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
        ∀ n, MeasurableSet (disjointed U n) ∧ disjointed U n ⊆ U n := by
  intro K d
  obtain ⟨e,he,hv⟩ := split
  refine ⟨e,he,hv,?_,fun U ho hc =>
    (the_actual_radial_product_splits_over_borel_core_pieces d U ho hc).1⟩
  intro C Z hC hZ D
  let μ := properSourceAreaMeasure d
  let S : Set E2 := PuncturedSource d
  have hi : MeasurableEmbedding (Subtype.val : PuncturedSource d → E2) :=
    properSourceInclusion_measurableEmbedding d
  have hm : μ.map Subtype.val = volume.restrict S := properSourceAreaMeasure_map d
  have : SigmaFinite μ := by
    apply SigmaFinite.of_map μ hi.measurable.aemeasurable
    rw [hm]
    infer_instance
  let i := Prod.map (Subtype.val : PuncturedSource d → E2) (id : ℂ → ℂ)
  have hpi : MeasurableEmbedding i := hi.prodMap MeasurableEmbedding.id
  have hp : MeasurePreserving i (μ.prod volume) ((volume.restrict S).prod volume) := by
    refine ⟨hpi.measurable,?_⟩
    unfold i
    rw [← Measure.map_prod_map _ _ hi.measurable measurable_id,hm,Measure.map_id]
  let A := (Subtype.val '' C) ×ˢ Z
  have ha : MeasurableSet A := (hi.measurableSet_image' hC).prod hZ
  refine ⟨ha.preimage hv.measurable,?_⟩
  intro G
  let g := fun x => G (e.symm x)
  have h₁ := hv.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding g A
  have h₂ := hp.setIntegral_image_emb hpi g (C ×ˢ Z)
  have him : i '' (C ×ˢ Z) = A := by
    simpa only [image_id] using!
      (Set.prod_image_image_eq (s := C) (t := Z) (m₁ := Subtype.val) (m₂ := id)).symm
  have hsub : A ⊆ S ×ˢ (univ : Set ℂ) := by
    rintro ⟨a,z⟩ ⟨⟨p,_,rfl⟩,_⟩
    exact ⟨p.property,mem_univ _⟩
  have hrestrict : (volume.restrict S).prod (volume : Measure ℂ) =
      (volume.prod volume).restrict (S ×ˢ (univ : Set ℂ)) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [him,hrestrict,Measure.restrict_restrict_of_subset hsub] at h₂
  exact (show (∫ y in D, G y) = ∫ x in A, g x ∂volume.prod volume by
    simpa only [g,ContinuousLinearEquiv.symm_apply_apply] using h₁).trans h₂

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    ∃ e : Model 4 ≃L[ℝ] E2 × ℂ,
      (∀ y, e y = (WithLp.toLp 2 ![y 0,y 1], ⟨y 2,y 3⟩)) ∧
      MeasurePreserving e volume (volume.prod volume) ∧
      (∀ (C : Set (PuncturedSource d)) (Z : Set ℂ),
        MeasurableSet C → MeasurableSet Z →
        let D := e ⁻¹' ((Subtype.val '' C) ×ˢ Z)
        MeasurableSet D ∧ ∀ G : Model 4 → ℝ,
          (∫ y in D, G y) = ∫ x in C ×ˢ Z, G (e.symm (x.1.val,x.2))
            ∂(properSourceAreaMeasure d).prod volume) ∧
      ∀ U : ℕ → Set (PuncturedSource d), (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
        ∀ n, MeasurableSet (disjointed U n) ∧ disjointed U n ⊆ U n := the_model_four_integral_splits_over_the_proper_source

end KnotHolonomy.ProofExecution20261113.OriginalModelFourSplitsOverTheProperSource
