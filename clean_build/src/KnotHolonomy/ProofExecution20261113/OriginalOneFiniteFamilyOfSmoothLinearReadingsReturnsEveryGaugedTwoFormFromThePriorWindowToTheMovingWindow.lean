import KnotHolonomy.ProofExecution20261113.OriginalBothActualFrameObservationsOfTheSameTwoFormAgreeThroughTheFullJacobianOnEveryPhysicalOverlap
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open PhysicalTangentMetric PhysicalTangent
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 431000000
set_option maxRecDepth 110000
set_option synthInstance.maxHeartbeats 3600000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
set_option maxRecDepth 125000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 5200
open OriginalBothActualFrameObservationsOfTheSameTwoFormAgreeThroughTheFullJacobianOnEveryPhysicalOverlap
set_option maxHeartbeats 310000000
set_option maxRecDepth 105000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFiniteFamilyOfSmoothLinearReadingsReturnsEveryGaugedTwoFormFromThePriorWindowToTheMovingWindow

universe u

private theorem smooth_inverse
    (U : Set (Model 4)) (σ : Model 4 → V ≃ₗᵢ[ℝ] V)
    (hσ : ContDiffOn ℝ ∞
      (fun x => (σ x).toContinuousLinearEquiv.toContinuousLinearMap) U) :
    ContDiffOn ℝ ∞
      (fun x => (σ x).symm.toContinuousLinearEquiv.toContinuousLinearMap) U := by
  let L := fun x => (σ x).toContinuousLinearEquiv
  let B := fun x => (L x : V →L[ℝ] V)
  have hB : ContDiffOn ℝ ∞ B U := hσ
  have hinv : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse ∘ B) U := by
    intro x hx
    exact (contDiffAt_map_inverse (L x)).comp_contDiffWithinAt x (hB x hx)
  refine hinv.congr ?_
  intro x _
  change ((L x).symm : V →L[ℝ] V) = ContinuousLinearMap.inverse (L x : V →L[ℝ] V)
  rw [ContinuousLinearMap.inverse_equiv]


theorem all_actual_two_form_observations_come_back_by_the_same_smooth_linear_maps_before_any_gauges_or_entries :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (i j : I) (α β : Model 4 ≃ₜ Model 4)
      (F H : OpenPartialHomeomorph (Model 4) (Model 4)) (σ : Model 4 → V ≃ₗᵢ[ℝ] V),
      H.source = α ⁻¹' F.source → H.target = β ⁻¹' F.target →
      (∀ x, β (H x) = F (α x)) →
      (∀ x ∈ F.source, proj i x = proj j (F x)) →
      (∀ x ∈ H.source, ∀ γ, obs i γ (α x) = σ x (obs j γ (β (H x)))) →
      ContDiffOn ℝ ∞ F.symm F.target → ContDiffOn ℝ ∞ H.symm H.target →
      ContDiffOn ℝ ∞ (fun x => (σ x).toContinuousLinearEquiv.toContinuousLinearMap) H.source →
    ∀ (D : Set (Model 4)), IsOpen D → D ⊆ H.target →
      ContDiffOn ℝ ∞ β D → MapsTo β D (valid j) → MapsTo (α ∘ H.symm) D (valid i) →
    ∀ (k l : Fin 4), ∃ A : (Fin 4 × Fin 4) → Model 4 → V →L[ℝ] V,
      (∀ d, ContDiffOn ℝ ∞ (fun z : Model 4 × V => A d z.1 z.2) (D ×ˢ Set.univ)) ∧
      ∀ y ∈ D, let x := H.symm y
        proj i (α x) = proj j (β y) ∧
        ∀ (g h : SU2), (∀ v, actualAd g (σ x v) = σ x (actualAd h v)) →
        ∀ Y : ASDClosedGraph.TwoForm E,
          actualAd h (read j Y (β y) k l) =
            ∑ d, A d y (actualAd g (read i Y (α x) d.1 d.2)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T proj obs read valid i j α β F H σ hs ht hrel hproj hobs
    hF hH hσ D hD hsub hβ hj hi k l
  let e := S4StereographicMetric.basis
  let c := fun (r a : Fin 4) (y : Model 4) =>
    (fderiv ℝ (fun w => F.symm w) (β y) (e r)).ofLp a
  let L := fun y => (σ (H.symm y)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A := fun (d : Fin 4 × Fin 4) (y : Model 4) => (c k d.1 y * c l d.2 y) • L y
  have hm : MapsTo β D F.target := by
    intro y hy
    have h := hsub hy
    rw [ht] at h
    exact h
  refine ⟨A,?_,?_⟩
  · intro d
    have hc (r a : Fin 4) : ContDiffOn ℝ ∞ (c r a) D := by
      have hd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w => F.symm w)) F.target :=
        hF.fderiv_of_isOpen F.open_target (by simp)
      have he : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun w => F.symm w) (β y) (e r)) D :=
        (hd.comp hβ hm).clm_apply contDiffOn_const
      exact (contDiffOn_piLp 2).1 he a
    have hL : ContDiffOn ℝ ∞ L D :=
      (smooth_inverse H.source σ hσ).comp (hH.mono hsub)
        (fun _ hy => H.map_target (hsub hy))
    have hA : ContDiffOn ℝ ∞ (A d) D :=
      ((hc k d.1).mul (hc l d.2)).smul hL
    have hf : ContDiffOn ℝ ∞ (fun z : Model 4 × V => A d z.1) (D ×ˢ Set.univ) :=
      hA.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
    exact hf.clm_apply contDiff_snd.contDiffOn
  · intro y hy x
    have hx : x ∈ H.source := H.map_target (hsub hy)
    have hxF : α x ∈ F.source := by
      rw [hs] at hx
      exact hx
    have hxy : H x = y := H.right_inv (hsub hy)
    have hfy : F (α x) = β y := (hrel x).symm.trans (congrArg β hxy)
    have hz : F.symm (β y) = α x :=
      (congrArg F.symm hfy.symm).trans (F.left_inv hxF)
    refine ⟨(hproj _ hxF).trans (congrArg (proj j) hfy),?_⟩
    intro g h had Y
    have hvalid : F.symm (β y) ∈ valid i := hz.symm ▸ (show α x ∈ valid i from hi hy)
    have hτ (γ : ASDAdjoint.Section E) :
        obs i γ (F.symm (β y)) = σ x (obs j γ (β y)) := by
      rw [hz, ← hxy]
      exact hobs x hx γ
    have hread :=
      the_same_actual_gauged_two_form_uses_the_two_true_tangent_slots_and_the_same_adjoint_action_even_at_the_axis
        S i j F (β y) (σ x) hF (hm hy) (hj hy) hvalid hproj hτ g h had Y k l
    rw [hz] at hread
    rw [Fintype.sum_prod_type]
    exact hread

end KnotHolonomy.ProofExecution20261113.OriginalOneFiniteFamilyOfSmoothLinearReadingsReturnsEveryGaugedTwoFormFromThePriorWindowToTheMovingWindow
