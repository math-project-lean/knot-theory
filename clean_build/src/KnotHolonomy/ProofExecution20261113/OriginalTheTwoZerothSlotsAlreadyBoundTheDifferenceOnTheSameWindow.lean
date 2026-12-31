import KnotHolonomy.ProofExecution20261113.OriginalJustOneFourthOrderValueControlsEveryCenterAndEnd

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle

open KnotHolonomy.ProofExecution20261113.OriginalJustOneFourthOrderValueControlsEveryCenterAndEnd

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoZerothSlotsAlreadyBoundTheDifferenceOnTheSameWindow

universe u

theorem the_two_zeroth_slots_already_bound_the_difference_on_the_same_window :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  S.EndWeightConditions (fun _ => True) →
  ∀ (aa b : ASDAdjoint.CovariantTensor E 1),
    let ready := fun a : ASDAdjoint.CovariantTensor E 1 =>
      let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • a q
      let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) Z j q
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ∃ k : ℕ, 4 ≤ k ∧ ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
          ⇑(z.val 0) =ᵐ[μ] row 0
    ready aa → ready b →
    (∃ C : ℝ, 0 ≤ C ∧
      (∀ (q : P) (i : Fin 4),
        ‖(aa q - b q) ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) ∧
      (∀ (q : P) (i : Fin 4),
        ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) ∧
      (∀ (q : P) (i : Fin 4),
        ‖b q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q)) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x : Model 4, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ ∧
          ‖b (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom hAdj hTan hWeight aa b ready ha hb
  obtain ⟨hZa, ka, hka, za, hza⟩ := ha
  obtain ⟨hZb, kb, hkb, zb, hzb⟩ := hb
  obtain ⟨U, hU, hua, _, hca⟩ :=
    just_one_fourth_order_value_controls_every_center_and_end
      S hGeom hAdj hTan hWeight aa hZa ka hka za hza
  obtain ⟨V, hV, hvb, _, hcb⟩ :=
    just_one_fourth_order_value_controls_every_center_and_end
      S hGeom hAdj hTan hWeight b hZb kb hkb zb hzb
  constructor
  · have hw (q : P) : 0 ≤ S.weight q := (hWeight.1.2.1 q).1.le
    refine ⟨U + V, add_nonneg hU hV, ?_, ?_, ?_⟩
    · intro q i
      let e := ![CovariantSobolev.metricFrame g q i]
      change ‖aa q e - b q e‖ ≤ (U + V) * S.weight q
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hua q i) (hvb q i))
    · intro q i
      exact (hua q i).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV) (hw q))
    · intro q i
      exact (hvb q i).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU) (hw q))
  · intro s C x
    obtain ⟨L, hL, hl⟩ := hca s x
    obtain ⟨R, hR, hr⟩ := hcb s x
    refine ⟨L + R, add_nonneg hL hR, ?_⟩
    filter_upwards [hl, hr] with z hleft hright
    intro hz v
    exact ⟨(hleft hz v).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR) (norm_nonneg v)),
      (hright hz v).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) (norm_nonneg v))⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  S.EndWeightConditions (fun _ => True) →
  ∀ (aa b : ASDAdjoint.CovariantTensor E 1),
    let ready := fun a : ASDAdjoint.CovariantTensor E 1 =>
      let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • a q
      let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) Z j q
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ∃ k : ℕ, 4 ≤ k ∧ ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
          ⇑(z.val 0) =ᵐ[μ] row 0
    ready aa → ready b →
    (∃ C : ℝ, 0 ≤ C ∧
      (∀ (q : P) (i : Fin 4),
        ‖(aa q - b q) ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) ∧
      (∀ (q : P) (i : Fin 4),
        ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) ∧
      (∀ (q : P) (i : Fin 4),
        ‖b q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q)) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x : Model 4, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ ∧
          ‖b (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ := the_two_zeroth_slots_already_bound_the_difference_on_the_same_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoZerothSlotsAlreadyBoundTheDifferenceOnTheSameWindow
