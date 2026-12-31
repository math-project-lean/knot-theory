import KnotHolonomy.ProofExecution20261113.OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds
import KnotHolonomy.ProofExecution20261113.OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet
import KnotHolonomy.ProofExecution20261113.OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 1080000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 6500000
set_option synthInstance.maxSize 7900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds
open OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet
open OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheGivenGenuineGaugeRecoversItsFirstRowOnEveryStrongWindow

universe u

theorem the_given_genuine_gauge_recovers_its_first_row_on_every_strong_window :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let Tan := fun p : P => TangentSpace (𝓡 4) p
    let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
      (fun a : P => R ((χ a).symm y)
        ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
      (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
          (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let Jet := ASDWeightedGauge.WeakJets E S.order
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ u : S.Gauge,
      let γ := u.val.1
      let Has := fun (i : I) (ρ : ℝ) (r : Fin 4 → X → V)
          (L : X ≃L[ℝ] X) (U : Set X) (Y : X → Matrix2) =>
        let c := ctr i
        let W := Metric.ball c ρ
        let α := fun z => c + L z
        0 < ρ ∧ Metric.closedBall c ρ ⊆ valid i ∧
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
          (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
            ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
            ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i ∧
        IsOpen U ∧ U ⊆ Metric.closedBall (0 : X) 1 ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        (∀ x ∈ U, StrongWithRowsAt 3 x (fun _ => Y)) ∧
        (∀ z ∈ U, Via i (α z) 0 fun q _ =>
          ∀ B, Frame i (α z) q B → ∀ v, op (Y z) (B v) = B (γ.map q v))
      ∀ hm : 0 < S.order,
        (∀ p₀ : M, ∃ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X)
          (Z : Set M) (U : Set X) (Y : X → Matrix2),
          let α := fun z => ctr i + L z
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ U ∧
          Has i ρ r L U Y) →
        ∃ T₁ : Jet,
          ASDWeightedGauge.WeakJetRealization E H g μ S.reference.val.val S.nativeEnd
            S.order γ u.val.2 T₁ ∧
          (∀ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X) (U : Set X)
            (Y : X → Matrix2), Has i ρ r L U Y →
            let α := fun z => ctr i + L z
            let J₁ := T₁ (⟨1,Nat.succ_lt_succ hm⟩ : Fin (S.order+1))
            ∀ᵐ z ∂(volume : Measure X).restrict U, ∀ j : Fin 4,
            Via i (α z) (L (e j)) fun p v =>
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ x,
                let R₁ := matrixRead (∑ l : Fin 4, (L (e j)).ofLp l • r l (α z))
                op (fderiv ℝ Y z (e j) + R₁ * Y z - Y z * R₁) (F x) =
                  F (ASDAdjoint.FrobeniusEnd.toEnd _ (J₁ p (fun _ => v)) x)) ∧
          ∀ a b : S.Configuration, weakArrow S u a b →
            (∃ B, Phys b B) ∧
            ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b B →
              ∀ (hm₁ : 0 < S.order), ∀ᵐ p ∂μ,
              ∀ (v : TangentSpace (𝓡 4) p) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
                (Y d c : Matrix2) (x y r : V),
                (∀ s, op Y (F s) = F (u.val.1.map p s)) →
                (∀ s, op (matrixRead x) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
                  (A p (fun _ => v)) s)) →
                (∀ s, op (matrixRead y) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
                  (B p (fun _ => v)) s)) →
                (∀ s, op (d + matrixRead r * Y - Y * matrixRead r) (F s) =
                  F (ASDAdjoint.FrobeniusEnd.toEnd _ (T₁ ⟨1,Nat.succ_lt_succ hm₁⟩ p (fun _ => v)) s)) →
                d + c * Y = Y * matrixRead (x+r) → matrixRead (y+r) = c := by
  intro Knot disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P D X V b H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro I C χ valid e op Tr obs Frame Tan Via
  let _ : MeasurableSpace P := borel _
  intro g μ ctr M Jet proj valid₀ Phys hg hmeas hν horder u γ Has hm windows
  obtain ⟨T₁, hzero, hfit, _, _, hadmit, hfirst⟩ :=
    every_true_local_strong_matrix_reading_supplies_one_gauge_jet_on_the_whole_complement_with_only_exterior_mass_remaining
      S hg hmeas hν horder γ hm windows
  have slots := a_local_agreement_with_a_true_gauge_recovers_every_positive_slot_on_the_whole_open_region
    S hg γ T₁ hfit u Set.univ isOpen_univ (fun _ _ => rfl)
  have realized : ASDWeightedGauge.WeakJetRealization E H g μ S.reference.val.val
      S.nativeEnd S.order γ u.val.2 T₁ := by
    refine ⟨hzero, ?_, ?_⟩
    · refine (hadmit ?_).1
      intro j
      refine ⟨∅, isCompact_empty, ?_⟩
      simpa only [Set.compl_empty, Set.preimage_univ] using (slots j).1
    · intro j
      simpa only [Measure.restrict_univ] using (slots j).2
  refine ⟨T₁, realized, hfirst, ?_⟩
  intro a b hab
  exact the_same_first_weak_jet_and_every_actual_physical_input_determine_the_acted_matrix_in_all_frames
    S a b u T₁ hab realized

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let Tan := fun p : P => TangentSpace (𝓡 4) p
    let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
      (fun a : P => R ((χ a).symm y)
        ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
      (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
          (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let Jet := ASDWeightedGauge.WeakJets E S.order
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ u : S.Gauge,
      let γ := u.val.1
      let Has := fun (i : I) (ρ : ℝ) (r : Fin 4 → X → V)
          (L : X ≃L[ℝ] X) (U : Set X) (Y : X → Matrix2) =>
        let c := ctr i
        let W := Metric.ball c ρ
        let α := fun z => c + L z
        0 < ρ ∧ Metric.closedBall c ρ ⊆ valid i ∧
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
          (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
            ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
            ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i ∧
        IsOpen U ∧ U ⊆ Metric.closedBall (0 : X) 1 ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        (∀ x ∈ U, StrongWithRowsAt 3 x (fun _ => Y)) ∧
        (∀ z ∈ U, Via i (α z) 0 fun q _ =>
          ∀ B, Frame i (α z) q B → ∀ v, op (Y z) (B v) = B (γ.map q v))
      ∀ hm : 0 < S.order,
        (∀ p₀ : M, ∃ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X)
          (Z : Set M) (U : Set X) (Y : X → Matrix2),
          let α := fun z => ctr i + L z
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ U ∧
          Has i ρ r L U Y) →
        ∃ T₁ : Jet,
          ASDWeightedGauge.WeakJetRealization E H g μ S.reference.val.val S.nativeEnd
            S.order γ u.val.2 T₁ ∧
          (∀ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X) (U : Set X)
            (Y : X → Matrix2), Has i ρ r L U Y →
            let α := fun z => ctr i + L z
            let J₁ := T₁ (⟨1,Nat.succ_lt_succ hm⟩ : Fin (S.order+1))
            ∀ᵐ z ∂(volume : Measure X).restrict U, ∀ j : Fin 4,
            Via i (α z) (L (e j)) fun p v =>
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ x,
                let R₁ := matrixRead (∑ l : Fin 4, (L (e j)).ofLp l • r l (α z))
                op (fderiv ℝ Y z (e j) + R₁ * Y z - Y z * R₁) (F x) =
                  F (ASDAdjoint.FrobeniusEnd.toEnd _ (J₁ p (fun _ => v)) x)) ∧
          ∀ a b : S.Configuration, weakArrow S u a b →
            (∃ B, Phys b B) ∧
            ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b B →
              ∀ (hm₁ : 0 < S.order), ∀ᵐ p ∂μ,
              ∀ (v : TangentSpace (𝓡 4) p) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
                (Y d c : Matrix2) (x y r : V),
                (∀ s, op Y (F s) = F (u.val.1.map p s)) →
                (∀ s, op (matrixRead x) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
                  (A p (fun _ => v)) s)) →
                (∀ s, op (matrixRead y) (F s) = F (ASDAdjoint.AdjointFiber.toEnd _
                  (B p (fun _ => v)) s)) →
                (∀ s, op (d + matrixRead r * Y - Y * matrixRead r) (F s) =
                  F (ASDAdjoint.FrobeniusEnd.toEnd _ (T₁ ⟨1,Nat.succ_lt_succ hm₁⟩ p (fun _ => v)) s)) →
                d + c * Y = Y * matrixRead (x+r) → matrixRead (y+r) = c := the_given_genuine_gauge_recovers_its_first_row_on_every_strong_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheGivenGenuineGaugeRecoversItsFirstRowOnEveryStrongWindow
