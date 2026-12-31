import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGluesTheEntireTargetSequenceWithItsRecoveredCoefficients

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open Function Bundle Manifold
open scoped Manifold BigOperators InnerProductSpace EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPointwiseLinearGermsGlueOnEveryPhysicalWindowIncludingItsAxis
open OriginalTheUncutUnitRowForcesSpecialUnitarityOnTheWholeChosenWindow

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGluesTheEntireTargetSequenceWithItsRecoveredCoefficients
open private one_actual_lift from KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGluesTheEntireTargetSequenceWithItsRecoveredCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactLiftsSupplyTheWholeTargetWindowOverTheSamePhysicalCut

universe u

theorem compact_lifts_supply_the_whole_target_window_over_the_same_physical_cut :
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
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    let M := Completion.Ambient disk
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let color := fun p : M => if p ∈ Set.range (Completion.surfaceMap disk) then true else false
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (O T : Set (Model 4)) (D : Set M) (p₀ : M), p₀ ∈ D → color p₀ = color (base j) →
    O ⊆ B₂ → T ⊆ B₂ →
    (∀ Z : Set M, IsCompact Z → Z ⊆ D →
      let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
      IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
    (∀ Z : Set M, IsCompact Z → Z ⊆ D →
      let Z₀ := (β ⁻¹' valid₀ j) ∩ (proj j ∘ β) ⁻¹' Z
      IsCompact Z₀ ∧ (proj j ∘ β) '' Z₀ = Z ∧ Z₀ ⊆ T) →
    let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D)
    let Ω' := T ∩ ((β ⁻¹' valid₀ j) ∩ (proj j ∘ β) ⁻¹' D)
    IsOpen Ω → IsOpen Ω' →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ Ω', StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ Ω', ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ Ω', ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ Ω', Actual j (β y) n (Y n y)) →
      ∃ (Z : ℕ → Model 4 → Matrix2) (d : Fin 4 → ℕ → Model 4 → Matrix2),
          (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ Ω, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ Ω, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
          (∀ n, ∀ z ∈ Ω, Actual i (α z) n (Z n z)) := by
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
  intro I C χ Tr ctr proj obs B₂ Frame
    op Q e M base color hG x i j R R' A B ha hb L L' t t' α β A₀ B₀ ht ht' hα hβ hball hball'
    f g hf hg ρ hρ ψ hψ
    valid₀ O T D p₀ hp hc hob htb hO hT Ω Ω' ho htO Y c hY hd hEq a w h U normW Actual hActual
  obtain ⟨z, _, _, hz⟩ := one_actual_lift (proj i ∘ α) (α ⁻¹' valid₀ i) O D hO p₀ hp
  have hor : ∃ z, color (proj i (α z)) = color (base j) :=
    ⟨z, (congrArg color hz).trans hc⟩
  have hcover : ∀ z ∈ Ω, ∃ y ∈ Ω', proj i (α z) = proj j (β y) := by
    intro x₀ hx
    obtain ⟨y, hy, hv, he⟩ :=
      one_actual_lift (proj j ∘ β) (β ⁻¹' valid₀ j) T D hT (proj i (α x₀)) hx.2.2
    have hyd : (proj j ∘ β) y ∈ D := by
      rw [he]
      exact hx.2.2
    exact ⟨y, ⟨hy, hv, hyd⟩, he.symm⟩
  exact one_physical_lift_glues_the_entire_target_sequence_with_its_recovered_coefficients
    S hG x i j R R' A B ha hb L L' t t' α β ht ht' hα hβ hball hball'
    f g hf hg ρ hρ ψ hψ Ω Ω' ho (fun _ hz => hob hz.1) htO (fun _ hy => htb hy.1)
    hor hcover Y c hY hd hEq a w hActual

private theorem checkedExpected :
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
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    let M := Completion.Ambient disk
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let color := fun p : M => if p ∈ Set.range (Completion.surfaceMap disk) then true else false
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (O T : Set (Model 4)) (D : Set M) (p₀ : M), p₀ ∈ D → color p₀ = color (base j) →
    O ⊆ B₂ → T ⊆ B₂ →
    (∀ Z : Set M, IsCompact Z → Z ⊆ D →
      let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
      IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
    (∀ Z : Set M, IsCompact Z → Z ⊆ D →
      let Z₀ := (β ⁻¹' valid₀ j) ∩ (proj j ∘ β) ⁻¹' Z
      IsCompact Z₀ ∧ (proj j ∘ β) '' Z₀ = Z ∧ Z₀ ⊆ T) →
    let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D)
    let Ω' := T ∩ ((β ⁻¹' valid₀ j) ∩ (proj j ∘ β) ⁻¹' D)
    IsOpen Ω → IsOpen Ω' →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ Ω', StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ Ω', ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ Ω', ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ Ω', Actual j (β y) n (Y n y)) →
      ∃ (Z : ℕ → Model 4 → Matrix2) (d : Fin 4 → ℕ → Model 4 → Matrix2),
          (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ Ω, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ Ω, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
          (∀ n, ∀ z ∈ Ω, Actual i (α z) n (Z n z)) := compact_lifts_supply_the_whole_target_window_over_the_same_physical_cut.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCompactLiftsSupplyTheWholeTargetWindowOverTheSamePhysicalCut
