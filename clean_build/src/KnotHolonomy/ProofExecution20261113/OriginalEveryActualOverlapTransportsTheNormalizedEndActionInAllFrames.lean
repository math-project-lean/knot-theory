import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalOverlapPullsBackEveryStrongGaugeRow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open scoped Matrix Matrix.Norms.Elementwise Classical
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open KnotHolonomy.Dots.Development.SingularAnalysis

open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalOverlapPullsBackEveryStrongGaugeRow

private abbrev transportedMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] transportedMatrixOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualOverlapTransportsTheNormalizedEndActionInAllFrames

universe u

theorem every_actual_overlap_transports_the_normalized_end_action_in_all_frames :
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
    let τ := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (τ a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → V,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ z₀ ∈ B₂, ∀ y₀ ∈ B₂, proj i (α z₀) = proj j (β y₀) →
    ∀ T : Set (Model 4), IsOpen T → y₀ ∈ T →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e : Bool => (Subtype.val : P → _) ⁻¹' (ASDGeometry.openEndMap (d := disk) e ''
        {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4)) (O : Set (Model 4))
        (W : Model 4 → Matrix2 →L[ℝ] Matrix2),
        let Z := fun n z => W z (Y n (F z))
        F z₀ = y₀ ∧ z₀ ∈ O ∧ IsOpen O ∧ O ⊆ B₂ ∩ F.source ∧ F '' O ⊆ T ∩ B₂ ∧
        (∀ z ∈ O, proj i (α z) = proj j (β (F z))) ∧
        (∀ U : Set (Model 4), IsOpen U → U ⊆ B₂ →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
            ∃ p : P, proj i (α z) = p.val ∧
              ∃ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D) ∧
        ∃ d : Fin 4 → ℕ → Model 4 → Matrix2,
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ O, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ O, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
          (∀ n, ∀ z ∈ O, Actual i (α z) n (Z n z)) := by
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
  intro I C χ τ ctr proj obs B₂ Frame
    op Q e hG x i j R R' A B ha hb hor L L' t t' α β A₀ B₀ ht ht' hα hβ hball hball'
    f g hf hg z₀ hz₀ y₀ hy₀ he
    T hT hyT Y c hY hc hEq
    ρ a w h U normW Actual hActual
  obtain ⟨F, O, W, b, hF₀, hzO, ho, hsub, hmap, hproj, hframe, hae, d, _, hZ, hd, hrow⟩ :=
    the_same_physical_overlap_pulls_back_every_strong_gauge_row
      S hG x i j R R' A B ha hb hor L L' t t' α β ht ht' hα hβ hball hball'
        f g hf hg z₀ hz₀ y₀ hy₀ he T hT hyT Y c hY hc hEq
  refine ⟨F, O, W, hF₀, hzO, ho, hsub, hmap, hproj, hae, d, hZ, hd, hrow, ?_⟩
  intro n z hz p hp
  have hy : F z ∈ T := (hmap ⟨z, hz, rfl⟩).1
  obtain ⟨e₀, hu, hh, hw, hact⟩ :=
    hActual n (F z) hy p ((hproj z hz).symm.trans hp)
  obtain ⟨C₀, hC, htransport⟩ := hframe z hz p hp
  refine ⟨e₀, hu, hh, hw, ?_⟩
  intro D hD s
  exact (congrArg (fun v => ASDReference.endCoefficient E e₀ p v)
    (htransport D hD (Y n (F z)) s)).trans (hact C₀ hC s)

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
    let τ := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (τ a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    let A₀ := fun (n : ℕ) (i : Fin 4) z => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α z)
    let B₀ := fun (n : ℕ) (i : Fin 4) z => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β z)
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ f g : ℕ → Fin 4 → Model 4 → V,
      (∀ n, (∀ k, ContinuousOn (f n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, f n k z = A₀ n k z) →
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k, g n k z = B₀ n k z) →
    ∀ z₀ ∈ B₂, ∀ y₀ ∈ B₂, proj i (α z₀) = proj j (β y₀) →
    ∀ T : Set (Model 4), IsOpen T → y₀ ∈ T →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e : Bool => (Subtype.val : P → _) ⁻¹' (ASDGeometry.openEndMap (d := disk) e ''
        {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4)) (O : Set (Model 4))
        (W : Model 4 → Matrix2 →L[ℝ] Matrix2),
        let Z := fun n z => W z (Y n (F z))
        F z₀ = y₀ ∧ z₀ ∈ O ∧ IsOpen O ∧ O ⊆ B₂ ∩ F.source ∧ F '' O ⊆ T ∩ B₂ ∧
        (∀ z ∈ O, proj i (α z) = proj j (β (F z))) ∧
        (∀ U : Set (Model 4), IsOpen U → U ⊆ B₂ →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
            ∃ p : P, proj i (α z) = p.val ∧
              ∃ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D) ∧
        ∃ d : Fin 4 → ℕ → Model 4 → Matrix2,
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ z ∈ O, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ O, ∀ k, fderiv ℝ (Z n) z (EuclideanSpace.single k (1 : ℝ)) +
            d k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
          (∀ n, ∀ z ∈ O, Actual i (α z) n (Z n z)) := every_actual_overlap_transports_the_normalized_end_action_in_all_frames.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualOverlapTransportsTheNormalizedEndActionInAllFrames
