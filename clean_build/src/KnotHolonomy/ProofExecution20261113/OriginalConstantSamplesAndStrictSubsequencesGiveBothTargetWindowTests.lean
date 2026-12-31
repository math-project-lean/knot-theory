import KnotHolonomy.ProofExecution20261113.OriginalCenterReadingsSupplyRawGermsAndWholeLateTargetWindows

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

open KnotHolonomy.ProofExecution20261113.OriginalCenterReadingsSupplyRawGermsAndWholeLateTargetWindows

namespace KnotHolonomy.ProofExecution20261113.OriginalConstantSamplesAndStrictSubsequencesGiveBothTargetWindowTests

universe u

theorem constant_samples_and_strict_subsequences_give_both_target_window_tests :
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
    0 < ν →
    (∀ (x : ℕ → S.Configuration) (Φ : ℕ → ℕ) (n₀ : ℕ) (i j : I) (R R' : ℝ)
      (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S (fun _ => x (Φ n₀)) j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ (O T : Set (Model 4)), IsOpen O → O ⊆ B₂ → IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ z₀ ∈ O, base j = proj i (α z₀) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let Actual := fun (l : I) (y : Model 4) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ) + 1 ≤ h p ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (w e n₀ p)) (ASDReference.endCoefficient E e p s)
      ∀ Y : Model 4 → Matrix2,
        (∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y)) →
        (∀ y ∈ T, Actual j (β y) (Y y)) →
        ∃ D : Set (Model 4), IsOpen D ∧ z₀ ∈ D ∧ D ⊆ O ∧
          ∃ Z : Model 4 → Matrix2,
            (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z)) ∧
            ∀ z ∈ D, Actual i (α z) (Z z)) ∧
    (∀ (x : ℕ → S.Configuration) (Φ ξ : ℕ → ℕ), StrictMono Φ → StrictMono ξ →
    ∀ (j : I) (R' : ℝ)
      (B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x j R' B →
    ∀ (L' : Model 4 ≃L[ℝ] Model 4) (t' : ℝ) (β : Model 4 ≃ₜ Model 4),
    0 < t' → (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
          g n k z = t' • ∑ l : Fin 4, (L' (e k)).ofLp l • B (Φ (ξ n)) l (β z)) →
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
    ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e (ξ n) p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e (ξ n) p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      StrictMono (Φ ∘ ξ) ∧
      ∃ V₀ : Set M, IsOpen V₀ ∧ base j ∈ V₀ ∧
        ∀ p₀ ∈ V₀, color p₀ = color (base j) →
        ∀ D : Set M, IsOpen D → p₀ ∈ D → D ⊆ V₀ →
        ∀ (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel)
          (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
          (O : Set (Model 4)),
          SameOriginalChartRows S x i R A → 0 < t →
          (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' ClosedBall ⊆ Metric.ball (ctr i) R →
          IsOpen O → O ⊆ B₂ →
          (∀ K : Set M, IsCompact K → K ⊆ D →
            let K₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' K
            IsCompact K₀ ∧ (proj i ∘ α) '' K₀ = K ∧ K₀ ⊆ O) →
          ∃ V₁ : Set M, IsOpen V₁ ∧ p₀ ∈ V₁ ∧ V₁ ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
          ∃ k : ℕ, let τ := fun n : ℕ => ξ (k + n);
          ∃ (Z : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2)
            (f : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
            (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
            (∀ z ∈ Ω, ∀ k, StrongReadAt 3 z (c k)) ∧
            (∀ n, ∀ z ∈ Ω, ∀ k, fderiv ℝ (Z n) z (e k) +
              c k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
            (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
              f n k z = t • ∑ l : Fin 4, (L (e k)).ofLp l • A (Φ (τ n)) l (α z)) ∧
            ∀ n, ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
              ∃ b, p ∈ U b ∧ (a : ℝ) + 1 ≤ h p ∧
                ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D → ∀ s,
                  ASDReference.endCoefficient E b p (D.symm (op (Z n z) (D s))) =
                    op (ρ (normW b (τ n) p)) (ASDReference.endCoefficient E b p s)) := by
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
    op Q e M base color hG hν
  obtain ⟨hraw, hlate⟩ := center_readings_supply_raw_germs_and_whole_late_target_windows S hG hν
  constructor
  · intro x Φ n₀ i j R R' A B ha hb L L' t t' α β ht ht' hα hβ hball hball'
      O T ho hob hT hzero htb z₀ hz₀ hbase ρ a w
    exact hraw x (fun _ => Φ n₀) i j R R' A B ha hb L L' t t' α β ht ht' hα hβ
      hball hball' O T ho hob hT hzero htb z₀ hz₀ hbase ρ a (fun b => w b n₀)
  · intro x Φ ξ hΦ hξ j R' B hb L' t' β ht' hβ hball' g hg
      ρ hρ ψ hψ valid₀ T hT hzero htb Y c hY hc hEq a w h U normW Actual hAct
    obtain ⟨V₀, hV₀, hbV, htarget⟩ :=
      hlate x (Φ ∘ ξ) j R' B hb L' t' β ht' hβ hball' g hg
        ρ hρ ψ hψ T hT hzero htb Y c hY hc hEq a (fun b n => w b (ξ n)) hAct
    refine ⟨hΦ.comp hξ, V₀, hV₀, hbV, ?_⟩
    intro p₀ hpV hcol D hD hpD hDV i R A L t α O ha ht hα hball ho hob hOcomp
    obtain ⟨Z, d, f, hs, hd, he, hf, hz⟩ :=
      htarget p₀ hpV hcol D hD hpD hDV i R A L t α O ha ht hα hball ho hob hOcomp
    refine ⟨D, hD, hpD, Set.Subset.refl _, 0, Z, d, f, hs, hd, he, ?_, ?_⟩
    · intro n
      simpa only [Nat.zero_add, Function.comp_apply] using hf n
    · intro n
      simpa only [Nat.zero_add, normW] using hz n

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
    0 < ν →
    (∀ (x : ℕ → S.Configuration) (Φ : ℕ → ℕ) (n₀ : ℕ) (i j : I) (R R' : ℝ)
      (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S (fun _ => x (Φ n₀)) j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ (O T : Set (Model 4)), IsOpen O → O ⊆ B₂ → IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ z₀ ∈ O, base j = proj i (α z₀) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let Actual := fun (l : I) (y : Model 4) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ) + 1 ≤ h p ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (w e n₀ p)) (ASDReference.endCoefficient E e p s)
      ∀ Y : Model 4 → Matrix2,
        (∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y)) →
        (∀ y ∈ T, Actual j (β y) (Y y)) →
        ∃ D : Set (Model 4), IsOpen D ∧ z₀ ∈ D ∧ D ⊆ O ∧
          ∃ Z : Model 4 → Matrix2,
            (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z)) ∧
            ∀ z ∈ D, Actual i (α z) (Z z)) ∧
    (∀ (x : ℕ → S.Configuration) (Φ ξ : ℕ → ℕ), StrictMono Φ → StrictMono ξ →
    ∀ (j : I) (R' : ℝ)
      (B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x j R' B →
    ∀ (L' : Model 4 ≃L[ℝ] Model 4) (t' : ℝ) (β : Model 4 ≃ₜ Model 4),
    0 < t' → (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
          g n k z = t' • ∑ l : Fin 4, (L' (e k)).ofLp l • B (Φ (ξ n)) l (β z)) →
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
    ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e (ξ n) p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e (ξ n) p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      StrictMono (Φ ∘ ξ) ∧
      ∃ V₀ : Set M, IsOpen V₀ ∧ base j ∈ V₀ ∧
        ∀ p₀ ∈ V₀, color p₀ = color (base j) →
        ∀ D : Set M, IsOpen D → p₀ ∈ D → D ⊆ V₀ →
        ∀ (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel)
          (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
          (O : Set (Model 4)),
          SameOriginalChartRows S x i R A → 0 < t →
          (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' ClosedBall ⊆ Metric.ball (ctr i) R →
          IsOpen O → O ⊆ B₂ →
          (∀ K : Set M, IsCompact K → K ⊆ D →
            let K₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' K
            IsCompact K₀ ∧ (proj i ∘ α) '' K₀ = K ∧ K₀ ⊆ O) →
          ∃ V₁ : Set M, IsOpen V₁ ∧ p₀ ∈ V₁ ∧ V₁ ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
          ∃ k : ℕ, let τ := fun n : ℕ => ξ (k + n);
          ∃ (Z : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2)
            (f : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
            (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
            (∀ z ∈ Ω, ∀ k, StrongReadAt 3 z (c k)) ∧
            (∀ n, ∀ z ∈ Ω, ∀ k, fderiv ℝ (Z n) z (e k) +
              c k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
            (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
              f n k z = t • ∑ l : Fin 4, (L (e k)).ofLp l • A (Φ (τ n)) l (α z)) ∧
            ∀ n, ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
              ∃ b, p ∈ U b ∧ (a : ℝ) + 1 ≤ h p ∧
                ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D → ∀ s,
                  ASDReference.endCoefficient E b p (D.symm (op (Z n z) (D s))) =
                    op (ρ (normW b (τ n) p)) (ASDReference.endCoefficient E b p s)) := constant_samples_and_strict_subsequences_give_both_target_window_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalConstantSamplesAndStrictSubsequencesGiveBothTargetWindowTests
