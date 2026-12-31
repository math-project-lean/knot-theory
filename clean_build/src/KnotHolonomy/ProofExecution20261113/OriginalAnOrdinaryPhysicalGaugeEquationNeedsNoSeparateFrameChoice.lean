import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedGlobalGaugeUsesEveryNormalizedWindowOfItsOwnAtlas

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
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalTheSelectedGlobalGaugeUsesEveryNormalizedWindowOfItsOwnAtlas

namespace KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryPhysicalGaugeEquationNeedsNoSeparateFrameChoice

universe u

theorem an_ordinary_physical_gauge_equation_needs_no_separate_frame_choice :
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
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let read := fun (i : I) (h : ASDAdjoint.CovariantTensor E 1) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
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
      ∀ x : ℕ → S.Configuration,
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (γ.map p s)) →
        ∀ a b' : S.Configuration, weakArrow S u a b' →
          ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b' B →
          ∀ p : P,
          let i : I := .inl p
          ∀ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Y : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ →
            IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
            0 < t → (∀ z, α z = L₀ (L₀.symm c + t • z)) →
            α '' Metric.closedBall (0 : X) 1 ⊆ W →
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) →
            (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∀ s, op (Y z) (F s) = F (γ.map q s)) →
            0 ∈ O →
            ∃ r : Fin 4 → X → V, 0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
              (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
              Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
                b.repr (bracket (r j z) (b l)) o =
                  CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
                (fun s => ASDGeometry.normalProjection c = 0 ∧
                  ∃ T : X → X →L[ℝ] V →L[ℝ] V,
                    ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D T ∧
                    ∀ j z, z ∈ W → bracket (r j z) = T z (S4StereographicMetric.basis j)) i ∧
              ∃ L : X ≃L[ℝ] X, (∀ z, L z = t • L₀ z) ∧ (∀ z, α z = c + L z) ∧
                (∀ z ∈ O, ContDiffAt ℝ 1 Y z) ∧
                let d := extChartAt (𝓡 4) p
                DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
                α '' O ⊆ d.target ∧ p ∈ d.source ∧ d p ∈ α '' O ∧
                ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j : Fin 4,
                  let ξ := α z
                  let v := L (e j)
                  let r₀ := ∑ l : Fin 4, v.ofLp l • r l ξ
                  let X₀ := read i A ξ (fun _ => v)
                  let Z₀ := read i B ξ (fun _ => v)
                  fderiv ℝ Y z (e j) + matrixRead (Z₀ + r₀) * Y z =
                    Y z * matrixRead (X₀ + r₀) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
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
  intro I C χ valid e op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro g μ ctr M read proj valid₀ Phys hg hmeas hν horder u γ x hatlas
    a b' hab A B hA hB p i R A₀ L₀ t α O Y c W
    hrows hopen hsmall ht hα hball hstrong hunit hmap hzero
  obtain ⟨r, hR, hvalid, hsmooth, hlaw, L, hL, ha, hdiff, heqn⟩ :=
    the_selected_global_gauge_uses_every_normalized_window_of_its_own_atlas
      S hg hmeas hν horder u x hatlas a b' hab A B hA hB i R A₀ L₀ t α O Y
        hrows hopen hsmall ht hα hball hstrong hunit hmap
  have hdomain (z : X) (hz : z ∈ O) :
      α z ∈ AdjointTensorChartReadout.chartDomain E J p := by
    have hz₁ : z ∈ Metric.closedBall (0 : X) 1 :=
      Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (1 : ℝ)/8 ≤ 1) (hsmall hz))
    exact hvalid (Metric.ball_subset_closedBall (hball ⟨z, hz₁, rfl⟩))
  refine ⟨r, hR, hvalid, hsmooth, hlaw, L, hL, ha, hdiff, ?_,
    α.isOpenMap _ hopen, ?_, mem_extChartAt_source p, ?_, ?_⟩
  · have hfun : ⇑α = fun z => c + L z := funext ha
    rw [hfun]
    have hd : Differentiable ℝ (fun z : X => c + L z) :=
      (differentiable_const c).add L.differentiable
    exact hd.differentiableOn
  · rintro _ ⟨z, hz, rfl⟩
    exact (hdomain z hz).1
  · refine ⟨0, hzero, ?_⟩
    change α 0 = c
    rw [ha, map_zero, add_zero]
  · apply heqn
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    let q := (χ p).symm (α z)
    have hq : q ∈ (Tr p).baseSet := (hdomain z hz).2
    let F := J.unitaryFrame p q hq
    refine ⟨q, rfl, F, ?_⟩
    intro σ v
    change ASDAdjoint.AdjointFiber.toEnd SU2Model
      ((Tr p).continuousLinearMapAt ℝ q (σ q)) (F v) =
        F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (σ q) v)
    have hact (w : SU2Model) :
        ASDAdjoint.AdjointFiber.toEnd SU2Model
          ((Tr p).continuousLinearEquivAt ℝ q hq (σ q)) w =
        F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (σ q) (F.symm w)) :=
      congrArg (fun T : SU2Model →L[ℂ] SU2Model => T w)
        (J.frame_conjugation p q hq (σ q))
    rw [(Tr p).continuousLinearMapAt_apply_of_mem ℝ hq]
    have hv := hact (F v)
    rw [F.symm_apply_apply] at hv
    exact hv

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
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let read := fun (i : I) (h : ASDAdjoint.CovariantTensor E 1) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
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
      ∀ x : ℕ → S.Configuration,
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (γ.map p s)) →
        ∀ a b' : S.Configuration, weakArrow S u a b' →
          ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b' B →
          ∀ p : P,
          let i : I := .inl p
          ∀ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Y : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ →
            IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
            0 < t → (∀ z, α z = L₀ (L₀.symm c + t • z)) →
            α '' Metric.closedBall (0 : X) 1 ⊆ W →
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) →
            (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∀ s, op (Y z) (F s) = F (γ.map q s)) →
            0 ∈ O →
            ∃ r : Fin 4 → X → V, 0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
              (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
              Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
                b.repr (bracket (r j z) (b l)) o =
                  CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
                (fun s => ASDGeometry.normalProjection c = 0 ∧
                  ∃ T : X → X →L[ℝ] V →L[ℝ] V,
                    ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D T ∧
                    ∀ j z, z ∈ W → bracket (r j z) = T z (S4StereographicMetric.basis j)) i ∧
              ∃ L : X ≃L[ℝ] X, (∀ z, L z = t • L₀ z) ∧ (∀ z, α z = c + L z) ∧
                (∀ z ∈ O, ContDiffAt ℝ 1 Y z) ∧
                let d := extChartAt (𝓡 4) p
                DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
                α '' O ⊆ d.target ∧ p ∈ d.source ∧ d p ∈ α '' O ∧
                ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j : Fin 4,
                  let ξ := α z
                  let v := L (e j)
                  let r₀ := ∑ l : Fin 4, v.ofLp l • r l ξ
                  let X₀ := read i A ξ (fun _ => v)
                  let Z₀ := read i B ξ (fun _ => v)
                  fderiv ℝ Y z (e j) + matrixRead (Z₀ + r₀) * Y z =
                    Y z * matrixRead (X₀ + r₀) := an_ordinary_physical_gauge_equation_needs_no_separate_frame_choice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryPhysicalGaugeEquationNeedsNoSeparateFrameChoice
