import KnotHolonomy.ProofExecution20261113.OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings
import KnotHolonomy.ProofExecution20261113.OriginalEachFirstPhysicalActionIsAlreadyTheOrdinaryAndCoverGaugeEquation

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
open OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings
open OriginalEachFirstPhysicalActionIsAlreadyTheOrdinaryAndCoverGaugeEquation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedGlobalGaugeUsesEveryNormalizedWindowOfItsOwnAtlas

universe u

theorem the_selected_global_gauge_uses_every_normalized_window_of_its_own_atlas :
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
          ∀ (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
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
                ((∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p : P, proj i (α z) = p.val ∧
                  ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) →
                ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j : Fin 4,
                  let ξ := α z
                  let v := L (e j)
                  let r₀ := ∑ l : Fin 4, v.ofLp l • r l ξ
                  let X₀ := read i A ξ (fun _ => v)
                  let Z₀ := read i B ξ (fun _ => v)
                  fderiv ℝ Y z (e j) + matrixRead (Z₀ + r₀) * Y z =
                    Y z * matrixRead (X₀ + r₀)) := by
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
  let Tan := fun p : P => TangentSpace (𝓡 4) p
  let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
    (fun a : P => R ((χ a).symm y)
      ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
    (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
      R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
        (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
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
  have hm : 0 < S.order := by omega
  have heq (j : Fin 4) : e j = S4StereographicMetric.basis j := by
    unfold e S4StereographicMetric.basis
    rw [EuclideanSpace.basisFun_apply]
  have windows :
      ∀ p₀ : M, ∃ (i : I) (ρ : ℝ) (r : Fin 4 → X → V) (L : X ≃L[ℝ] X)
          (Z : Set M) (U : Set X) (Y : X → Matrix2),
          let α := fun z => ctr i + L z
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ U ∧
          Has i ρ r L U Y := by
    intro p₀
    obtain ⟨i, R, A, L₀, t, α, Z, O, Y, hp, hZ, himage, hsub, hrows,
      hopen, hsmall, ht, hα, hball, hstrong, _, hmap⟩ := hatlas p₀
    obtain ⟨hR, hvalid, r, _, hlaw, hnormalize⟩ :=
      the_same_normalization_supplies_actual_fixed_reference_rows_and_every_physical_affine_input_including_the_axis
        S hg x i R A hrows
    obtain ⟨L, _, ha, _⟩ := hnormalize L₀ t α ht hα hball
    have he : (fun z => ctr i + L z) = ⇑α := funext fun z => (ha z).symm
    refine ⟨i, R, r, L, Z, O, Y, hp, ?_, ?_, ?_, hR, hvalid, ?_, ?_,
      hopen, ?_, ?_, hstrong, ?_⟩
    · rw [← he] at hZ
      exact hZ
    · rw [← he] at himage
      exact himage
    · rw [← he] at hsub
      exact hsub
    · intro s hs
      subst i
      exact hlaw.1
    · cases i with
      | inl a => exact hlaw
      | inr s =>
        obtain ⟨T, hcov, hj⟩ := hlaw.2
        refine ⟨T, hcov, ?_⟩
        intro j z hz
        rw [heq j]
        exact hj j z hz
    · exact hsmall.trans ((Metric.ball_subset_ball (by norm_num : (1 : ℝ)/8 ≤ 1)).trans
        Metric.ball_subset_closedBall)
    · rw [← he] at hball
      exact hball
    · intro z hz
      have hread := hmap z hz
      rw [ha z] at hread
      cases i with
      | inl a => exact hread ((χ a).symm (ctr (.inl a) + L z)) rfl
      | inr s =>
        intro hy
        exact hread (ASDAdjoint.coverPoint ν (C s).chart ⟨ctr (.inr s) + L z, hy⟩) rfl
  intro a b' hab A B hA hB i R A₀ L₀ t α O Y c W
    hrows hopen hsmall ht hα hball hstrong hunit hmap
  obtain ⟨hR, hvalid, r, hsmooth, hlaw, hnormalize⟩ :=
    the_same_normalization_supplies_actual_fixed_reference_rows_and_every_physical_affine_input_including_the_axis
      S hg x i R A₀ hrows
  obtain ⟨L, hL, ha, _⟩ := hnormalize L₀ t α ht hα hball
  refine ⟨r, hR, hvalid, hsmooth, hlaw, L, hL, ha, ?_, ?_⟩
  · intro z hz
    obtain ⟨U, hu, hzu, hdiff⟩ := (hstrong z hz).1
    exact (hdiff 0).contDiffAt (hu.mem_nhds hzu)
  intro frames
  have he : (fun z => ctr i + L z) = ⇑α := funext fun z => (ha z).symm
  have has : Has i R r L O Y := by
    refine ⟨hR, hvalid, ?_, ?_, hopen, ?_, ?_, hstrong, ?_⟩
    · intro s hs
      subst i
      exact hlaw.1
    · cases i with
      | inl q => exact hlaw
      | inr s =>
        obtain ⟨T, hcov, hj⟩ := hlaw.2
        refine ⟨T, hcov, ?_⟩
        intro j z hz
        rw [heq j]
        exact hj j z hz
    · exact hsmall.trans ((Metric.ball_subset_ball (by norm_num : (1 : ℝ)/8 ≤ 1)).trans
        Metric.ball_subset_closedBall)
    · rw [← he] at hball
      exact hball
    · intro z hz
      have hread := hmap z hz
      rw [ha z] at hread
      cases i with
      | inl q => exact hread ((χ q).symm (ctr (.inl q) + L z)) rfl
      | inr s =>
        intro hy
        exact hread (ASDAdjoint.coverPoint ν (C s).chart ⟨ctr (.inr s) + L z, hy⟩) rfl
  rw [← he] at frames ⊢
  exact each_first_physical_action_is_already_the_ordinary_and_cover_gauge_equation
    S hg hmeas hν horder u hm windows a b' hab A B hA hB i R r L O Y has hunit frames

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
          ∀ (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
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
                ((∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p : P, proj i (α z) = p.val ∧
                  ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) →
                ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j : Fin 4,
                  let ξ := α z
                  let v := L (e j)
                  let r₀ := ∑ l : Fin 4, v.ofLp l • r l ξ
                  let X₀ := read i A ξ (fun _ => v)
                  let Z₀ := read i B ξ (fun _ => v)
                  fderiv ℝ Y z (e j) + matrixRead (Z₀ + r₀) * Y z =
                    Y z * matrixRead (X₀ + r₀)) := the_selected_global_gauge_uses_every_normalized_window_of_its_own_atlas.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedGlobalGaugeUsesEveryNormalizedWindowOfItsOwnAtlas
