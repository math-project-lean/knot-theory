import KnotHolonomy.ProofExecution20261113.OriginalUnitCutoffCurvatureHasItsActualSixResidueComponents
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open ASDGeometry
open OriginalUnitCutoffCurvatureHasItsActualSixResidueComponents
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalAdaptedResidueComponentsGiveTheActualSingleCurvaturePlane

universe u

private theorem actual_normal_independence
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    LinearIndependent ℝ (fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)) := by
  intro E₄
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let I := 𝓘(ℝ, Model 4)
  let q := normalChartPoint G C z hz hn
  have hChart : C.chart.MDifferentiable I (𝓡 4) := by
    constructor
    · exact C.smooth.mdifferentiableOn (by simp)
    · exact C.smooth_inverse.mdifferentiableOn (by simp)
  let b := E₄.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toLinearEquiv
  let D := mfderiv I (𝓡 4) C.chart z
  have hi : Injective D := hChart.mfderiv_injective hz
  have hD : LinearIndependent ℝ (fun i : Fin 4 => D (b i)) :=
    b.linearIndependent.map' D.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  let L := inclusionDerivativeInverse G q
  have hL : Injective L := by
    intro x y hxy
    have hx : (L x : Model 4) = x := original_complement_inclusion_inverse_is_identity G q x
    have hy : (L y : Model 4) = y := original_complement_inclusion_inverse_is_identity G q y
    exact hx.symm.trans (hxy.trans hy)
  have hLD : LinearIndependent ℝ (fun i : Fin 4 => L (D (b i))) :=
    hD.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hL)
  exact hLD

section Fiber

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [CompleteSpace V]

private theorem matrix_scalar
    (o : OrthonormalBasis (Fin 2) ℂ V)
    (A : ASDAdjoint.AdjointFiber V) (H : V →L[ℂ] V) (c : ℝ)
    (ha : ASDAdjoint.AdjointFiber.toEnd V A = c • H) :
    LinearMap.toMatrix o.toBasis o.toBasis
      (ASDAdjoint.AdjointFiber.toEnd V A).toLinearMap =
      c • LinearMap.toMatrix o.toBasis o.toBasis H.toLinearMap := by
  rw [ha]
  exact map_smul ((LinearMap.toMatrix o.toBasis o.toBasis).toLinearMap.restrictScalars ℝ)
    c H.toLinearMap

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem matrix_zero_iff
    (o : OrthonormalBasis (Fin 2) ℂ V) (A : ASDAdjoint.AdjointFiber V) :
    LinearMap.toMatrix o.toBasis o.toBasis
      (ASDAdjoint.AdjointFiber.toEnd V A).toLinearMap = 0 ↔ A = 0 := by
  constructor
  · intro ha
    have hlin : (ASDAdjoint.AdjointFiber.toEnd V A).toLinearMap = 0 := by
      apply (LinearMap.toMatrix o.toBasis o.toBasis).injective
      rw [ha, map_zero]
    have hEnd : ASDAdjoint.AdjointFiber.toEnd V A = 0 := by
      apply ContinuousLinearMap.ext
      intro e
      exact DFunLike.congr_fun hlin e
    apply Subtype.ext
    exact hEnd
  · intro ha
    rw [ha]
    exact map_zero (LinearMap.toMatrix o.toBasis o.toBasis)

private theorem matrix_entries
    (M : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (J : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ)
    (h01 : M 0 1 = k • J)
    (hz : ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) :
    ∀ a b : Fin 2,
      M 0 1 a b = k • J a b ∧
      ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0 := by
  intro a b
  constructor
  · exact congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B a b) h01
  · intro i j hij htrans
    exact congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B a b) (hz i j hij htrans)

private theorem upper_matrices
    (T : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber V)
    (H : V →L[ℂ] V) (k : ℝ) :
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd V (T i j) =
        (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H) →
    (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → T i j = 0) →
    ASDAdjoint.AdjointFiber.toEnd V (T 0 1) = k • H →
    (∀ e : V, e ≠ 0 → (T 0 1 = 0 ↔ k = 0)) →
    ∀ o : OrthonormalBasis (Fin 2) ℂ V,
      let M := fun i j : Fin 4 => LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd V (T i j)).toLinearMap
      let J := LinearMap.toMatrix o.toBasis o.toBasis H.toLinearMap
      M 0 1 = k • J ∧
      (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) ∧
      (∀ a b : Fin 2,
        M 0 1 a b = k • J a b ∧
        ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0) ∧
      (∀ i j : Fin 4, i < j →
        M i j = (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • J) ∧
      ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0) := by
  intro E₄ hSix hTrans hBase hDetect o M J
  have h01 : M 0 1 = k • J := matrix_scalar o (T 0 1) H k hBase
  have hZero (i j : Fin 4) (hij : i < j) (h : ¬(i = 0 ∧ j = 1)) :
      M i j = 0 :=
    (matrix_zero_iff o (T i j)).mpr (hTrans i j hij h)
  refine ⟨h01, hZero, matrix_entries M J k h01 hZero, ?_, ?_⟩
  · intro i j hij
    exact matrix_scalar o (T i j) H _ (hSix i j hij)
  constructor
  · intro hAll
    have h01' : T 0 1 = 0 :=
      (matrix_zero_iff o (T 0 1)).mp (hAll 0 1 (by decide))
    exact (hDetect (o.toBasis 0) (o.toBasis.ne_zero 0)).mp h01'
  · intro hk i j hij
    by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      rw [h01, hk, zero_smul]
    · exact hZero i j hij h

end Fiber

theorem adapted_residue_components_give_the_actual_single_curvature_plane :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∃ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = FA) ∧
      let P := ASDGeometry.Complement G
      let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
      (∀ (s : Completion.Surface disk),
        let C := S.metricData.normalCharts s
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) →
          let q := normalChartPoint G C z hz hn
          ∀ (hR : q.val ∈ R.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
          let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
          let k := K₀ - omega * normalCurvatureRead (S.metricData.normalConnections s)
            (baseCoordinates z)
          LinearIndependent ℝ w ∧ plane q ∧
          ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) = k • H₀ ∧
            ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q),
              let M := fun i j : Fin 4 => LinearMap.toMatrix o.toBasis o.toBasis
                (ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j])).toLinearMap
              let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
              M 0 1 = k • J ∧
              (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) ∧
              (∀ a b : Fin 2,
                M 0 1 a b = k • J a b ∧
                ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0) ∧
              (∀ i j : Fin 4, i < j →
                M i j = (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • J) ∧
              ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0)) ∧
      ∀ U : Set P,
        (∀ p ∈ U, ∃ s : Completion.Surface disk,
          let C := S.metricData.normalCharts s
          ∃ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          let q := normalChartPoint G C z hz hn
          p = q ∧
          (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
          ∃ (hR : q.val ∈ R.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e)) →
        ∀ p ∈ U, plane p := by
  classical
  intro K disk ν omega S G E R
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  intro hS
  obtain ⟨FA, hFA, hUnique, hM⟩ :=
    unit_cutoff_curvature_has_its_actual_six_residue_components S hS
  let P := ASDGeometry.Complement G
  let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
    ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
  have hSingle :
      ∀ (s : Completion.Surface disk),
        let C := S.metricData.normalCharts s
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) →
          let q := normalChartPoint G C z hz hn
          ∀ (hR : q.val ∈ R.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
          let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
          let k := K₀ - omega * normalCurvatureRead (S.metricData.normalConnections s)
            (baseCoordinates z)
          LinearIndependent ℝ w ∧ plane q ∧
          ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) = k • H₀ ∧
            ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q),
              let M := fun i j : Fin 4 => LinearMap.toMatrix o.toBasis o.toBasis
                (ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j])).toLinearMap
              let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
              M 0 1 = k • J ∧
              (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) ∧
              (∀ a b : Fin 2,
                M 0 1 a b = k • J a b ∧
                ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0) ∧
              (∀ i j : Fin 4, i < j →
                M i j = (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • J) ∧
              ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0) := by
    intro s C z hz hn hcut q hR K₀ E₄ hAmb w k
    obtain ⟨H₀, hSquare, hRes, hSix, hTrans, hBase, _hSq, _hZero,
        _hAction, _hScalar, hDetect⟩ :=
      hM s z hz hn hcut hR K₀ hAmb
    have hIndependent : LinearIndependent ℝ w :=
      actual_normal_independence G C z hz hn
    have hPlane : plane q := ⟨w, hIndependent, hTrans⟩
    refine ⟨hIndependent, hPlane, H₀, hSquare, hRes, hSix, hTrans, hBase, ?_⟩
    exact upper_matrices (fun i j => FA q ![w i,w j]) H₀ k hSix hTrans hBase hDetect
  refine ⟨FA, hFA, hUnique, hSingle, ?_⟩
  intro U hU p hp
  obtain ⟨s, z, hz, hn, heq, hcut, hR, K₀, hAmb⟩ := hU p hp
  rw [heq]
  exact (hSingle s z hz hn hcut hR K₀ hAmb).2.1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∃ FA : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val FA ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = FA) ∧
      let P := ASDGeometry.Complement G
      let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
      (∀ (s : Completion.Surface disk),
        let C := S.metricData.normalCharts s
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) →
          let q := normalChartPoint G C z hz hn
          ∀ (hR : q.val ∈ R.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
          let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
          let k := K₀ - omega * normalCurvatureRead (S.metricData.normalConnections s)
            (baseCoordinates z)
          LinearIndependent ℝ w ∧ plane q ∧
          ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) = k • H₀ ∧
            ∀ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q),
              let M := fun i j : Fin 4 => LinearMap.toMatrix o.toBasis o.toBasis
                (ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j])).toLinearMap
              let J := LinearMap.toMatrix o.toBasis o.toBasis H₀.toLinearMap
              M 0 1 = k • J ∧
              (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j = 0) ∧
              (∀ a b : Fin 2,
                M 0 1 a b = k • J a b ∧
                ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → M i j a b = 0) ∧
              (∀ i j : Fin 4, i < j →
                M i j = (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • J) ∧
              ((∀ i j : Fin 4, i < j → M i j = 0) ↔ k = 0)) ∧
      ∀ U : Set P,
        (∀ p ∈ U, ∃ s : Completion.Surface disk,
          let C := S.metricData.normalCharts s
          ∃ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          let q := normalChartPoint G C z hz hn
          p = q ∧
          (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
          ∃ (hR : q.val ∈ R.neighborhood) (K₀ : ℝ),
          let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (∀ i j : Fin 4, i < j →
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ i))
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E₄ j))
            ∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) •
                  ASDReference.residueAction E R ⟨q.val,hR⟩ e)) →
        ∀ p ∈ U, plane p := adapted_residue_components_give_the_actual_single_curvature_plane.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAdaptedResidueComponentsGiveTheActualSingleCurvaturePlane
