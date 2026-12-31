import KnotHolonomy.ProofExecution20261113.OriginalReferenceCurvatureUsesItsActualResidueEndomorphism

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
open OriginalReferenceCurvatureUsesItsActualResidueEndomorphism

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitCutoffCurvatureHasItsActualSixResidueComponents

universe u

private theorem horizontal_minor :
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (E₄ 0) 0 * (E₄ 1) 1 - (E₄ 0) 1 * (E₄ 1) 0 = 1 := by
  intro E₄
  simp [E₄, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

-- In an ordered pair other than 01 the second vector is always normal.
private theorem transverse_minor (i j : Fin 4) (hij : i < j)
    (htrans : ¬(i = 0 ∧ j = 1)) :
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0 = 0 := by
  intro E₄
  have hj₀ : j ≠ 0 := by omega
  have hj₁ : j ≠ 1 := by omega
  have h₀ : (E₄ j) 0 = 0 := by
    simp [E₄, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Ne.symm hj₀]
  have h₁ : (E₄ j) 1 = 0 := by
    simp [E₄, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Ne.symm hj₁]
  rw [h₀, h₁, mul_zero, mul_zero, sub_zero]

section Fiber

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [CompleteSpace V]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem forget_adjoint_zero (T : ASDAdjoint.AdjointFiber V)
    (ht : ASDAdjoint.AdjointFiber.toEnd V T = 0) : T = 0 := by
  apply Subtype.ext
  exact ht

omit [CompleteSpace V] in
private theorem apply_residue_scalar (H : V →L[ℂ] V)
    (A : V → V) (hA : ∀ v, H v = A v) (c : ℝ) (v : V) :
    c • A v = (c • H) v := by
  exact congrArg (fun w : V => c • w) (hA v).symm

private theorem read_horizontal
    (T : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber V)
    (H : V →L[ℂ] V) (k : ℝ) :
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd V (T i j) =
        (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H) →
    ASDAdjoint.AdjointFiber.toEnd V (T 0 1) = k • H := by
  intro E₄ h
  have h₀₁ := h 0 1 (by decide)
  have hm : (E₄ 0) 0 * (E₄ 1) 1 - (E₄ 0) 1 * (E₄ 1) 0 = 1 :=
    horizontal_minor
  rw [hm, mul_one] at h₀₁
  exact h₀₁

private theorem read_transverse
    (T : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber V)
    (H : V →L[ℂ] V) (k : ℝ) :
    let E₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd V (T i j) =
        (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H) →
    ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → T i j = 0 := by
  intro E₄ h i j hij htrans
  apply forget_adjoint_zero
  have hm : (E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0 = 0 :=
    transverse_minor i j hij htrans
  rw [h i j hij, hm, mul_zero, zero_smul]

private theorem horizontal_square
    (T : ASDAdjoint.AdjointFiber V) (H : V →L[ℂ] V) (k : ℝ)
    (hH : H ^ 2 = -1) (ht : ASDAdjoint.AdjointFiber.toEnd V T = k • H) :
    ∀ e : V, ASDAdjoint.AdjointFiber.toEnd V T
      (ASDAdjoint.AdjointFiber.toEnd V T e) = (-(k ^ 2)) • e := by
  intro e
  have hneg : H (H e) = -e := by
    rw [pow_two] at hH
    exact congrArg (fun L : V →L[ℂ] V => L e) hH
  rw [ht]
  change k • H (k • H e) = _
  have hlin : H (k • H e) = k • H (H e) :=
    map_smul (H.restrictScalars ℝ) k (H e)
  rw [hlin, hneg, smul_smul, pow_two, neg_smul, smul_neg]

private theorem horizontal_recovers_scalar
    (T : ASDAdjoint.AdjointFiber V) (H : V →L[ℂ] V) (k : ℝ)
    (hH : H ^ 2 = -1) (ht : ASDAdjoint.AdjointFiber.toEnd V T = k • H) :
    (∀ e : V, ASDAdjoint.AdjointFiber.toEnd V T (H e) = (-k) • e) ∧
    (∀ e : V, e ≠ 0 → ∀ c : ℝ,
      ASDAdjoint.AdjointFiber.toEnd V T (H e) = (-c) • e ↔ c = k) ∧
    (∀ e : V, e ≠ 0 → (T = 0 ↔ k = 0)) := by
  have hneg (e : V) : H (H e) = -e := by
    rw [pow_two] at hH
    exact congrArg (fun L : V →L[ℂ] V => L e) hH
  have hread (e : V) : ASDAdjoint.AdjointFiber.toEnd V T (H e) = (-k) • e := by
    rw [ht]
    change k • H (H e) = _
    rw [hneg, smul_neg, neg_smul]
  have hrecover (e : V) (he : e ≠ 0) (c : ℝ) :
      ASDAdjoint.AdjointFiber.toEnd V T (H e) = (-c) • e ↔ c = k := by
    rw [hread e]
    constructor
    · intro h
      have heq : -k = -c := smul_left_injective ℝ he h
      exact (neg_injective heq).symm
    · intro h
      rw [h]
  refine ⟨hread, hrecover, ?_⟩
  intro e he
  constructor
  · intro hzero
    apply Eq.symm
    apply (hrecover e he 0).mp
    rw [hzero, neg_zero, zero_smul]
    rfl
  · intro hk
    apply forget_adjoint_zero
    rw [ht, hk, zero_smul]

private theorem upper_zero_criterion
    (T : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber V)
    (H : V →L[ℂ] V) (k : ℝ)
    (ht : ASDAdjoint.AdjointFiber.toEnd V (T 0 1) = k • H)
    (hz : ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → T i j = 0) :
    (∀ i j : Fin 4, i < j → T i j = 0) ↔ k • H = 0 := by
  constructor
  · intro hall
    rw [← ht, hall 0 1 (by decide)]
    rfl
  · intro hk i j hij
    by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      exact forget_adjoint_zero _ (ht.trans hk)
    · exact hz i j hij h

end Fiber

-- Only the six ordered inputs of the ambient calculation are available.
-- Specialize the two-vector identity before converting the residue action
-- into evaluation of the endomorphism selected by the reference theorem.
private theorem ambient_to_six :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ∀ (FA : ASDClosedGraph.TwoForm E) (s : Completion.Surface disk),
        let C := S.metricData.normalCharts s
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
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
          ∀ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
          (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) →
          let w := fun i : Fin 4 => normalChartVector G C z hz hn (E₄ i)
          let k := K₀ - omega * normalCurvatureRead (S.metricData.normalConnections s)
            (baseCoordinates z)
          (∀ u v : Model 4,
            let du := normalChartVector G C z hz hn u
            let dv := normalChartVector G C z hz hn v
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
            (∀ e : E.AmbientFiber q.val,
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val =
                ((K₀ * (u 0 * v 1 - u 1 * v 0)) • H₀) e) →
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![du,dv]) =
              (k * (u 0 * v 1 - u 1 * v 0)) • H₀) →
          ∀ i j : Fin 4, i < j →
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j]) =
              (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀ := by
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
  intro FA s C z hz hn q hR K₀ E₄ hAmb H₀ hRes w k hLocal i j hij
  apply hLocal (E₄ i) (E₄ j)
  intro e
  exact (hAmb i j hij e).trans
    (apply_residue_scalar H₀ (fun v => ASDReference.residueAction E R ⟨q.val,hR⟩ v)
      hRes (K₀ * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) e)

theorem unit_cutoff_curvature_has_its_actual_six_residue_components :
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
          ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) = k • H₀ ∧
            (∀ e : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1])
              (ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) e) = (-(k ^ 2)) • e) ∧
            ((∀ i j : Fin 4, i < j → FA q ![w i,w j] = 0) ↔ k • H₀ = 0) ∧
            (∀ e : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1])
              (H₀ e) = (-k) • e) ∧
            (∀ e : E.Fiber q, e ≠ 0 → ∀ c : ℝ,
              ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) (H₀ e) = (-c) • e ↔ c = k) ∧
            (∀ e : E.Fiber q, e ≠ 0 → (FA q ![w 0,w 1] = 0 ↔ k = 0)) := by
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
  obtain ⟨FA, hFA, hUnique, hLocal⟩ :=
    reference_curvature_uses_its_actual_residue_endomorphism S hS
  refine ⟨FA, hFA, hUnique, ?_⟩
  intro s C z hz hn hcut q hR K₀ E₄ hAmb w k
  obtain ⟨H₀, hSquare, hRes, hApply⟩ := hLocal s z hz hn hcut hR
  have hSix : ∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j]) =
        (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀ :=
    ambient_to_six S FA s z hz hn hR K₀ hAmb H₀ hRes (hApply K₀)
  let T := fun i j : Fin 4 => FA q ![w i,w j]
  have hTrans : ∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → T i j = 0 :=
    read_transverse T H₀ k hSix
  have hBase : ASDAdjoint.AdjointFiber.toEnd _ (T 0 1) = k • H₀ :=
    read_horizontal T H₀ k hSix
  refine ⟨H₀, hSquare, hRes, hSix, hTrans, hBase, ?_, ?_, ?_⟩
  · exact horizontal_square (T 0 1) H₀ k hSquare hBase
  · exact upper_zero_criterion T H₀ k hBase hTrans
  · exact horizontal_recovers_scalar (T 0 1) H₀ k hSquare hBase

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
          ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
            (∀ i j : Fin 4, i < j →
              ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w i,w j]) =
                (k * ((E₄ i) 0 * (E₄ j) 1 - (E₄ i) 1 * (E₄ j) 0)) • H₀) ∧
            (∀ i j : Fin 4, i < j → ¬(i = 0 ∧ j = 1) → FA q ![w i,w j] = 0) ∧
            ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) = k • H₀ ∧
            (∀ e : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1])
              (ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) e) = (-(k ^ 2)) • e) ∧
            ((∀ i j : Fin 4, i < j → FA q ![w i,w j] = 0) ↔ k • H₀ = 0) ∧
            (∀ e : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1])
              (H₀ e) = (-k) • e) ∧
            (∀ e : E.Fiber q, e ≠ 0 → ∀ c : ℝ,
              ASDAdjoint.AdjointFiber.toEnd _ (FA q ![w 0,w 1]) (H₀ e) = (-c) • e ↔ c = k) ∧
            (∀ e : E.Fiber q, e ≠ 0 → (FA q ![w 0,w 1] = 0 ↔ k = 0)) := unit_cutoff_curvature_has_its_actual_six_residue_components.{u}

end KnotHolonomy.ProofExecution20261113.OriginalUnitCutoffCurvatureHasItsActualSixResidueComponents
