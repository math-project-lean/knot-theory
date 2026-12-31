import KnotHolonomy.ProofExecution20261113.OriginalFixedStripExtractsBothActualReadingsInTheSameFrame
import KnotHolonomy.ProofExecution20261113.OriginalOneUnshiftedFrameActsOnEveryPhysicalSample

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open Set Filter MeasureTheory
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace ContDiff Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open KnotHolonomy.ProofExecution20261113.OriginalFixedStripExtractsBothActualReadingsInTheSameFrame
open Function Bundle Manifold
open scoped Manifold BigOperators EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
set_option linter.style.haveILetI false

local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalBothStripReadingsActOnEveryOriginalPhysicalFrame

universe u

private theorem strip_height_lower {a ℓ : ℕ} {t : ℝ} (h : a + 2 ≤ ℓ)
    (ht : t ∈ Set.Ioo ((ℓ : ℝ) - 1) (ℓ + 2)) :
    (a : ℝ) + 1 ≤ t := by
  have hcast : (a : ℝ) + 2 ≤ ℓ := by exact_mod_cast h
  linarith only [hcast, ht.1]

theorem both_strip_readings_act_on_every_original_physical_frame :
  ∀ (split : (Model 4) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : (Model 4) => (WithLp.ofLp (split x)).2
    let Z := {x : (Model 4) | normal x = 0}
    ∀ (U T : Set (Model 4)), IsOpen U → (0 : (Model 4)) ∈ U → U ⊆ T → T ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall (0 : (Model 4)) R₀ ⊆
      {x : (Model 4) | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ ε : ℝ, |ε| = 1 →
    ∀ (H : (Model 4) → Gram) (ρ : (Model 4) → ℝ) (B : Fin 4 → (Model 4) → Quaternion ℝ),
      ContDiffOn ℝ ∞ H T → (∀ x ∈ T, (H x).PosDef) →
      ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
      (∀ i, ContDiffOn ℝ ∞ (B i) T) → (∀ i z, z ∈ T → (B i z).re = 0) →
      H 0 = 1 → ρ 0 = 1 →
      let d := fun (i : Fin 4) (v : (Model 4) → Quaternion ℝ) (x : (Model 4)) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
      let D := fun (A : Fin 4 → (Model 4) → Quaternion ℝ)
        (i : Fin 4) (v : (Model 4) → Quaternion ℝ) x =>
          d i v x + B i x * v x - v x * A i x
      (∀ x ∈ T, ∀ i j,
        d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) →
      ∀ (C : Fin 4 → ℕ → (Model 4) → Quaternion ℝ)
        (Aq : ℕ → Fin 4 → (Model 4) → Quaternion ℝ) (Y : ℕ → (Model 4) → Quaternion ℝ),
      (∀ j, StrongReadAt 3 0 (C j)) →
      (∀ z ∈ T, ∀ i, StrongReadAt 3 z (C i)) →
      (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
        ∀ z ∈ T, (Aq n j z).re = 0 ∧ (C j n z).re = 0) →
      (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
        ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) →
      (∀ n, ∃ a : Fin 4 → Fin 4 → (Model 4) → Quaternion ℝ,
        let R := fun z i j =>
          a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
        (∀ O : Set (Model 4), IsOpen O → O ⊆ T →
          ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (Aq n j) (a i j) i) ∧
        (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
          R z (pairFirst p) (pairSecond p) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
              R z (pairFirst q) (pairSecond q)) = 0)) →
      ∀ (r' : ℕ → Fin 4 → (Model 4) → Quaternion ℝ) (w : ℕ → (Model 4) → Quaternion ℝ),
      let V := U \ Z
      let μ := (volume : Measure (Model 4)).restrict V
      μ = volume.restrict U →
      (∀ n i, MemLp (r' n i) 2 (volume.restrict U)) → (∀ n, MemLp (w n) 2 μ) →
      (∀ n (φ : (Model 4) → Quaternion ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
          ⟪r' n i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
      let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict U)).toReal
      ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ n ≤ M) →
  ∀ (ρ₀ : Q →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Q),
    (∀ q : Q,
      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    (∀ A : Matrix2, ψ₀ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Q)) →
      (∀ n, ∀ z ∈ T, StrongWithRowsAt 3 z (fun _ y => ρ₀ (Y n y))) →
    ∀ (raw₀ g₀ : ℕ × ℕ → (Model 4) → Q),
    (∀ n : ℕ × ℕ, ∀ (V : Set (Model 4)) (χ : (Model 4) → (Model 4)) (A : (Model 4) → Q ≃ₗᵢ[ℝ] Q)
        (F Y : (Model 4) → Q), IsOpen V →
      (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Q, ContinuousOn (fun z => A z u) V) →
      ContinuousOn F V → ContinuousOn Y V →
      (∀ z ∈ V, ‖Y z‖ = 1) →
      (∀ᵐ z ∂volume.restrict V, F z = A z (raw₀ n (χ z)) * (Y z)⁻¹) →
      ContinuousOn (g₀ n ∘ χ) V ∧ ContinuousOn (g₀ n) (χ '' V) ∧
      (g₀ n =ᵐ[volume.restrict (χ '' V)] raw₀ n) ∧
      ∀ z ∈ V, A z (g₀ n (χ z)) = F z * Y z ∧ ‖g₀ n (χ z)‖ = ‖F z‖ ∧
        (F z ≠ 0 → (‖F z‖⁻¹ • F z) * Y z =
          ‖A z (g₀ n (χ z))‖⁻¹ • A z (g₀ n (χ z)))) →
    ∀ (sign : ℝ) (m : ℕ → ℕ × ℕ) (W : Set (Model 4))
      (χ : (Model 4) → (Model 4)) (Eact : (Model 4) → Q ≃ₗᵢ[ℝ] Q),
      |sign| = 1 → IsOpen W → W ⊆ U → volume.restrict W = volume.restrict U →
      (∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Q, ContinuousOn (fun z => Eact z u) W) →
      (∀ n, w n =ᵐ[volume.restrict U] fun z => Eact z (raw₀ (m n) (χ z))) →
      (∀ n, ∀ z ∈ W, (1 : ℝ) / 2 ≤ ‖g₀ (m n) (χ z)‖ ∧ ‖g₀ (m n) (χ z)‖ ≤ 2) →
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
    let χ₀ := fun a : P => extChartAt (𝓡 4) a
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ₀ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ₀ a).symm z) (v ((χ₀ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (i : I) (α : (Model 4) → (Model 4)) (e : Bool) (Q₀ : (Model 4) → P) (aBase ℓ : ℕ),
      aBase + 2 ≤ ℓ →
      (∀ z ∈ U, ∀ p : P, proj i (α z) = p.val → z ∈ W ∧ Q₀ z = p) →
      (∀ z ∈ W, Q₀ z ∈ nativeEndRegion G e ∧
        actualCompletedHeight disk (Q₀ z).val ∈ Set.Ioo ((ℓ : ℝ) - 1) (ℓ + 2)) →
      (∀ z ∈ W, ∀ A : E.Fiber (Q₀ z) ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) (Q₀ z) A →
        ∀ q v, ASDReference.endCoefficient E e (Q₀ z)
          (A.symm (op (ρ₀ (Eact z q)) (A v))) =
            op (ρ₀ q) (ASDReference.endCoefficient E e (Q₀ z) v)) →
      ∃ (s : ℕ → ℕ) (D : Set (Model 4)) (raw Z : ℕ → (Model 4) → Matrix2) (c : Fin 4 → ℕ → (Model 4) → Matrix2),
        StrictMono s ∧ IsOpen D ∧ (0 : (Model 4)) ∈ D ∧ D ⊆ U ∧
        (∀ n, ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => raw n) ∧
          StrongWithRowsAt 3 z (fun _ => Z n)) ∧
        (∀ z ∈ D, ∀ i, StrongReadAt 3 z (c i)) ∧
        (∀ n, ∀ z ∈ D, ∀ i, fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)) +
          c i n z * Z n z = Z n z * ρ₀ (Aq (s n) i z)) ∧
        (∀ n, ∀ z ∈ D ∩ W,
          let q := sign • g₀ (m (s n)) (χ z)
          (1 : ℝ) / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧
          raw n z = ρ₀ (Eact z q) ∧ Z n z = ρ₀ (Eact z (‖q‖⁻¹ • q)) ∧
          ‖q‖ ≠ 0 ∧
          ‖q‖⁻¹ • Eact z q = Eact z (‖q‖⁻¹ • q) ∧
          Z n z = ‖q‖⁻¹ • raw n z ∧
          Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ n, ∀ z ∈ D, ∀ p : P, proj i (α z) = p.val →
          let q := sign • g₀ (m (s n)) (χ z)
          p ∈ nativeEndRegion G e ∧
          (aBase : ℝ) + 1 ≤ actualCompletedHeight disk p.val ∧
          actualCompletedHeight disk p.val ∈ Set.Ioo ((ℓ : ℝ) - 1) (ℓ + 2) ∧
          (1 : ℝ) / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧ 0 < ‖q‖ ∧
          ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A → ∀ v,
            ASDReference.endCoefficient E e p (A.symm (op (raw n z) (A v))) =
              op (ρ₀ q) (ASDReference.endCoefficient E e p v) ∧
            ASDReference.endCoefficient E e p (A.symm (op (Z n z) (A v))) =
              op (ρ₀ (‖q‖⁻¹ • q)) (ASDReference.endCoefficient E e p v) := by
  intro split normal Zaxis U T hU hzero hUT hTB R₀ hR₀ hbox ε hε H ρ B hH hpos hρ hρpos
    hB hBre hH₀ hρ₀ d D hflat C Aq Y hC hc hcont hY ha r' w V μ hμ hr hw htests
    E₀ M hM hbound ρ₀ ψ₀ hread hψ hYfix raw₀ g₀ hglobal
    sign m W χ Eact hsign hW hWU hWvol hχ hact hwraw hsize
    Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C₁ χ₀ Tr proj obs Frame op i α e Q₀ aBase ℓ hℓ hproj hregion haction
  obtain ⟨s, D₁, raw, Z, c, hs, hopen, hz, hsub, hrows, hcoeff, heq, hframe⟩ :=
    fixed_strip_extracts_both_actual_readings
      split U T hU hzero hUT hTB R₀ hR₀ hbox ε hε H ρ B hH hpos hρ hρpos
      hB hBre hH₀ hρ₀ hflat C Aq Y hC hc hcont hY ha r' w hμ hr hw htests
      M hM hbound ρ₀ ψ₀ hread hψ hYfix raw₀ g₀ hglobal
      sign m W χ Eact hsign hW hWU hWvol hχ hact hwraw hsize
  refine ⟨s, D₁, raw, Z, c, hs, hopen, hz, hsub, hrows, hcoeff, heq, hframe, ?_⟩
  intro n z hzD p hp
  obtain ⟨hzW, hpoint⟩ := hproj z (hsub hzD) p hp
  subst p
  intro q
  obtain ⟨hmem, htime⟩ := hregion z hzW
  obtain ⟨hlo, hhi, hraw, hZ, _⟩ := hframe n z ⟨hzD, hzW⟩
  refine ⟨hmem, strip_height_lower hℓ htime, htime, hlo, hhi,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlo, ?_⟩
  intro A hA v
  constructor
  · rw [hraw]
    exact haction z hzW A hA q v
  · rw [hZ]
    exact haction z hzW A hA (‖q‖⁻¹ • q) v

private theorem checkedExpected :
  ∀ (split : (Model 4) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : (Model 4) => (WithLp.ofLp (split x)).2
    let Z := {x : (Model 4) | normal x = 0}
    ∀ (U T : Set (Model 4)), IsOpen U → (0 : (Model 4)) ∈ U → U ⊆ T → T ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall (0 : (Model 4)) R₀ ⊆
      {x : (Model 4) | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ ε : ℝ, |ε| = 1 →
    ∀ (H : (Model 4) → Gram) (ρ : (Model 4) → ℝ) (B : Fin 4 → (Model 4) → Quaternion ℝ),
      ContDiffOn ℝ ∞ H T → (∀ x ∈ T, (H x).PosDef) →
      ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
      (∀ i, ContDiffOn ℝ ∞ (B i) T) → (∀ i z, z ∈ T → (B i z).re = 0) →
      H 0 = 1 → ρ 0 = 1 →
      let d := fun (i : Fin 4) (v : (Model 4) → Quaternion ℝ) (x : (Model 4)) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
      let D := fun (A : Fin 4 → (Model 4) → Quaternion ℝ)
        (i : Fin 4) (v : (Model 4) → Quaternion ℝ) x =>
          d i v x + B i x * v x - v x * A i x
      (∀ x ∈ T, ∀ i j,
        d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) →
      ∀ (C : Fin 4 → ℕ → (Model 4) → Quaternion ℝ)
        (Aq : ℕ → Fin 4 → (Model 4) → Quaternion ℝ) (Y : ℕ → (Model 4) → Quaternion ℝ),
      (∀ j, StrongReadAt 3 0 (C j)) →
      (∀ z ∈ T, ∀ i, StrongReadAt 3 z (C i)) →
      (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
        ∀ z ∈ T, (Aq n j z).re = 0 ∧ (C j n z).re = 0) →
      (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
        ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) →
      (∀ n, ∃ a : Fin 4 → Fin 4 → (Model 4) → Quaternion ℝ,
        let R := fun z i j =>
          a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
        (∀ O : Set (Model 4), IsOpen O → O ⊆ T →
          ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (Aq n j) (a i j) i) ∧
        (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
          R z (pairFirst p) (pairSecond p) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
              R z (pairFirst q) (pairSecond q)) = 0)) →
      ∀ (r' : ℕ → Fin 4 → (Model 4) → Quaternion ℝ) (w : ℕ → (Model 4) → Quaternion ℝ),
      let V := U \ Z
      let μ := (volume : Measure (Model 4)).restrict V
      μ = volume.restrict U →
      (∀ n i, MemLp (r' n i) 2 (volume.restrict U)) → (∀ n, MemLp (w n) 2 μ) →
      (∀ n (φ : (Model 4) → Quaternion ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
          ⟪r' n i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
      let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict U)).toReal
      ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ n ≤ M) →
  ∀ (ρ₀ : Q →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Q),
    (∀ q : Q,
      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    (∀ A : Matrix2, ψ₀ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Q)) →
      (∀ n, ∀ z ∈ T, StrongWithRowsAt 3 z (fun _ y => ρ₀ (Y n y))) →
    ∀ (raw₀ g₀ : ℕ × ℕ → (Model 4) → Q),
    (∀ n : ℕ × ℕ, ∀ (V : Set (Model 4)) (χ : (Model 4) → (Model 4)) (A : (Model 4) → Q ≃ₗᵢ[ℝ] Q)
        (F Y : (Model 4) → Q), IsOpen V →
      (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Q, ContinuousOn (fun z => A z u) V) →
      ContinuousOn F V → ContinuousOn Y V →
      (∀ z ∈ V, ‖Y z‖ = 1) →
      (∀ᵐ z ∂volume.restrict V, F z = A z (raw₀ n (χ z)) * (Y z)⁻¹) →
      ContinuousOn (g₀ n ∘ χ) V ∧ ContinuousOn (g₀ n) (χ '' V) ∧
      (g₀ n =ᵐ[volume.restrict (χ '' V)] raw₀ n) ∧
      ∀ z ∈ V, A z (g₀ n (χ z)) = F z * Y z ∧ ‖g₀ n (χ z)‖ = ‖F z‖ ∧
        (F z ≠ 0 → (‖F z‖⁻¹ • F z) * Y z =
          ‖A z (g₀ n (χ z))‖⁻¹ • A z (g₀ n (χ z)))) →
    ∀ (sign : ℝ) (m : ℕ → ℕ × ℕ) (W : Set (Model 4))
      (χ : (Model 4) → (Model 4)) (Eact : (Model 4) → Q ≃ₗᵢ[ℝ] Q),
      |sign| = 1 → IsOpen W → W ⊆ U → volume.restrict W = volume.restrict U →
      (∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Q, ContinuousOn (fun z => Eact z u) W) →
      (∀ n, w n =ᵐ[volume.restrict U] fun z => Eact z (raw₀ (m n) (χ z))) →
      (∀ n, ∀ z ∈ W, (1 : ℝ) / 2 ≤ ‖g₀ (m n) (χ z)‖ ∧ ‖g₀ (m n) (χ z)‖ ≤ 2) →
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
    let χ₀ := fun a : P => extChartAt (𝓡 4) a
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ₀ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ₀ a).symm z) (v ((χ₀ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (i : I) (α : (Model 4) → (Model 4)) (e : Bool) (Q₀ : (Model 4) → P) (aBase ℓ : ℕ),
      aBase + 2 ≤ ℓ →
      (∀ z ∈ U, ∀ p : P, proj i (α z) = p.val → z ∈ W ∧ Q₀ z = p) →
      (∀ z ∈ W, Q₀ z ∈ nativeEndRegion G e ∧
        actualCompletedHeight disk (Q₀ z).val ∈ Set.Ioo ((ℓ : ℝ) - 1) (ℓ + 2)) →
      (∀ z ∈ W, ∀ A : E.Fiber (Q₀ z) ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) (Q₀ z) A →
        ∀ q v, ASDReference.endCoefficient E e (Q₀ z)
          (A.symm (op (ρ₀ (Eact z q)) (A v))) =
            op (ρ₀ q) (ASDReference.endCoefficient E e (Q₀ z) v)) →
      ∃ (s : ℕ → ℕ) (D : Set (Model 4)) (raw Z : ℕ → (Model 4) → Matrix2) (c : Fin 4 → ℕ → (Model 4) → Matrix2),
        StrictMono s ∧ IsOpen D ∧ (0 : (Model 4)) ∈ D ∧ D ⊆ U ∧
        (∀ n, ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => raw n) ∧
          StrongWithRowsAt 3 z (fun _ => Z n)) ∧
        (∀ z ∈ D, ∀ i, StrongReadAt 3 z (c i)) ∧
        (∀ n, ∀ z ∈ D, ∀ i, fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)) +
          c i n z * Z n z = Z n z * ρ₀ (Aq (s n) i z)) ∧
        (∀ n, ∀ z ∈ D ∩ W,
          let q := sign • g₀ (m (s n)) (χ z)
          (1 : ℝ) / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧
          raw n z = ρ₀ (Eact z q) ∧ Z n z = ρ₀ (Eact z (‖q‖⁻¹ • q)) ∧
          ‖q‖ ≠ 0 ∧
          ‖q‖⁻¹ • Eact z q = Eact z (‖q‖⁻¹ • q) ∧
          Z n z = ‖q‖⁻¹ • raw n z ∧
          Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ n, ∀ z ∈ D, ∀ p : P, proj i (α z) = p.val →
          let q := sign • g₀ (m (s n)) (χ z)
          p ∈ nativeEndRegion G e ∧
          (aBase : ℝ) + 1 ≤ actualCompletedHeight disk p.val ∧
          actualCompletedHeight disk p.val ∈ Set.Ioo ((ℓ : ℝ) - 1) (ℓ + 2) ∧
          (1 : ℝ) / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧ 0 < ‖q‖ ∧
          ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A → ∀ v,
            ASDReference.endCoefficient E e p (A.symm (op (raw n z) (A v))) =
              op (ρ₀ q) (ASDReference.endCoefficient E e p v) ∧
            ASDReference.endCoefficient E e p (A.symm (op (Z n z) (A v))) =
              op (ρ₀ (‖q‖⁻¹ • q)) (ASDReference.endCoefficient E e p v) := both_strip_readings_act_on_every_original_physical_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothStripReadingsActOnEveryOriginalPhysicalFrame
