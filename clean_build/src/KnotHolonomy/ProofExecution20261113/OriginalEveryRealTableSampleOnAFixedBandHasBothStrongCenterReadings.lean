import KnotHolonomy.ProofExecution20261113.OriginalActualZeroTracesSupplyBothPhysicalTestsForEverySampleAboveThree
import KnotHolonomy.ProofExecution20261113.OriginalOrderedReadingsRecoverEveryFixedGaugeAndItsActualConnectionSlots
import KnotHolonomy.ProofExecution20261113.OriginalOneSlabCarriesTheActualFourColumnsAndAllPhysicalFrameActions
import KnotHolonomy.ProofExecution20261113.OriginalEveryAdmissibleSampleOfOneTableHasBothFixedStripTests
import KnotHolonomy.ProofExecution20261113.OriginalBothStripReadingsActOnEveryOriginalPhysicalFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open Set Filter Function MeasureTheory Manifold Bundle
open Module hiding Flat
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open scoped Classical BoundedContinuousFunction
set_option maxHeartbeats 1510000000
set_option linter.style.haveILetI false
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open private universalMovingTest from
  KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest
open OriginalActualZeroTracesSupplyBothPhysicalTestsForEverySampleAboveThree
open OriginalOrderedReadingsRecoverEveryFixedGaugeAndItsActualConnectionSlots
open OriginalOneSlabCarriesTheActualFourColumnsAndAllPhysicalFrameActions
open OriginalEveryAdmissibleSampleOfOneTableHasBothFixedStripTests
open OriginalBothStripReadingsActOnEveryOriginalPhysicalFrame
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
open scoped EuclideanSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRealTableSampleOnAFixedBandHasBothStrongCenterReadings

universe u

private theorem completed_band_on_one_physical_side
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (p : Completion.Ambient disk) (ℓ : ℕ)
    (hℓ : 5 ≤ ℓ) (hp : actualCompletedHeight disk p ∈ Ioo ((ℓ : ℝ) - 1) (ℓ + 2)) :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ (e : Bool) (Ω : Set (Completion.Ambient disk)), IsOpen Ω ∧ p ∈ Ω ∧
      ∀ q : ASDGeometry.Complement G, q.val ∈ Ω →
        q ∈ nativeEndRegion G e ∧
        actualCompletedHeight disk q.val ∈ Ioo ((ℓ : ℝ) - 1) (ℓ + 2) ∧
        3 ≤ actualCompletedHeight disk q.val ∧
        ∃ z : UnitS3 × Completion.PositiveTime, 1 < z.2.val ∧
          ASDGeometry.openEndMap (d := disk) e z = q.val := by
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hhigh : 1 < actualCompletedHeight disk p := by linarith only [h5, hp.1]
  have high (d : ImmersedDisk K) (y : Completion.Ambient d)
      (hy : 1 < actualCompletedHeight d y) :
      ∃ (e : Bool) (z : UnitS3 × Completion.PositiveTime),
        1 < z.2.val ∧ ASDGeometry.openEndMap (d := d) e z = y := by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    rcases q with x | ⟨a, t⟩
    · change 1 < actualCompletedHeight d (Completion.ambientCore d x) at hy
      rw [actualCompletedHeight_core] at hy
      exact False.elim ((not_lt_of_ge zero_le_one) hy)
    · change 1 < t.val at hy
      let u : Completion.PositiveTime := ⟨t.val, zero_lt_one.trans hy⟩
      change ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ ASDGeometry.openEndMap (d := d) e p = Completion.ambientEnd d (a, t)
      have ha := a.property
      change a.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d) at ha
      rw [global_boundary_collar_ends d] at ha
      rcases ha with ⟨z, hz⟩ | ⟨z, hz⟩
      · have he : Completion.outerBoundary d z = a := Subtype.ext hz
        refine ⟨true, (z, u), hy, ?_⟩
        exact congrArg (fun b => Completion.ambientEnd d (b, t)) he
      · have he : Completion.innerBoundary d z = a := Subtype.ext hz
        refine ⟨false, (z, u), hy, ?_⟩
        exact congrArg (fun b => Completion.ambientEnd d (b, t)) he
  obtain ⟨e, z, _, he⟩ := high disk p hhigh
  let U := ASDGeometry.openEndMap (d := disk) e
  have hU : Topology.IsOpenEmbedding U := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  let I := Ioo ((ℓ : ℝ) - 1) ((ℓ : ℝ) + 2)
  refine ⟨e, Set.range U ∩ actualCompletedHeight disk ⁻¹' I,
    hU.isOpen_range.inter (isOpen_Ioo.preimage (actualCompletedHeight_continuous disk)),
    ⟨⟨z, he⟩, hp⟩, ?_⟩
  intro q hq
  obtain ⟨v, hv⟩ := hq.1
  have ht : actualCompletedHeight disk q.val = v.2.val :=
    (congrArg (actualCompletedHeight disk) hv.symm).trans (actualCompletedHeight_openEnd disk e v)
  have h3 : 3 ≤ actualCompletedHeight disk q.val := by
    have hlo : (ℓ : ℝ) - 1 < actualCompletedHeight disk q.val := hq.2.1
    linarith only [hlo, h5]
  have h1 : 1 < v.2.val := by linarith only [ht, h3]
  exact ⟨⟨v, h1, hv⟩, hq.2, h3, v, h1, hv⟩

private theorem actual_unit_within_the_three_bands
    (a ℓ N : ℕ) (ha : a + 2 ≤ ℓ) (hN : ℓ + 4 ≤ N)
    (s : ℝ) (hs : s ∈ Ioo ((ℓ : ℝ) - 1) (ℓ + 2)) :
    ∃ k : ℕ, a + 1 ≤ k ∧ k + 3 ≤ N ∧ (k : ℝ) ≤ s ∧ s ≤ (k : ℝ) + 1 := by
  rcases le_total s (ℓ : ℝ) with h | h
  · refine ⟨ℓ - 1, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_one]
    exact ⟨hs.1.le, by linarith only [h]⟩
  rcases le_total s ((ℓ : ℝ) + 1) with h' | h'
  · exact ⟨ℓ, by omega, by omega, h, h'⟩
  · refine ⟨ℓ + 1, by omega, by omega, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨h', by linarith only [hs.2]⟩

theorem every_real_table_sample_on_a_fixed_band_has_both_strong_center_readings :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    S.GeometryConditions → S.BoundaryIsFlat → 1 < ν → S.order = 4 →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        ActualFlatNormalConvention S → ActualSourceFrameReads S →
      let TF := ASDClosedGraph.TwoForm E
      ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further BN body →
      ∀ (P₁ : CobordismPerturbations.Data Knot) (Vout : ∀ e, SmoothGradientOutput ν (P₁.family e)),
        P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
      ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
        let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
        let Zero := fun x : S.Configuration =>
          ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
            actualFullZeroTrace S P₁.family Vout path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (x i)) →
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    ∀ A : ℕ → H, (∀ n, Phys (x n) (A n)) →
    let U := fun e => nativeEndRegion G e
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ (ε : Bool → ℝ) (g' : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (J₀ : Model 4 ≃L[ℝ] (ℝ × Model 3)),
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (aBase : ℕ) (N : ℕ → ℕ) (b' : ℕ → ℝ), 3 ≤ aBase →
    ∀ (vrow : ∀ e : Bool, ℕ × ℕ → ℝ × EndBase Knot e → Quaternion ℝ × F₄),
    let m := fun (a n : ℕ) (e : Bool) =>
      ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b' n))).prod (endBaseVolume Knot ν e)
    (∀ (e : Bool) (n : ℕ), aBase ≤ n →
      MemLp (fun p => (vrow e (aBase, n) p).2) 2 (m aBase n e) ∧
      (∫ p, (1 + p.1 - (aBase : ℝ)) * ‖(vrow e (aBase, n) p).2‖ ^ 2 ∂m aBase n e) ≤ 25 * E₀) →
    (∀ e, ε e = 1 ∨ ε e = -1) →
    ∀ (raw : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (Good : ∀ e : Bool, H → ℝ → ℝ → ℝ → (ℝ × EndBase Knot e → Quaternion ℝ × F₄) → Prop)
      (err : Bool → ℕ × ℕ → ℝ),
    let enc := fun e (p : ℝ × EndBase Knot e) => J₀.symm (p.1, σ e p.2)
    (∀ e, universalMovingTest S e ψ₀ (Good e)) →
    (∀ e n p, raw e n (enc e p) = (vrow e n p).1) →
            (∀ e, ∀ n : ℕ × ℕ,
                  ∀ (V : Set (Model 4)) (χ : (Model 4) → (Model 4)) (A : (Model 4) → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                    (F Y : (Model 4) → Quaternion ℝ), IsOpen V →
                    (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
                    (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
                    ContinuousOn F V → ContinuousOn Y V →
                    (∀ z ∈ V, ‖Y z‖ = 1) →
                    (∀ᵐ z ∂volume.restrict V,
                      F z = A z (raw e n (χ z)) * (Y z)⁻¹) →
                    ContinuousOn (g' e n ∘ χ) V ∧
                    ContinuousOn (g' e n) (χ '' V) ∧
                    (g' e n =ᵐ[volume.restrict (χ '' V)] raw e n) ∧
                    ∀ z ∈ V,
                      A z (g' e n (χ z)) = F z * Y z ∧
                      ‖g' e n (χ z)‖ = ‖F z‖ ∧
                      (F z ≠ 0 →
                        (‖F z‖⁻¹ • F z) * Y z =
                          ‖A z (g' e n (χ z))‖⁻¹ • A z (g' e n (χ z)))) →
            (∀ e, ∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N m →
              (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
              Good e (A m) (aBase : ℝ) (b' m) (err e (aBase, m)) (vrow e (aBase, m))) →
            (∀ e, ∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
              ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : EndBase Knot e,
                1 / 2 ≤ ‖g' e (aBase, n) (enc e (t, y))‖ ∧ ‖g' e (aBase, n) (enc e (t, y))‖ ≤ 2) →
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
    let e₄ := S4StereographicMetric.basis
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let w := fun (e : Bool) (n : ℕ) (p : P) => ε e • g' e (aBase, n) (enc e (θ e p))
    ∀ (ℓ : ℕ) (p₀ : Completion.Ambient disk), aBase + 2 ≤ ℓ →
      actualCompletedHeight disk p₀ ∈ Ioo ((ℓ : ℝ) - 1) (ℓ + 2) →
    ∀ m : ℕ → ℕ, (∀ n, aBase ≤ m n) → (∀ n, ℓ + 4 ≤ N (m n)) →
      ∃ (i : I) (R : ℝ) (B : ℕ → Fin 4 → Model 4 → V)
        (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
        base i = p₀ ∧ SameOriginalChartRows S (x ∘ m) i R B ∧
        0 < t ∧ (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
        α '' ClosedBall ⊆ Metric.ball (ctr i) R ∧
        ∃ (κ : ℕ → ℕ) (D : Set (Model 4)) (g : ℕ → Fin 4 → Model 4 → V)
          (R₀ Y : ℕ → Model 4 → Matrix2) (d : Fin 4 → ℕ → Model 4 → Matrix2),
          StrictMono κ ∧ IsOpen D ∧ 0 ∈ D ∧ D ⊆ B₂ ∧
          (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
            ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
             g n k z = t • ∑ l : Fin 4, (L (e₄ k)).ofLp l • B (κ n) l (α z)) ∧
          (∀ n, ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => R₀ n) ∧ StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ D, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ D, ∀ k, fderiv ℝ (Y n) z (e₄ k) + d k n z * Y n z =
            Y n z * matrixRead (g n k z)) ∧
          ∀ n, ∀ z ∈ D, ∀ p : P, proj i (α z) = p.val →
            ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ actualCompletedHeight disk p.val ∧
              0 < ‖w e (m (κ n)) p‖ ∧
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ v,
                ASDReference.endCoefficient E e p (F.symm (op (R₀ n z) (F v))) =
                  op (ρ₀ (w e (m (κ n)) p)) (ASDReference.endCoefficient E e p v) ∧
                ASDReference.endCoefficient E e p (F.symm (op (Y n z) (F v))) =
                  op (ρ₀ (‖w e (m (κ n)) p‖⁻¹ • w e (m (κ n)) p))
                    (ASDReference.endCoefficient E e p v) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro P μ₀ hG hFlat hν horder x F f E₀ hE hsmall hx hf hbound hNormal hFrames
    TF Z value further BN body htable P₁ Vout hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hzero
    H Phys A hA U c hc θ hθ σ ρ₀ hρ₀ ε g' J₀ ψ₀ hψ₀ aBase N b' ha vrow bandMeasure hv hε
    raw Good err enc htest henc hglobal hgood hnorm
    I C χ Tr ctr proj obs B₂ Frame op e₄ Q base w ℓ p₀ hℓ hp₀ m hm hN
  have hνnat : 0 < ν := Nat.zero_lt_one.trans hν
  have hνreal : 0 < (ν : ℝ) := by exact_mod_cast hνnat
  obtain ⟨e, Ω, hΩ, hpΩ, hphysical⟩ :=
    completed_band_on_one_physical_side G p₀ ℓ ((Nat.add_le_add_right ha 2).trans hℓ) hp₀
  have pick := actual_zero_traces_supply_both_physical_tests_for_every_sample_above_three
    S hG hFlat hν Ω hΩ (fun q hq => ⟨e, (hphysical q hq).2.2.2⟩) x F f E₀ hE hsmall
    hx hf hbound (fun q hq => (hphysical q hq).2.2.1) hNormal hFrames
    Z value further BN body htable P₁ Vout hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hzero
    m p₀ hpΩ id strictMono_id
  obtain ⟨i, exCenter⟩ := pick
  have hbase := exCenter.1
  have haxis := exCenter.2.1
  have rawChart := exCenter.2.2
  clear exCenter
  obtain ⟨R, sgn, g, B, D₀, L, t, α₀, _, _, _, r, τ, W, _, exRows⟩ := rawChart
  have hfull := exRows.2.1
  have hrow := exRows.2.2.1
  have hR := exRows.2.2.2.1
  have ht := exRows.2.2.2.2.2.2.1
  have ht₁ := exRows.2.2.2.2.2.2.2.1
  have coord := exRows.2.2.2.2.2.2.2.2
  clear exRows
  have hα := coord.2.1
  have hball := coord.2.2.2.1
  have habove := coord.2.2.2.2.1
  have radii := coord.2.2.2.2.2
  clear coord
  have hr := radii.2.2.2.2.2.1
  have hrsmall := radii.2.2.2.2.2.2.1
  have reg := radii.2.2.2.2.2.2.2.2
  clear radii
  have hτ := reg.2.2.1
  have smoothData := reg.2.2.2.2.2
  clear reg
  obtain ⟨F₀, u₀, exFields⟩ := smoothData
  have hF₀ := exFields.1
  have hu₀ := exFields.2.1
  have localData := exFields.2.2
  clear exFields
  obtain ⟨εloc, exSign⟩ := localData
  have hεloc := exSign.1
  have hTB := exSign.2.1
  have hbox := exSign.2.2.1
  have hG0 := exSign.2.2.2.1
  have hGs := exSign.2.2.2.2.2.1
  have hpos := exSign.2.2.2.2.2.2.2.1
  have mapsData := exSign.2.2.2.2.2.2.2.2
  clear exSign
  obtain ⟨ρ₄, φ, exMaps⟩ := mapsData
  have hρ := exMaps.1
  have hφ := exMaps.2.1
  have strongData := exMaps.2.2.2.2.2.2
  clear exMaps
  have hC0 := strongData.1
  have hC := strongData.2.1
  have hcont := strongData.2.2.1
  have hY := strongData.2.2.2.1
  have haq := strongData.2.2.2.2.1
  have scaleData := strongData.2.2.2.2.2
  clear strongData
  obtain ⟨Pscale, exScale⟩ := scaleData
  have hscale := exScale.1
  have hαeq := exScale.2.1
  have hvalidT := exScale.2.2.2.2.2.1
  have haxisDomain := exScale.2.2.2.2.2.2.2.1
  have referenceData := exScale.2.2.2.2.2.2.2.2
  clear exScale
  have referenceRows := referenceData.2.2
  clear referenceData
  obtain ⟨_, exReference⟩ := referenceRows
  have densityData := exReference.2.2.2.2
  clear exReference
  have hdmeas := densityData.1
  have hdpos := densityData.2.1
  have hdcont := densityData.2.2.1
  have hdstrict := densityData.2.2.2.1
  have hWbase := densityData.2.2.2.2.1
  have hDae := densityData.2.2.2.2.2.1
  have liftData := densityData.2.2.2.2.2.2
  clear densityData
  obtain ⟨q₀, q, exLift⟩ := liftData
  have hq₀ := exLift.1
  have hqq := exLift.2.1
  have hq := exLift.2.2.1
  have hqmap := exLift.2.2.2.1
  have orbitData := exLift.2.2.2.2.2
  clear exLift
  obtain ⟨Γ, hfin, exDeck⟩ := orbitData
  have hactO := exDeck.1
  have hmp := exDeck.2.1
  have hOU := exDeck.2.2.1
  have hOD := exDeck.2.2.2.1
  have horbit := exDeck.2.2.2.2.1
  have densityOnChart := exDeck.2.2.2.2.2
  clear exDeck
  have hDδ := densityOnChart.1
  have hD₁zero := densityOnChart.2.1
  have hDens0 := densityOnChart.2.2.1
  have hDens := densityOnChart.2.2.2.1
  have hDensPos := densityOnChart.2.2.2.2.1
  have hκtest := densityOnChart.2.2.2.2.2
  clear densityOnChart
  subst α₀
  let α := actualAffineCoordinateEquiv (ctr i) Pscale
  let T := Metric.ball (0 : Model 4) (r/4)
  have hr4 : 0 < r / 4 := div_pos hr (by norm_num)
  have hT0 : (0 : Model 4) ∈ T := Metric.mem_ball_self hr4
  have hTB₂ : T ⊆ B₂ := Metric.ball_subset_ball (by linarith only [hrsmall] : r/4 ≤ (1:ℝ)/8)
  have hTQ : T ⊆ Q := hTB₂.trans <|
    (Metric.ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/4)).trans Metric.ball_subset_closedBall
  have hTclosed : T ⊆ ClosedBall := hTB.trans Metric.ball_subset_closedBall
  have ordered :=
    ordered_readings_recover_every_fixed_gauge_and_its_actual_connection_slots
      S hG hνnat horder (x ∘ m) i R B L t α hrow ht hα hball τ F₀ W u₀ hF₀
      (fun n => ⟨(hu₀ n).2.1, (hu₀ n).2.2.1⟩) ρ₄ φ hρ hφ ρ₀ ψ₀ hρ₀ hψ₀ T hTB₂ hC
  have hφeq := ordered.2.1
  have hYfix := ordered.2.2.2.2.1
  have hAqRead := ordered.2.2.2.2.2.1
  clear ordered
  subst φ
  let K₀ := Metric.closedBall (0 : Model 4) (1 / 8 : ℝ)
  let Y := fun n z => ψ₀ (u₀ n z : Matrix2)
  let Aq := fun n j z => ψ₀ (matrixRead (F₀ (τ n) j z))
  let Cbar := fun j n (z : Model 4) =>
    ψ₀ (matrixRead (if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0))
  let P₄ : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (e₄ j)).ofLp a
  let G₁ := fun z => P₄ᵀ * (g (α z) * P₄)
  let Uloc := Metric.ball (ctr i) R
  let valid₀ := Sum.elim (fun a : P => (χ a).target)
    (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
  have hvalidT₀ : ∀ z ∈ T, α z ∈ valid₀ := by
    have dropBase : ∀ j : I, Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (Tr a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) j ⊆
        Sum.elim (fun a : P => (χ a).target)
          (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) j := by
      rintro (a | s)
      · exact inter_subset_left
      · exact Set.Subset.rfl
    exact fun z hz => dropBase i (hvalidT z hz)
  have hαT : α '' T ⊆ Uloc := (Set.image_mono hTclosed).trans hball
  obtain ⟨θ₁, endData⟩ :=
    one_slab_carries_the_actual_four_columns_and_all_physical_frame_actions S hG hνreal e
      (c e) (hc e)
  have hθm := endData.1
  have hθ₁ := endData.2.1
  have hcharts := endData.2.2.2.2.2
  clear endData
  have hθEq : ∀ p ∈ U e, θ₁ p = θ e p := by
    intro p hp
    let v : ↥(U e) := ⟨p,hp⟩
    change θ₁ v.val = θ e v.val
    obtain ⟨y, hy⟩ := (c e).surjective v
    rw [← hy]
    exact (hθ₁ y).trans (hθ e y).symm
  have slab :=
    hcharts i R haxis hR hdcont hdstrict hWbase (x ∘ m) (F ∘ m) sgn g B D₀ hfull
      L Pscale t ht ht₁ hscale T Metric.isOpen_ball hT0 hG0 hGs (fun z hz => (hpos z hz).1)
      q₀ q hq₀ hqq hq hqmap hvalidT₀ haxisDomain ℓ
      (fun z hz p hp =>
        let h := hphysical p (habove z (hTclosed hz) p hp)
        ⟨h.1, h.2.1⟩)
      hFlat hrow hαT (fun z hz p hp => ⟨e,(hphysical p (habove z (hTclosed hz) p hp)).2.2.2⟩)
      ρ₀ ψ₀ hρ₀ hψ₀ F₀ (fun n => ae_mono (Measure.restrict_mono hTQ le_rfl) (hF₀ n).2)
      (A ∘ m) (fun n => hA (m n))
  obtain ⟨Ccost, exCost⟩ := slab
  have hCcost := exCost.1
  have slabData := exCost.2
  clear exCost
  obtain ⟨r₁, exRadius⟩ := slabData
  have hr₁ := exRadius.1
  have hrT := exRadius.2.1
  have splitData := exRadius.2.2.2
  clear exRadius
  obtain ⟨split, exSplit⟩ := splitData
  have hv₁ := exSplit.2.1
  have hw := exSplit.2.2.1
  have hvw := exSplit.2.2.2.1
  have hwu := exSplit.2.2.2.2.1
  have hμv := exSplit.2.2.2.2.2.1
  have hμw := exSplit.2.2.2.2.2.2.1
  have domainData := exSplit.2.2.2.2.2.2.2
  clear exSplit
  have hD := domainData.1
  have hlift := domainData.2.1
  have hqu := domainData.2.2.2.2.1
  have htime := domainData.2.2.2.2.2.1
  have matrixData := domainData.2.2.2.2.2.2
  clear domainData
  obtain ⟨M, exMatrix⟩ := matrixData
  have hM := exMatrix.1
  have hnormM := exMatrix.2.1
  have hmW := exMatrix.2.2.2.1
  have hWsub := exMatrix.2.2.2.2.1
  have hinj := exMatrix.2.2.2.2.2.1
  have hmap := exMatrix.2.2.2.2.2.2.1
  have measureData := exMatrix.2.2.2.2.2.2.2
  clear exMatrix
  have hpm := measureData.1
  have hpc := measureData.2.1
  have hpt := measureData.2.2.1
  have hmeasure := measureData.2.2.2.1
  have hmeas := measureData.2.2.2.2.1
  have derivativeData := measureData.2.2.2.2.2
  clear measureData
  have hχ := derivativeData.1
  have hfib := derivativeData.2.1
  have hder := derivativeData.2.2.1
  have hmetric := derivativeData.2.2.2.1
  have hj := derivativeData.2.2.2.2.1
  have frameData := derivativeData.2.2.2.2.2
  clear derivativeData
  obtain ⟨Bc, frame, C₀, exFrame⟩ := frameData
  have hBc := exFrame.1
  have hflatB := exFrame.2.1
  have hframe := exFrame.2.2.1
  have hact := exFrame.2.2.2.1
  have hMult := exFrame.2.2.2.2.1
  have hdf := exFrame.2.2.2.2.2.1
  have hAction := exFrame.2.2.2.2.2.2.1
  have hSlot := exFrame.2.2.2.2.2.2.2
  clear exFrame
  let Wbase : Set P := Sum.elim
    (fun a : P => (χ a).source ∩ ((χ a) ⁻¹' Uloc))
    (fun s => {p : P | p.val ∈ (C s).chart.chart.target ∧
      dist ((C s).chart.chart.symm p.val) (ctr i) < R}) i
  let D := Sum.elim (fun a : P => (χ a).target)
    (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
  let d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
    (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)) i
  let Zaxis := {z : Model 4 | (WithLp.ofLp (split z)).2 = 0}
  let U₁ := Metric.ball (0 : Model 4) r₁
  let W₁ := U₁ ∩ α ⁻¹' D
  let W' := Wbase ∩ (U e ∩ θ₁ ⁻¹' (Icc ((ℓ : ℝ) - 1) ((ℓ : ℝ) + 2) ×ˢ univ))
  let Q₁ := q ∘ α
  let Q₀ := q₀ ∘ α
  let π₀ := θ₁ ∘ Q₁
  let χloc := fun z => ((π₀ z).1, σ e (π₀ z).2)
  let _ : Fintype Γ := hfin
  let O := fun δ : Γ => δ.val.1.toHomeomorph
  let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
  let dens := fun z => D₁ z / D₁ 0
  have hU₁0 : (0 : Model 4) ∈ U₁ := Metric.mem_ball_self hr₁
  have hUT : U₁ ⊆ T := Metric.ball_subset_closedBall.trans hrT
  have hWT : W₁ ⊆ T := hwu.trans hUT
  have hWloc : α '' W₁ ⊆ Uloc := (Set.image_mono hWT).trans hαT
  obtain ⟨hκ, hκmul, _⟩ :=
    hκtest ∅ (Set.empty_subset _) χloc (fun _ hx => False.elim hx)
  obtain ⟨wloc, Rloc, hready⟩ :=
    every_admissible_sample_of_one_table_has_both_fixed_strip_tests
      S e ψ₀ (Good e) (htest e) aBase N A b' E₀ (err e) (vrow e) J₀ (raw e)
      (hgood e) (hv e) (fun n p => henc e (aBase,n) p) ℓ (m ∘ τ)
      hℓ (fun n => hm (τ n)) (fun n => hN (τ n)) W' q θ₁ Γ (ctr i) Pscale D U₁
      Zaxis O t (by rintro _ ⟨p,hp,rfl⟩; exact hp.2.2)
      hμv W₁ hvw hwu hw ht hD hmap hinj hactO hOD horbit Wbase Uloc d
      hmW hWsub hq hθm hmeas hdmeas hdpos hqmap hWloc hv₁ hmp hOU hD₁zero hDae
      (fun δ => (hDδ δ).continuousOn.mono hWT)
      Ccost hCcost hpm hmeasure frame (fun k j z => M z k j)
      hframe.continuousOn hM hnormM hχ hj Aq Bc C₀ hact hMult hdf
      (fun n j => (hcont n j).1.mono hWT)
      (fun j => (hBc j).1.continuousOn.mono hWT)
      (fun n => hSlot (τ n)) G₁ hmetric (fun z hz => (hpos z (hWT hz)).1)
      (hGs.continuousOn.mono hWT) hκ hκmul hfib hder hpc hpt
  have hsign : |ε e| = 1 := (hε e).elim
    (fun h => (congrArg abs h).trans abs_one)
    (fun h => (congrArg abs h).trans ((abs_neg (1 : ℝ)).trans abs_one))
  have hsize : ∀ n, ∀ z ∈ W₁,
      1 / 2 ≤ ‖g' e (aBase, m (τ n)) (J₀.symm (χloc z))‖ ∧
      ‖g' e (aBase, m (τ n)) (J₀.symm (χloc z))‖ ≤ 2 := by
    intro n z hz
    obtain ⟨k, hk, hkN, hlow, hhigh⟩ :=
      actual_unit_within_the_three_bands aBase ℓ (N (m (τ n))) hℓ (hN (τ n))
        (π₀ z).1 (hpt hz).1
    exact hnorm e (m (τ n)) (hm (τ n)) k hk hkN (π₀ z).1 hlow hhigh (π₀ z).2
  have physical :=
    both_strip_readings_act_on_every_original_physical_frame
      split U₁ T Metric.isOpen_ball hU₁0 hUT hTB (r/4) hr4 hbox εloc hεloc
      G₁ dens Bc hGs (fun z hz => (hpos z hz).1) hDens hDensPos
      (fun j => (hBc j).1) (fun j z _ => (hBc j).2 z) hG0 hDens0 hflatB
      Cbar Aq Y hC0 hC hcont
      (fun n => ⟨(hY n).1, fun z hz => ⟨((hY n).2 z hz).1, fun j =>
        (((hY n).2 z hz).2.2 j).1⟩⟩)
      haq Rloc wloc hμv (fun n => (hready n).1) (fun n => (hready n).2.1)
      (fun n => (hready n).2.2.2.2)
      (16 * (2:ℝ) * Ccost.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E₀))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.sqrt_nonneg _)) (fun n => (hready n).2.2.2.1)
      ρ₀ ψ₀ hρ₀ hψ₀ hYfix (raw e) (g' e) (hglobal e)
      (ε e) (fun n => (aBase, m (τ n))) W₁ (J₀.symm ∘ χloc) frame hsign hw hwu hμw
      (fun z hz => ⟨(hj z hz J₀).1, (hj z hz J₀).2.1⟩)
      (fun u => (hact u).continuousOn) (fun n => (hready n).2.2.1) hsize
      S i α e Q₀ aBase ℓ hℓ
      (fun z hz p hp => ⟨(hlift z hz p hp).1, (hlift z hz p hp).2.2⟩)
      (fun z hz => ⟨hqu hz, htime z hz⟩) (fun z hz => (hAction z hz).2)
  obtain ⟨μ, Dloc, R₀, Y₀, d₀, exPhysical⟩ := physical
  have hμ := exPhysical.1
  have hopen := exPhysical.2.1
  have hzeroD := exPhysical.2.2.1
  have hsub := exPhysical.2.2.2.1
  have hstrong := exPhysical.2.2.2.2.1
  have hcoeff := exPhysical.2.2.2.2.2.1
  have heq := exPhysical.2.2.2.2.2.2.1
  have hphys := exPhysical.2.2.2.2.2.2.2.2
  clear exPhysical
  refine ⟨i, R, B, L, t, α, hbase, hrow, ht, hα, hball,
    τ ∘ μ, Dloc, F₀ ∘ τ ∘ μ, R₀, Y₀, d₀, hτ.comp hμ, hopen, hzeroD,
    hsub.trans (hUT.trans hTB₂), fun n => hF₀ (τ (μ n)), hstrong, hcoeff, ?_, ?_⟩
  · intro n z hz k
    exact (heq n z hz k).trans <| congrArg (fun v => Y₀ n z * v) (hAqRead (μ n) k z)
  · intro n z hz p hp
    have readAt := hphys n z hz p hp
    have hmU := readAt.1
    have hheight := readAt.2.1
    have hQ : Q₁ z = p := (hlift z (hsub hz) p hp).2.1
    have hval : w e (m ((τ ∘ μ) n)) p =
        ε e • g' e (aBase, m (τ (μ n))) (J₀.symm (χloc z)) := by
      change ε e • g' e (aBase,m (τ (μ n))) (enc e (θ e p)) =
        ε e • g' e (aBase,m (τ (μ n))) (enc e (θ₁ (Q₁ z)))
      rw [hQ, hθEq p hmU]
    refine ⟨e, hmU, hheight, ?_⟩
    rw [hval]
    exact readAt.2.2.2.2.2

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    S.GeometryConditions → S.BoundaryIsFlat → 1 < ν → S.order = 4 →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        ActualFlatNormalConvention S → ActualSourceFrameReads S →
      let TF := ASDClosedGraph.TwoForm E
      ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further BN body →
      ∀ (P₁ : CobordismPerturbations.Data Knot) (Vout : ∀ e, SmoothGradientOutput ν (P₁.family e)),
        P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
      ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
        let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
        let Zero := fun x : S.Configuration =>
          ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
            actualFullZeroTrace S P₁.family Vout path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (x i)) →
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    ∀ A : ℕ → H, (∀ n, Phys (x n) (A n)) →
    let U := fun e => nativeEndRegion G e
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ (ε : Bool → ℝ) (g' : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (J₀ : Model 4 ≃L[ℝ] (ℝ × Model 3)),
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (aBase : ℕ) (N : ℕ → ℕ) (b' : ℕ → ℝ), 3 ≤ aBase →
    ∀ (vrow : ∀ e : Bool, ℕ × ℕ → ℝ × EndBase Knot e → Quaternion ℝ × F₄),
    let m := fun (a n : ℕ) (e : Bool) =>
      ((volume : Measure ℝ).restrict (Icc (a : ℝ) (b' n))).prod (endBaseVolume Knot ν e)
    (∀ (e : Bool) (n : ℕ), aBase ≤ n →
      MemLp (fun p => (vrow e (aBase, n) p).2) 2 (m aBase n e) ∧
      (∫ p, (1 + p.1 - (aBase : ℝ)) * ‖(vrow e (aBase, n) p).2‖ ^ 2 ∂m aBase n e) ≤ 25 * E₀) →
    (∀ e, ε e = 1 ∨ ε e = -1) →
    ∀ (raw : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (Good : ∀ e : Bool, H → ℝ → ℝ → ℝ → (ℝ × EndBase Knot e → Quaternion ℝ × F₄) → Prop)
      (err : Bool → ℕ × ℕ → ℝ),
    let enc := fun e (p : ℝ × EndBase Knot e) => J₀.symm (p.1, σ e p.2)
    (∀ e, universalMovingTest S e ψ₀ (Good e)) →
    (∀ e n p, raw e n (enc e p) = (vrow e n p).1) →
            (∀ e, ∀ n : ℕ × ℕ,
                  ∀ (V : Set (Model 4)) (χ : (Model 4) → (Model 4)) (A : (Model 4) → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                    (F Y : (Model 4) → Quaternion ℝ), IsOpen V →
                    (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
                    (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
                    ContinuousOn F V → ContinuousOn Y V →
                    (∀ z ∈ V, ‖Y z‖ = 1) →
                    (∀ᵐ z ∂volume.restrict V,
                      F z = A z (raw e n (χ z)) * (Y z)⁻¹) →
                    ContinuousOn (g' e n ∘ χ) V ∧
                    ContinuousOn (g' e n) (χ '' V) ∧
                    (g' e n =ᵐ[volume.restrict (χ '' V)] raw e n) ∧
                    ∀ z ∈ V,
                      A z (g' e n (χ z)) = F z * Y z ∧
                      ‖g' e n (χ z)‖ = ‖F z‖ ∧
                      (F z ≠ 0 →
                        (‖F z‖⁻¹ • F z) * Y z =
                          ‖A z (g' e n (χ z))‖⁻¹ • A z (g' e n (χ z)))) →
            (∀ e, ∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N m →
              (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
              Good e (A m) (aBase : ℝ) (b' m) (err e (aBase, m)) (vrow e (aBase, m))) →
            (∀ e, ∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
              ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : EndBase Knot e,
                1 / 2 ≤ ‖g' e (aBase, n) (enc e (t, y))‖ ∧ ‖g' e (aBase, n) (enc e (t, y))‖ ≤ 2) →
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
    let e₄ := S4StereographicMetric.basis
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let w := fun (e : Bool) (n : ℕ) (p : P) => ε e • g' e (aBase, n) (enc e (θ e p))
    ∀ (ℓ : ℕ) (p₀ : Completion.Ambient disk), aBase + 2 ≤ ℓ →
      actualCompletedHeight disk p₀ ∈ Ioo ((ℓ : ℝ) - 1) (ℓ + 2) →
    ∀ m : ℕ → ℕ, (∀ n, aBase ≤ m n) → (∀ n, ℓ + 4 ≤ N (m n)) →
      ∃ (i : I) (R : ℝ) (B : ℕ → Fin 4 → Model 4 → V)
        (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
        base i = p₀ ∧ SameOriginalChartRows S (x ∘ m) i R B ∧
        0 < t ∧ (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
        α '' ClosedBall ⊆ Metric.ball (ctr i) R ∧
        ∃ (κ : ℕ → ℕ) (D : Set (Model 4)) (g : ℕ → Fin 4 → Model 4 → V)
          (R₀ Y : ℕ → Model 4 → Matrix2) (d : Fin 4 → ℕ → Model 4 → Matrix2),
          StrictMono κ ∧ IsOpen D ∧ 0 ∈ D ∧ D ⊆ B₂ ∧
          (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
            ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
             g n k z = t • ∑ l : Fin 4, (L (e₄ k)).ofLp l • B (κ n) l (α z)) ∧
          (∀ n, ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => R₀ n) ∧ StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ D, ∀ k, StrongReadAt 3 z (d k)) ∧
          (∀ n, ∀ z ∈ D, ∀ k, fderiv ℝ (Y n) z (e₄ k) + d k n z * Y n z =
            Y n z * matrixRead (g n k z)) ∧
          ∀ n, ∀ z ∈ D, ∀ p : P, proj i (α z) = p.val →
            ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ actualCompletedHeight disk p.val ∧
              0 < ‖w e (m (κ n)) p‖ ∧
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ v,
                ASDReference.endCoefficient E e p (F.symm (op (R₀ n z) (F v))) =
                  op (ρ₀ (w e (m (κ n)) p)) (ASDReference.endCoefficient E e p v) ∧
                ASDReference.endCoefficient E e p (F.symm (op (Y n z) (F v))) =
                  op (ρ₀ (‖w e (m (κ n)) p‖⁻¹ • w e (m (κ n)) p))
                    (ASDReference.endCoefficient E e p v) := every_real_table_sample_on_a_fixed_band_has_both_strong_center_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryRealTableSampleOnAFixedBandHasBothStrongCenterReadings
