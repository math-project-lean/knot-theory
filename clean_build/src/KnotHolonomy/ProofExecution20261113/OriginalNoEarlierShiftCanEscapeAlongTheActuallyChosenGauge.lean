import KnotHolonomy.ProofExecution20261113.OriginalTheFirstPhysicalCostTestFitsAnyGivenAlignmentWindow
import KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceOfTheShiftHasItsOwnActualCentralChart
import KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingCenterInTheClosedStripIsAlreadyASampledChartCenter

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDLinearizationToNativeFredholm
  (actualCompletedHeight actualCompletedHeight_continuous actualCompletedHeight_openEnd)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option synthInstance.maxSize 8100
set_option synthInstance.maxHeartbeats 5000000
set_option linter.style.haveILetI false
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotComplement
open scoped Classical EuclideanSpace
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDLinearizationToNativeFredholm
open OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
open OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxHeartbeats 1510000000
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff)
open private universalMovingTest from
  KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest
local notation "E4" => OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalNoEarlierShiftCanEscapeAlongTheActuallyChosenGauge

universe u

private def modelRead : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 where
  toFun := ASDAdjoint.modelMatrix
  map_add' x y := by
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]
  map_smul' s x := by
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]

private theorem endRegion_height {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) :
    nativeEndRegion G e ⊆ {p : ASDGeometry.Complement G |
      p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
      1 < actualCompletedHeight disk p.val} := by
  intro p hp
  obtain ⟨z, htime, hz⟩ := hp
  have hval : actualCompletedHeight disk p.val = z.2.val :=
    (congrArg (actualCompletedHeight disk) hz).symm.trans
      (actualCompletedHeight_openEnd disk e z)
  exact ⟨⟨z, hz⟩, lt_of_lt_of_eq (show 1 < z.2.val from htime) hval.symm⟩

theorem no_earlier_shift_can_escape_along_the_actually_chosen_gauge :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μP := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μP S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μP)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μP] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μP, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ N : ℕ → ℕ, (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ),
        (∀ n, 5 ≤ t₀ n ∧ t₀ n < N (d n) - (d n + 1) - 3 ∧ t₀ n + 4 ≤ N (d n)) →
      1 < ν → ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
        ActualUncutEndRead S e c →
        let jEnd := fun x : NativeEndCylinder K e => (c x).val
        let dEnd := endTimeProduct K e
        let Uend := nativeEndRegion S.completion e
        ∀ x₀ ∈ Set.range (Emap e), actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 →
        let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
          let Y := EndBase K e
          let F := ℝ × Model 3
          let st := fun y : Y =>
            stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
          let Eframe : Fin 4 → Y → F :=
            Fin.cons (fun _ => (1, 0)) (fun k y =>
              (0, mfderiv (𝓡 3) (𝓡 3) st y
                (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
          ∀ aBase : ℕ, (∀ n, aBase + 2 ≤ t₀ n) →
          ∀ σ : ℕ → ℝ,
          ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
          let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
            actualCompletedHeight disk p.val < 129 / 32}
          ∀ (Zcost Ycost : ℕ → H),
            let Cend := S.boundary e
            let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
            let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
              Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
                (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
            let toQ := φ.comp SU2HilbertTrace.toMatrix
            let pos (t : ℝ) : Completion.PositiveTime :=
              ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
            let row (T : ASDAdjoint.CovariantTensor S.bundle 1) (p : ℝ × Y) :=
              actualEndRankOneCoefficients S.bundle e (ν : ℝ) 1 T (p.2, pos p.1)
            let Xend (T : ASDAdjoint.CovariantTensor S.bundle 1) (p : ℝ × Y) :
                PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
              WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
            let B' := fun k p => toQ (b₀ k p)
            let A' := fun (A : ASDAdjoint.CovariantTensor S.bundle 1) k p => B' k p + Xend A p k
            (∀ n : ℕ, ∀ F : P → P,
              (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (F (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ p ∈ band, Ycost n p =
                σ n • originalActualAdjointTensorPullback S.bundle S.adjoint e F (Zcost n) p) →
            ∀ (J₀ : E4 ≃L[ℝ] F)
              (g' : ℕ × ℕ → E4 → Quaternion ℝ) (ε₀ : ℝ),
            let cutoff := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
            let qOrig := fun (m : ℕ) (t : ℝ) =>
              (∑ k ∈ Finset.range (m + 1), cutoff (t - (((N m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
                ((m + 1 : ℕ) : ℝ)
            let enc := fun p : ℝ × Y => J₀.symm (p.1, st p.2)
            let g₁ := fun n => g' (aBase, d n)
            let Q₁ := fun n => qOrig (d n)
            let V₁ := fun n (p : F) =>
              (1 - Q₁ n p.1) • (ε₀ • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
            let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
            (∀ θ : P → ℝ × EndBase K e, (∀ z, θ (jEnd z) = dEnd z) →
            ∀ n, ∀ᵐ u ∂S.measure, u ∈ band →
              let πend := ((θ u).1 + s n, (θ u).2)
              let p := (πend.1, st πend.2)
              DifferentiableAt ℝ (G₁ n) p ∧
              (∀ k, fderiv ℝ (G₁ n) p (Eframe k πend.2) + B' k πend * G₁ n p -
                G₁ n p * A' (A (d n)) k πend + Xend (Zcost n) πend k * G₁ n p = 0)) →
            ∀ Good : H → ℝ → ℝ → ℝ →
              (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
            universalMovingTest S e φ Good →
            ∀ (b' : ℕ → ℝ) (err : ℕ × ℕ → ℝ)
              (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
            (∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N m →
              (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
              Good (A m) (aBase : ℝ) (b' m) (err (aBase, m)) (vrow (aBase, m))) →
            S.order = 4 →
            ∀ y' : ℕ → S.Configuration, (∀ n, Phys (y' n) (Ycost n)) →
            ∀ Φ κ : ℕ → ℕ, StrictMono Φ → StrictMono κ → (∀ i, aBase ≤ Φ i) →
            d = Φ ∘ κ →
            let Dend := fun n : ℕ =>
              let m₀ := ((volume : Measure ℝ).restrict (Icc (aBase : ℝ) (b' (d n)))).prod (endBaseVolume K ν e)
              ∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(vrow (aBase, d n) p).2‖ ^ 2 ∂m₀
            Tendsto Dend atTop (𝓝 0) →
            Tendsto (fun n => (σ n)^2 * Dend n) atTop (𝓝 0) →
            (ε₀ = 1 ∨ ε₀ = -1) →
            ∀ raw : ℕ × ℕ → E4 → ℍᵣ,
            (∀ n p, raw n (enc p) = (vrow n p).1) →
            (∀ n : ℕ × ℕ,
                  ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                    (F Y : E4 → Quaternion ℝ), IsOpen V →
                    (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
                    (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
                    ContinuousOn F V → ContinuousOn Y V →
                    (∀ z ∈ V, ‖Y z‖ = 1) →
                    (∀ᵐ z ∂volume.restrict V,
                      F z = A z (raw n (χ z)) * (Y z)⁻¹) →
                    ContinuousOn (g' n ∘ χ) V ∧
                    ContinuousOn (g' n) (χ '' V) ∧
                    (g' n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
                    ∀ z ∈ V,
                      A z (g' n (χ z)) = F z * Y z ∧
                      ‖g' n (χ z)‖ = ‖F z‖ ∧
                      (F z ≠ 0 →
                        (‖F z‖⁻¹ • F z) * Y z =
                          ‖A z (g' n (χ z))‖⁻¹ • A z (g' n (χ z)))) →
            (∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
              ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Y,
                1 / 2 ≤ ‖g' (aBase, n) (enc (t, y))‖ ∧ ‖g' (aBase, n) (enc (t, y))‖ ≤ 2) →
            (∀ i,
              let Q := qOrig (Φ i)
              let H := fun t y => (1 - Q t) • (ε₀ • g' (aBase, Φ i) (enc (t, y))) + Q t • (1 : ℍᵣ)
              let p := fun t y => ‖H t y‖⁻¹ • H t y
              ContDiff ℝ ∞ Q ∧
              (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Y,
                5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
            (∀ ρ : ℕ → ℕ, StrictMono ρ →
                ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
                  ¬ (∀ j : Fin (S.order - 1 + 1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
                    N ≤ m → N ≤ n →
                    eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                      2 (S.measure.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μP k H Phys Emap
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro TF plus hν hG hNormal hFlat hFrames hMeasured hk
    a R v Cbound hSource hPlus Z value further BN body htable
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    A hA N hN e d t₀ ht hν₁ c hc jEnd dEnd Uend
    x₀ hx hheight s
    Y F st Eframe aBase hbase σ ρ₀ φ hρ₀ hφ band Zcost Ycost
    Cend v₀ b₀ toQ pos row Xend B' A' hcost J₀ g' ε₀ cutoff qOrig enc g₁ Q₁ V₁ G₁
    hmove Good htest b' err vrow hgood horder y' hy' Φ κ hΦ hκ haΦ hidxEq
    Dend hDend hscaled hε₀ raw henc hglobal hnorm hsafe hbad
  obtain ⟨θ, _, hθ, _, _, samples⟩ :=
    OriginalTheFirstPhysicalCostTestFitsAnyGivenAlignmentWindow.the_first_physical_cost_test_fits_any_given_alignment_window
      S hG hFlat hν₁ e c hc
  obtain ⟨_, sample⟩ :=
    OriginalTheActualEscapingCenterInTheClosedStripIsAlreadyASampledChartCenter.the_actual_escaping_center_in_the_closed_strip_is_already_a_sampled_chart_center
      S hG hν₁ e
  obtain ⟨p, hp, hF, _, _, _, _⟩ := sample x₀ hx hheight
  obtain ⟨_, _, windows⟩ := samples p hp
  obtain ⟨f, y, B, hshift, F', i, hi, haxis,
      R₀, sgn, g, Araw, D₀, L, t, α, r, τ, hτ, hraw, hrows,
      hR, hvalid, _, htpos, ht₁, _, hα, _, hball, hmid, hdeck,
      hId, hr, hr₁, hsm, hpos, ⟨ε, hε, jets, hjets⟩, F₀, hcont, hF₀, halign⟩ :=
    OriginalOneSubsequenceOfTheShiftHasItsOwnActualCentralChart.one_subsequence_of_the_shift_has_its_own_actual_central_chart
      S hν hG hNormal hFlat hFrames hMeasured hk
      a R v Cbound hSource hPlus Z value further BN body htable
      P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero
      A hA e d t₀ (fun n => (ht n).1) x₀ hx hheight
  let T' := Metric.ball (0 : E4) (r / 4)
  have hzero : (0 : E4) ∈ T' := Metric.mem_ball_self (by positivity)
  have hsmall : T' ⊆ Metric.closedBall (0 : E4) (1 / 4) := by
    intro z hz
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith only [hr₁]))
  have hread : Continuous ASDAdjoint.modelMatrix := modelRead.continuous_of_finiteDimensional
  have hAq : ∀ n j, ContinuousOn (fun z => φ (ASDAdjoint.modelMatrix (F₀ n j z))) T' :=
    fun n j => (φ.continuous.comp hread).comp_continuousOn ((hcont n j).mono hsmall)
  have hU := endRegion_height G e
  let shift : ℕ → P → P := fun n => f (τ n)
  have hf : ∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (shift n) Uend :=
    fun n => (hshift (τ n)).2.1.mono hU
  have hpull : ∀ n, ∀ p ∈ band, B (τ n) p =
      originalActualAdjointTensorPullback E J e (shift n) (A (d (τ n))) p := by
    intro n p hp
    exact (hshift (τ n)).2.2.2.2 p ⟨hU hp.1, hp.2⟩
  have hd : d ∘ τ = Φ ∘ (κ ∘ τ) := by
    exact congrArg (fun δ : ℕ → ℕ => δ ∘ τ) hidxEq
  have had : ∀ n, aBase ≤ d (τ n) := by
    intro n
    rw [hidxEq]
    exact haΦ (κ (τ n))
  refine windows i (hi.trans hF.symm) L t R₀ α haxis hR hvalid htpos hα hball hdeck hmid
    T' Metric.isOpen_ball hzero ht₁ (y ∘ τ) (F' ∘ τ) sgn g (Araw ∘ τ) (D₀ ∘ τ)
    hraw hId hsm hpos hrows (t₀ ∘ τ) (fun n => le_trans (by decide : 3 ≤ 5) (ht (τ n)).1)
    N (d ∘ τ) aBase (fun n => ⟨hbase (τ n), (ht (τ n)).2.2⟩)
    shift hf (fun n => (hshift (τ n)).2.2.1) ρ₀ φ hρ₀ hφ F₀ hF₀
    (B ∘ τ) (fun n => A (d (τ n))) (fun n => (hshift (τ n)).2.2.2.1) hpull hAq
    (Zcost ∘ τ) (Ycost ∘ τ) (σ ∘ τ)
    (fun n => hcost (τ n) (shift n) (hshift (τ n)).2.2.1)
    J₀ g' qOrig ε₀ (fun n => hmove θ hθ (τ n)) Good htest A b' err vrow
    (fun _ => rfl) had hgood horder (y' ∘ τ) (fun n => hy' (τ n))
    ε hε ⟨jets, hjets⟩ Φ (κ ∘ τ) hΦ (hκ.comp hτ) haΦ hN hd
    (hDend.comp hτ.tendsto_atTop) (hscaled.comp hτ.tendsto_atTop)
    hε₀ rfl raw henc hglobal hnorm hsafe (fun n => (ht (τ n)).2.1) (halign φ hφ) ?_
  intro ρ hρ Z' hZ
  exact hbad (τ ∘ ρ) (hτ.comp hρ) Z' (hi ▸ hZ)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μP := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μP S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μP)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μP] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μP, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ N : ℕ → ℕ, (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ),
        (∀ n, 5 ≤ t₀ n ∧ t₀ n < N (d n) - (d n + 1) - 3 ∧ t₀ n + 4 ≤ N (d n)) →
      1 < ν → ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
        ActualUncutEndRead S e c →
        let jEnd := fun x : NativeEndCylinder K e => (c x).val
        let dEnd := endTimeProduct K e
        let Uend := nativeEndRegion S.completion e
        ∀ x₀ ∈ Set.range (Emap e), actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 →
        let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
          let Y := EndBase K e
          let F := ℝ × Model 3
          let st := fun y : Y =>
            stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
          let Eframe : Fin 4 → Y → F :=
            Fin.cons (fun _ => (1, 0)) (fun k y =>
              (0, mfderiv (𝓡 3) (𝓡 3) st y
                (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
          ∀ aBase : ℕ, (∀ n, aBase + 2 ≤ t₀ n) →
          ∀ σ : ℕ → ℝ,
          ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
          let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
            actualCompletedHeight disk p.val < 129 / 32}
          ∀ (Zcost Ycost : ℕ → H),
            let Cend := S.boundary e
            let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
            let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
              Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
                (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
            let toQ := φ.comp SU2HilbertTrace.toMatrix
            let pos (t : ℝ) : Completion.PositiveTime :=
              ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
            let row (T : ASDAdjoint.CovariantTensor S.bundle 1) (p : ℝ × Y) :=
              actualEndRankOneCoefficients S.bundle e (ν : ℝ) 1 T (p.2, pos p.1)
            let Xend (T : ASDAdjoint.CovariantTensor S.bundle 1) (p : ℝ × Y) :
                PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
              WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
            let B' := fun k p => toQ (b₀ k p)
            let A' := fun (A : ASDAdjoint.CovariantTensor S.bundle 1) k p => B' k p + Xend A p k
            (∀ n : ℕ, ∀ F : P → P,
              (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (F (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ p ∈ band, Ycost n p =
                σ n • originalActualAdjointTensorPullback S.bundle S.adjoint e F (Zcost n) p) →
            ∀ (J₀ : E4 ≃L[ℝ] F)
              (g' : ℕ × ℕ → E4 → Quaternion ℝ) (ε₀ : ℝ),
            let cutoff := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
            let qOrig := fun (m : ℕ) (t : ℝ) =>
              (∑ k ∈ Finset.range (m + 1), cutoff (t - (((N m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
                ((m + 1 : ℕ) : ℝ)
            let enc := fun p : ℝ × Y => J₀.symm (p.1, st p.2)
            let g₁ := fun n => g' (aBase, d n)
            let Q₁ := fun n => qOrig (d n)
            let V₁ := fun n (p : F) =>
              (1 - Q₁ n p.1) • (ε₀ • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
            let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
            (∀ θ : P → ℝ × EndBase K e, (∀ z, θ (jEnd z) = dEnd z) →
            ∀ n, ∀ᵐ u ∂S.measure, u ∈ band →
              let πend := ((θ u).1 + s n, (θ u).2)
              let p := (πend.1, st πend.2)
              DifferentiableAt ℝ (G₁ n) p ∧
              (∀ k, fderiv ℝ (G₁ n) p (Eframe k πend.2) + B' k πend * G₁ n p -
                G₁ n p * A' (A (d n)) k πend + Xend (Zcost n) πend k * G₁ n p = 0)) →
            ∀ Good : H → ℝ → ℝ → ℝ →
              (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
            universalMovingTest S e φ Good →
            ∀ (b' : ℕ → ℝ) (err : ℕ × ℕ → ℝ)
              (vrow : ℕ × ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
            (∀ m ≥ aBase, ∀ j : ℕ, aBase + 2 ≤ j → j + 4 ≤ N m →
              (aBase : ℝ) ≤ (j : ℝ) - 1 ∧ (j : ℝ) + 2 ≤ b' m ∧
              Good (A m) (aBase : ℝ) (b' m) (err (aBase, m)) (vrow (aBase, m))) →
            S.order = 4 →
            ∀ y' : ℕ → S.Configuration, (∀ n, Phys (y' n) (Ycost n)) →
            ∀ Φ κ : ℕ → ℕ, StrictMono Φ → StrictMono κ → (∀ i, aBase ≤ Φ i) →
            d = Φ ∘ κ →
            let Dend := fun n : ℕ =>
              let m₀ := ((volume : Measure ℝ).restrict (Icc (aBase : ℝ) (b' (d n)))).prod (endBaseVolume K ν e)
              ∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(vrow (aBase, d n) p).2‖ ^ 2 ∂m₀
            Tendsto Dend atTop (𝓝 0) →
            Tendsto (fun n => (σ n)^2 * Dend n) atTop (𝓝 0) →
            (ε₀ = 1 ∨ ε₀ = -1) →
            ∀ raw : ℕ × ℕ → E4 → ℍᵣ,
            (∀ n p, raw n (enc p) = (vrow n p).1) →
            (∀ n : ℕ × ℕ,
                  ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                    (F Y : E4 → Quaternion ℝ), IsOpen V →
                    (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
                    (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
                    ContinuousOn F V → ContinuousOn Y V →
                    (∀ z ∈ V, ‖Y z‖ = 1) →
                    (∀ᵐ z ∂volume.restrict V,
                      F z = A z (raw n (χ z)) * (Y z)⁻¹) →
                    ContinuousOn (g' n ∘ χ) V ∧
                    ContinuousOn (g' n) (χ '' V) ∧
                    (g' n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
                    ∀ z ∈ V,
                      A z (g' n (χ z)) = F z * Y z ∧
                      ‖g' n (χ z)‖ = ‖F z‖ ∧
                      (F z ≠ 0 →
                        (‖F z‖⁻¹ • F z) * Y z =
                          ‖A z (g' n (χ z))‖⁻¹ • A z (g' n (χ z)))) →
            (∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
              ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Y,
                1 / 2 ≤ ‖g' (aBase, n) (enc (t, y))‖ ∧ ‖g' (aBase, n) (enc (t, y))‖ ≤ 2) →
            (∀ i,
              let Q := qOrig (Φ i)
              let H := fun t y => (1 - Q t) • (ε₀ • g' (aBase, Φ i) (enc (t, y))) + Q t • (1 : ℍᵣ)
              let p := fun t y => ‖H t y‖⁻¹ • H t y
              ContDiff ℝ ∞ Q ∧
              (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Y,
                5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
            (∀ ρ : ℕ → ℕ, StrictMono ρ →
                ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
                  ¬ (∀ j : Fin (S.order - 1 + 1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
                    N ≤ m → N ≤ n →
                    eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                      2 (S.measure.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := no_earlier_shift_can_escape_along_the_actually_chosen_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNoEarlierShiftCanEscapeAlongTheActuallyChosenGauge
