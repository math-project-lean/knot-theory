import KnotHolonomy.ProofExecution20261113.OriginalNoEscapeRemainsAfterReadingTheVerySameChosenWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheLastShiftPaysForTheFullPhysicalJetAtTheEscapeCenter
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
open scoped Classical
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

namespace KnotHolonomy.ProofExecution20261113.OriginalNoNewCoverOrJetIsNeededAtTheActualLateEscapePoint

universe u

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

private theorem readOnWindow {P : Type u} [MeasurableSpace P] {m : Measure P}
    {W : Set E4} {Q : E4 → P} {band : Set P} {test : P → Prop}
    (hW : IsOpen W) (hq : Measure.QuasiMeasurePreserving Q (volume.restrict W) m)
    (hae : ∀ᵐ p ∂m, p ∈ band → test p) (hband : MapsTo Q W band) :
    ∀ᵐ z ∂volume.restrict W, test (Q z) := by
  filter_upwards [hq.ae hae, ae_restrict_mem hW.measurableSet] with z h hz
  exact h (hband hz)

theorem no_new_cover_or_jet_is_needed_at_the_actual_late_escape_point :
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
    let h := fun p : P => actualCompletedHeight disk p.val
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
      let F := fun (z : S.Configuration) (p : P) => ∑ i, ‖z.val i p‖ ^ 2
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ N : ℕ → ℕ, (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
        (∀ n, (∫ p in {p : P | ((N n - (n+1) - 4 : ℕ) : ℝ) ≤ h p},
          F (a n) p ∂μP) ≤ (1/4 : ℝ)^n) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
        (∀ n, N (d n) - (d n + 1) - 3 ≤ t₀ n ∧ t₀ n + 4 ≤ N (d n)) →
      1 < ν → ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
        ActualUncutEndRead S e c →
        let j := fun x : NativeEndCylinder K e => (c x).val
        let dEnd := endTimeProduct K e
        let Uend := nativeEndRegion S.completion e
        ∃ θ : P → ℝ × EndBase K e,
          Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
          IsOpen Uend ∧ ContinuousOn θ Uend ∧
        ∀ x₀ ∈ Set.range (Emap e), actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 →
        let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
        ∃ f : ℕ → P → P,
          (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) ∧
          (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
            ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
              (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                ASDGeometry.openEndMap (d := disk) e
                  (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) ∧
          let Y := EndBase K e
          let F := ℝ × Model 3
          let st := fun y : Y =>
            stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
          let Eframe : Fin 4 → Y → F :=
            Fin.cons (fun _ => (1, 0)) (fun k y =>
              (0, mfderiv (𝓡 3) (𝓡 3) st y
                (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
          ∀ aBase : ℕ, (∀ n, aBase ≤ d n) →
          let σ := fun n => (↑(d n + 1 : ℕ) : ℝ)
          ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
          let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
            actualCompletedHeight disk p.val < 129 / 32}
          ∀ (Zcost Ycost : ℕ → H) (c₁ : ℕ → ℝ),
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
            (∀ n, ∀ p ∈ band, Ycost n p =
              c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Zcost n) p) →
            ∀ (J₀ : E4 ≃L[ℝ] F)
              (g' : ℕ × ℕ → E4 → Quaternion ℝ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
            let enc := fun p : ℝ × Y => J₀.symm (p.1, st p.2)
            let g₁ := fun n => g' (aBase, d n)
            let Q₁ := fun n => qOrig (d n)
            let V₁ := fun n (p : F) =>
              (1 - Q₁ n p.1) • (ε₀ • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
            let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
            (∀ n, ∀ᵐ u ∂S.measure, u ∈ band →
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
            (ε₀ = 1 ∨ ε₀ = -1) → c₁ = σ →
            let cutoff := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
            qOrig = (fun (m : ℕ) (t : ℝ) =>
              (∑ k ∈ Finset.range (m + 1), cutoff (t - (((N m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
                ((m + 1 : ℕ) : ℝ)) →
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
  classical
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
  intro μP k H Phys h Emap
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
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero mass
    A hA N hN htail e d t₀ hd ht hν₁ c hc j dEnd Uend
  obtain ⟨θ, hm, hθ, hopen, hcont, samples⟩ :=
    OriginalNoEscapeRemainsAfterReadingTheVerySameChosenWindow.no_escape_remains_after_reading_the_very_same_chosen_window
      S hG hFlat hν₁ e c hc
  refine ⟨θ, hm, hθ, hopen, hcont, ?_⟩
  intro x₀ hx hheight s
  obtain ⟨_, sample⟩ :=
    OriginalTheActualEscapingCenterInTheClosedStripIsAlreadyASampledChartCenter.the_actual_escaping_center_in_the_closed_strip_is_already_a_sampled_chart_center
      S hG hν₁ e
  obtain ⟨p, hp, hF, _, _, _, _⟩ := sample x₀ hx hheight
  obtain ⟨_, _, windows⟩ := samples p hp
  obtain ⟨_, _, f, y, B, hshift, hlim, F', i, hi, haxis,
      R₀, sgn, g, Achart, D₀, L, t, α, hraw, hrows,
      hR, hvalid, _, htpos, ht₁, _, hα, _, hball, hmid, hdeck,
      ⟨ε, hε, jets, hjets⟩, hId, _, _, F₀, _, hF₀, hread⟩ :=
    OriginalTheLastShiftPaysForTheFullPhysicalJetAtTheEscapeCenter.the_last_shift_pays_for_the_full_physical_jet_at_the_escape_center
      S hν hG hNormal hFlat hFrames hMeasured hk
      a R v Cbound hSource hPlus Z value further BN body htable
      P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero
      A hA N hN htail e d t₀ hd ht x₀ hx hheight
  obtain ⟨O, _, _, _, hsmall, _, _, chooseScale⟩ :=
    windows i (hi.trans hF.symm) L t R₀ α haxis hR hvalid htpos hα hball hdeck hmid
  have hU := endRegion_height G e
  let shift : ℕ → P → P := fun n => f n
  have hf : ∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (shift n) Uend :=
    fun n => (hshift n).2.1.mono hU
  refine ⟨shift, hf, fun n => (hshift n).2.2.1, ?_⟩
  intro Y F st Eframe aBase hbase σ ρ₀ φ hρ₀ hφ band Zcost Ycost c₁
    Cend v₀ b₀ toQ pos row Xend B' A' hcost J₀ g' qOrig ε₀ enc g₁ Q₁ V₁ G₁
    hmove Good htest b' err vrow hgood horder y' hy' Φ κ hΦ hκ haΦ hidxEq
    Dend hDend hscaled hε₀ hc₁ cutoff hformula raw henc hglobal hnorm hsafe hbad
  obtain ⟨hsm, hpos, hAq⟩ := hread (Quaternion ℝ) φ O hsmall
  obtain ⟨_, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _,
      _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hw, _, _,
      _, _, _, _, _, _, _, _, _, hslabs, tables⟩ :=
    chooseScale ht₁ y F' sgn g Achart D₀ hraw hId hsm hpos hrows
  have hpull : ∀ n, ∀ p ∈ band, B n p =
      originalActualAdjointTensorPullback E J e (shift n) (A (d n)) p := by
    intro n p hp
    exact (hshift n).2.2.2.2.1 p ⟨hU hp.1, hp.2⟩
  refine tables t₀ N d aBase a A hA hN htail hd hbase ht hlim
    shift hf (fun n => (hshift n).2.2.1) ρ₀ φ hρ₀ hφ F₀ hF₀
    B (fun n => (hshift n).2.2.2.1) hpull hAq Zcost Ycost c₁ hcost
    J₀ g' qOrig ε₀ ?_ Good htest b' err vrow hgood horder y' hy'
    ε hε ⟨jets, hjets⟩ Φ κ hΦ hκ haΦ hidxEq hDend hscaled hε₀ hc₁
    hformula raw henc hglobal hnorm hsafe ?_
  · intro hq _ hmap _ n
    have hwindow := readOnWindow hw hq (hmove n)
      (fun z hz => ⟨hmap hz, (hslabs z hz).1⟩)
    exact hwindow
  · intro ρ hρ Z hZ
    exact hbad ρ hρ Z (hi ▸ hZ)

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
    let h := fun p : P => actualCompletedHeight disk p.val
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
      let F := fun (z : S.Configuration) (p : P) => ∑ i, ‖z.val i p‖ ^ 2
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ N : ℕ → ℕ, (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
        (∀ n, (∫ p in {p : P | ((N n - (n+1) - 4 : ℕ) : ℝ) ≤ h p},
          F (a n) p ∂μP) ≤ (1/4 : ℝ)^n) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
        (∀ n, N (d n) - (d n + 1) - 3 ≤ t₀ n ∧ t₀ n + 4 ≤ N (d n)) →
      1 < ν → ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
        ActualUncutEndRead S e c →
        let j := fun x : NativeEndCylinder K e => (c x).val
        let dEnd := endTimeProduct K e
        let Uend := nativeEndRegion S.completion e
        ∃ θ : P → ℝ × EndBase K e,
          Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
          IsOpen Uend ∧ ContinuousOn θ Uend ∧
        ∀ x₀ ∈ Set.range (Emap e), actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 →
        let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
        ∃ f : ℕ → P → P,
          (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) ∧
          (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
            ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
              (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                ASDGeometry.openEndMap (d := disk) e
                  (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) ∧
          let Y := EndBase K e
          let F := ℝ × Model 3
          let st := fun y : Y =>
            stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
          let Eframe : Fin 4 → Y → F :=
            Fin.cons (fun _ => (1, 0)) (fun k y =>
              (0, mfderiv (𝓡 3) (𝓡 3) st y
                (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
          ∀ aBase : ℕ, (∀ n, aBase ≤ d n) →
          let σ := fun n => (↑(d n + 1 : ℕ) : ℝ)
          ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
          let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
            actualCompletedHeight disk p.val < 129 / 32}
          ∀ (Zcost Ycost : ℕ → H) (c₁ : ℕ → ℝ),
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
            (∀ n, ∀ p ∈ band, Ycost n p =
              c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (Zcost n) p) →
            ∀ (J₀ : E4 ≃L[ℝ] F)
              (g' : ℕ × ℕ → E4 → Quaternion ℝ) (qOrig : ℕ → ℝ → ℝ) (ε₀ : ℝ),
            let enc := fun p : ℝ × Y => J₀.symm (p.1, st p.2)
            let g₁ := fun n => g' (aBase, d n)
            let Q₁ := fun n => qOrig (d n)
            let V₁ := fun n (p : F) =>
              (1 - Q₁ n p.1) • (ε₀ • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
            let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
            (∀ n, ∀ᵐ u ∂S.measure, u ∈ band →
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
            (ε₀ = 1 ∨ ε₀ = -1) → c₁ = σ →
            let cutoff := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
            qOrig = (fun (m : ℕ) (t : ℝ) =>
              (∑ k ∈ Finset.range (m + 1), cutoff (t - (((N m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
                ((m + 1 : ℕ) : ℝ)) →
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
                      2 (S.measure.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := no_new_cover_or_jet_is_needed_at_the_actual_late_escape_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNoNewCoverOrJetIsNeededAtTheActualLateEscapePoint
