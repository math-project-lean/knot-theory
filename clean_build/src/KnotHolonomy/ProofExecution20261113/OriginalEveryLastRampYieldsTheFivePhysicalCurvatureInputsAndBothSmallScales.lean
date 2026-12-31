import KnotHolonomy.ProofExecution20261113.OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
import KnotHolonomy.ProofExecution20261113.OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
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
set_option maxRecDepth 183000
set_option synthInstance.maxSize 8100
set_option synthInstance.maxHeartbeats 6700000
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
open OriginalChosenInverseScaledFieldsHaveSubcriticalLocalCurvatureReads
open OriginalASDOriginalOrbitsReduceToTheirLiteralGaugeComposition

open OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
open OriginalTheSameSmoothShiftPassesToTheFullPhysicalConnectionWithAllTranslatedJets

set_option maxHeartbeats 1510000000
open OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
open OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLastRampYieldsTheFivePhysicalCurvatureInputsAndBothSmallScales

universe u

private theorem dominated_scales {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : ℕ → Y) (l : ℕ → ℝ)
    (hl : Tendsto (fun n => l n ^ 2 • u n) atTop (𝓝 0)) :
    ∀ c : ℕ → ℝ, (∀ n, |c n| ≤ l n ^ 2) →
      Tendsto (fun n => c n • u n) atTop (𝓝 0) := by
  intro c hc
  have hnorm : Tendsto (fun n => ‖l n ^ 2 • u n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hl
  refine squeeze_zero_norm ?_ hnorm
  intro n
  change ‖c n • u n‖ ≤ ‖l n ^ 2 • u n‖
  have hsq : |l n ^ 2| = l n ^ 2 := abs_of_nonneg (sq_nonneg (l n))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hsq]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

theorem every_last_ramp_yields_the_five_physical_curvature_inputs_and_both_small_scales :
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
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V₁ : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V₁ path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      let X := originalNativeSobolevSubmodule S 1 k
      let enc := fun a : S.Configuration => (⟨a.val, by
        change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
        rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
          originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
        exact a.property⟩ : X)
      let L := fun n : ℕ => n + 1
      let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
      ∃ (N : ℕ → ℕ) (D : ℝ) (j : ℕ → ℕ), 0 < D ∧
        (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) ∧
        (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (a n) p ∂μ)
          ≤ (1/4 : ℝ)^n) ∧
        StrictMono j ∧
        (∀ n, (Nat.unpair (j n)).1 = n ∧
          ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^(j n) ≤ (1/2 : ℝ)^n) ∧
        (∀ r : ℝ, ∀ᶠ n in atTop,
          let i := N n - ⌈r⌉₊
          0 ≤ r → (N n : ℝ) - 1 < r + i ∧ r + i ≤ N n ∧
            ∀ b ∈ Set.Ioc (r + i) (r + i + 1),
              (N n : ℝ) - 1 < b ∧ b ≤ (N n : ℝ) + 1) ∧
        ∀ (d : ℕ → ℕ), (∀ n, n ≤ d n) → ∀ (e : Bool) (t : ℕ → ℕ),
          (∀ n, N (d n) - L (d n) - 3 ≤ t n ∧ t n < N (d n) - 3) →
          ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
            (∀ n, 2*n+5 ≤ t n ∧
              3 ≤ t n ∧ W e (t n) 1 ⊆ {p : P | ((N (d n) - L (d n) - 4 : ℕ) : ℝ) ≤ h p} ∧
              let τ := (((t n) - 3 : ℕ) : ℝ)
              let ha : 0 ≤ τ := Nat.cast_nonneg _
              (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + τ < h q} ∧
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
              (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
                S.metricData.metric.tensor q u v =
                  S.metricData.metric.tensor ((f n) q)
                    (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q u)
                    (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q v)) ∧
              (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                  ((f n) (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift τ ha z)) ∧
              (∀ q ∈ U e, h ((f n) q) = h q + τ) ∧
              (let push : P → P := by classical exact (U e).piecewise (f n) id
               MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
               ∀ l : ℕ, l ≤ 1 →
                 MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
              Phys (y n) (B n) ∧
              (∀ p ∈ mid e, (B n) p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
              (∀ j : Fin (k+1),
                (∀ᵐ q ∂μ.restrict (mid e), ‖(y n).val j q‖ = ‖(a (d n)).val j ((f n) q)‖) ∧
                (∀ᵐ q ∂μ, q ∉ W e 3 1 → (y n).val j q = 0)) ∧
              (∫ p in W e 3 0, F (y n) p ∂μ) = (∫ p in W e (t n) 0, F (a (d n)) p ∂μ) ∧
              ‖(y n).val‖ ^ 2 ≤ D * (∫ p in W e (t n) 1, F (a (d n)) p ∂μ) ∧
              ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) ∧
            Tendsto (fun n => enc (y n)) atTop (𝓝 0) ∧
            Tendsto (fun n => (L (d n) : ℝ) • enc (y n)) atTop (𝓝 0) ∧
            Tendsto (fun n => (L (d n) : ℝ)^2 • enc (y n)) atTop (𝓝 0) ∧
            (∀ c : ℕ → ℝ, (∀ n, |c n| ≤ (L (d n) : ℝ)^2) →
              Tendsto (fun n => c n • enc (y n)) atTop (𝓝 0)) ∧
            let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
              (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
            let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
            IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
            (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
            0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
            ∃ (F' : ℕ → TF) (u : ℕ → Lp ActualReadVector 2 μ),
              (∀ n, sameNativeWeakCurvature S (y n) (F' n)) ∧
              (∀ n, (fun q => u n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
              (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
              (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
                F' n p w = originalActualAdjointTensorPullback E J e (f n)
                  (fun q => (R (d n) q).toContinuousMultilinearMap) p w) ∧
              (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ‖u n p‖ = ‖v (d n) (f n p)‖) ∧
              (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤
                (∫ q in W e (t n) 1, ‖v (d n) q‖ ^ 2 / 2 ∂μ)) := by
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
  intro μ k H Phys g h Emap W U mid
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
  intro TF Tan plus hν hG hNormal hFlat hFrames hMeasured hk
    a R v Cbound hSource hPlus Z value further BN body htable
    P₁ V₁ hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero A hA X enc L F
  obtain ⟨N, D, j, hD, hN, htail, hj, hbound, harith, move⟩ :=
    both_ramp_scales_vanish_for_every_choice_of_the_late_shift
      S hν hG hMeasured a A hA
  refine ⟨N, D, j, hD, hN, htail, hj, hbound, harith, ?_⟩
  intro d hd e t ht
  obtain ⟨f, y, B, hmove, hsmall, hL, hL2⟩ := move d hd e t ht
  refine ⟨f, y, B, hmove, hsmall, hL, hL2,
    dominated_scales
      (fun n => enc (y n))
      (fun n => (L (d n) : ℝ)) hL2, ?_⟩
  -- Reindex the whole curvature datum, including the universal bound on
  -- every possible weak representative. No injectivity of d is needed.
  have hsource_d (n : ℕ) :
      sameNativeWeakCurvature S (a (d n)) (R (d n)) ∧
      ((fun p => v (d n) p) =ᵐ[μ] readOriginalFullCurvature S (R (d n))) ∧
      (ν : ℝ) * (‖v (d n)‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2) :=
    hSource (d n)
  have hplus_d (n : ℕ) (Q : TF)
      (hQ : sameNativeWeakCurvature S (a (d n)) Q) :
      ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus Q) q‖ ≤ Cbound :=
    hPlus (d n) Q hQ
  have hzero_d (n : ℕ) : Zero (a (d n)) :=
    hZero (d n)
  -- The curvature argument needs only the width-one restriction of this very shift.
  have hshift :
        ∀ n, Phys (a (d n)) (A (d n)) ∧ Phys (y n) (B n) ∧ 2 * n + 5 ≤ t n ∧
          (f n).source = U e ∧
          (f n).target = {q | q ∈ U e ∧ 1 + ((t n - 3 : ℕ) : ℝ) < h q} ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
          (∀ q ∈ U e, ∀ (v w : TangentSpace (𝓡 4) q),
            g.tensor q v w = g.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q w)) ∧
          (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
              (f n (ASDGeometry.endPoint G e p hp)).val =
                Emap e (originalCylinderTimeShift (((t n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
          (∀ q ∈ U e, h (f n q) = h q + ((t n - 3 : ℕ) : ℝ)) ∧
          (let push : P → P := by classical exact (U e).piecewise (f n) id
            MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
            MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (t n) 1))) ∧
          (∀ q ∈ mid e, B n q = originalActualAdjointTensorPullback E J e (f n) (A (d n)) q) := by
    intro n
    obtain ⟨htime, _, _, hs, htgt, hf, hi, hiso, hpoint, hh, hmp,
      hphys, hpull, _⟩ := hmove n
    let push : P → P := (U e).piecewise (f n) id
    have hfull :
        MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) :=
      hmp.1
    have hstrip :
        MeasurePreserving push
          (μ.restrict (W e 3 1)) (μ.restrict (W e (t n) 1)) :=
      hmp.2 1 le_rfl
    exact ⟨hA (d n), hphys, htime, hs, htgt, hf, hi, hiso, hpoint, hh,
      ⟨hfull, hstrip⟩, hpull⟩
  exact each_far_strip_of_the_same_weak_sequence_has_the_actual_interior_curvature
    S hν hG hNormal hFlat hFrames hMeasured hk
    (fun i => a (d i))
    (fun i => R (d i))
    (fun i => v (d i)) Cbound
    hsource_d hplus_d
    Z value further BN body htable
    P₁ V₁ hcut hfixed
    γ ε₁ C₁ M₁ L₁ B₁ b₁
    hzero_d e t f y B (fun i => A (d i)) hshift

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
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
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
    let Tan := TangentSpace (𝓡 4) (M := P)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V₁ : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V₁ path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      let X := originalNativeSobolevSubmodule S 1 k
      let enc := fun a : S.Configuration => (⟨a.val, by
        change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
        rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
          originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
        exact a.property⟩ : X)
      let L := fun n : ℕ => n + 1
      let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
      ∃ (N : ℕ → ℕ) (D : ℝ) (j : ℕ → ℕ), 0 < D ∧
        (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) ∧
        (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (a n) p ∂μ)
          ≤ (1/4 : ℝ)^n) ∧
        StrictMono j ∧
        (∀ n, (Nat.unpair (j n)).1 = n ∧
          ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^(j n) ≤ (1/2 : ℝ)^n) ∧
        (∀ r : ℝ, ∀ᶠ n in atTop,
          let i := N n - ⌈r⌉₊
          0 ≤ r → (N n : ℝ) - 1 < r + i ∧ r + i ≤ N n ∧
            ∀ b ∈ Set.Ioc (r + i) (r + i + 1),
              (N n : ℝ) - 1 < b ∧ b ≤ (N n : ℝ) + 1) ∧
        ∀ (d : ℕ → ℕ), (∀ n, n ≤ d n) → ∀ (e : Bool) (t : ℕ → ℕ),
          (∀ n, N (d n) - L (d n) - 3 ≤ t n ∧ t n < N (d n) - 3) →
          ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
            (∀ n, 2*n+5 ≤ t n ∧
              3 ≤ t n ∧ W e (t n) 1 ⊆ {p : P | ((N (d n) - L (d n) - 4 : ℕ) : ℝ) ≤ h p} ∧
              let τ := (((t n) - 3 : ℕ) : ℝ)
              let ha : 0 ≤ τ := Nat.cast_nonneg _
              (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + τ < h q} ∧
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
              (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
                S.metricData.metric.tensor q u v =
                  S.metricData.metric.tensor ((f n) q)
                    (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q u)
                    (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q v)) ∧
              (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                  ((f n) (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift τ ha z)) ∧
              (∀ q ∈ U e, h ((f n) q) = h q + τ) ∧
              (let push : P → P := by classical exact (U e).piecewise (f n) id
               MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
               ∀ l : ℕ, l ≤ 1 →
                 MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
              Phys (y n) (B n) ∧
              (∀ p ∈ mid e, (B n) p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
              (∀ j : Fin (k+1),
                (∀ᵐ q ∂μ.restrict (mid e), ‖(y n).val j q‖ = ‖(a (d n)).val j ((f n) q)‖) ∧
                (∀ᵐ q ∂μ, q ∉ W e 3 1 → (y n).val j q = 0)) ∧
              (∫ p in W e 3 0, F (y n) p ∂μ) = (∫ p in W e (t n) 0, F (a (d n)) p ∂μ) ∧
              ‖(y n).val‖ ^ 2 ≤ D * (∫ p in W e (t n) 1, F (a (d n)) p ∂μ) ∧
              ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) ∧
            Tendsto (fun n => enc (y n)) atTop (𝓝 0) ∧
            Tendsto (fun n => (L (d n) : ℝ) • enc (y n)) atTop (𝓝 0) ∧
            Tendsto (fun n => (L (d n) : ℝ)^2 • enc (y n)) atTop (𝓝 0) ∧
            (∀ c : ℕ → ℝ, (∀ n, |c n| ≤ (L (d n) : ℝ)^2) →
              Tendsto (fun n => c n • enc (y n)) atTop (𝓝 0)) ∧
            let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
              (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
            let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
            IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
            (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
            0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
            ∃ (F' : ℕ → TF) (u : ℕ → Lp ActualReadVector 2 μ),
              (∀ n, sameNativeWeakCurvature S (y n) (F' n)) ∧
              (∀ n, (fun q => u n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
              (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
              (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
                F' n p w = originalActualAdjointTensorPullback E J e (f n)
                  (fun q => (R (d n) q).toContinuousMultilinearMap) p w) ∧
              (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ‖u n p‖ = ‖v (d n) (f n p)‖) ∧
              (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤
                (∫ q in W e (t n) 1, ‖v (d n) q‖ ^ 2 / 2 ∂μ)) := every_last_ramp_yields_the_five_physical_curvature_inputs_and_both_small_scales.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLastRampYieldsTheFivePhysicalCurvatureInputsAndBothSmallScales
