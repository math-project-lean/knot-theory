import KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeIsTightOrHasSeparatedTrueMeridionalFlatCubics
import KnotHolonomy.ProofExecution20261113.OriginalFullConclusionIsExactlyOneMinimizingSourceDiskBound

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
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
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 650000
open KnotHolonomy.ProofExecution20261113.OriginalNestedPhysicalRegionsNeedOnlyOneSmallDropPeriod
open KnotHolonomy.ProofExecution20261113.OriginalEscapeNeedsNoExtraSectorOrChargeInput
open KnotHolonomy.ProofExecution20261113.OriginalCompatibleBirthCoversCanStayBelowOnePhysicalBubble
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy KnotHolonomy.Handoff20261011 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Analysis.TwistedCircleGap

open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvaturesExcludeConcentrationOnEveryCompactBody
open KnotHolonomy.ProofExecution20261113.OriginalSharpTraceHasItsUniformActualSelfDualBound
open KnotHolonomy.ProofExecution20261113.OriginalDominatingDivisorsControlBothActualUncutEnds
open KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeHasOneCommonConeAndPhysicalCutThreshold
open OriginalWorkingDiskEscapeAvoidsConcentrationOnEveryActualCompactBody
open OriginalActualEscapeAtOneAdmissibleOrderAvoidsAllIntegerCoverShifts
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 900000
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalWorkingDiskEscapeHasATrueSeparatedPairOrUniformlyTightEnds
open OriginalFinitePhysicalFlatDifferencePreservesEveryMeridionalCondition
open OriginalActualEndCorrectionIsTheTrueFlatCubicOnEachPhysicalSlice
open OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 20500000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 1100000
open scoped ENat
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Family
open KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants
open KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants
open OriginalWorkingDiskEscapeIsTightOrHasSeparatedTrueMeridionalFlatCubics
open OriginalFullConclusionIsExactlyOneMinimizingSourceDiskBound
set_option maxHeartbeats 24500000
set_option maxRecDepth 16800

namespace KnotHolonomy.ProofExecution20261113.OriginalConclusionsOrASeparatedEscapeOnTheLiteralMinimizingSourceDisk

universe u

theorem the_six_conclusions_hold_or_the_same_minimizing_source_disk_has_the_complete_physical_escape_alternative :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) ∨
    ∃ D : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative m),
      positiveDoublePointCount D = properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
      (positiveDoublePointCount D : ℝ) < (m : ℝ) / 87 ∧
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let freq : ℝ := a
      freq = 2 / (21 * (m : ℝ)) ∧ 0 < freq ∧
      8 * ((m : ℝ) / 87) * freq^2 < x.phaseAction ∧ x.phaseAction < 3 * freq / 4 ∧
      ∃ (d₀ : ℕ) (ρ : ℝ), (d₀ = 4 ∨ d₀ = 5) ∧ 0 < ρ ∧ ρ < 1 ∧
      let ν := 21 * m * d₀
      0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ) ∧
      max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
        (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (ν : ℝ) ∧
      let disk : x.WorkingDisk := ⟨OrientedDoubleTwistEmbedding.actualRepresentative m, rfl, D⟩
      let p := SourceSpectralPoint.workingPositiveCount disk
      ∀ S : ASDSetup.Raw.{u} disk.disk ν freq,
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
    ∃ budget : ∀ e : Bool, IntrinsicGenerator (ASDGeometry.endKnot (K := disk.representative) e) → ℝ,
      (∀ e g, 0 ≤ budget e g) ∧
      (∀ (e : Bool), let K := ASDGeometry.endKnot (K := disk.representative) e
       ∀ (P : WeightedFamily K) (V : SmoothGradientOutput ν P),
        ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation) (VQ : SmoothGradientOutput ν Q),
          Q.generator = P.generator ∧
          (∀ i, Q.weight i = max (P.weight i) (budget e (P.generator i))) ∧
          (∀ i, P.weight i ≤ Q.weight i ∧ budget e (Q.generator i) ≤ Q.weight i) ∧
          ‖T‖ ≤ 1 ∧
          (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
          (∀ p A, seriesValue P (T p) A = seriesValue Q p A) ∧
          (∀ p A, VQ.gradient p A = V.gradient (T p) A) ∧
          (∀ (i : ℕ) (A : SmoothConnection K), VQ.gradient (lp.single 1 i (Q.weight i)) A =
            V.gradient (lp.single 1 i (P.weight i)) A) ∧
          (∀ (p : Perturbation) (A : SmoothConnection K),
            ∀ᵐ y ∂patchedConeMeasure K (ν : ℝ), ‖formRows ν (VQ.gradient p A) y‖ ≤ 2 * ‖p‖)) ∧
    ∀ Z : ℕ → Atom S, ∃ R₀ : ℕ → ℝ≥0,
    ∀ (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (P : CobordismPerturbations.Data disk.representative) (V : ∀ e, SmoothGradientOutput ν (P.family e))
          (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B →
        ∀ (base : ↥X),
        (∀ m : {m : Quot R // m ≠ q base},
          ∃ w : ↥X, q w = m.val ∧ OriginalRegularInput S X w) →
        ∀ r : OpenPartialHomeomorph (Quot R) NNReal,
        q base ∈ r.source → r (q base) = 0 →
        let κ₀ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
        ∃ (y : ℕ → ↥X) (f : ℕ → PhysicalBodyRead S),
          ∃ (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
            (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
            (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
          (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B Ω b (y j).val (a j) (z j) (F j) (W j)) ∧
          (∀ j, sameNativeWeakCurvature S (y j).val (H j) ∧
            ((fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            (1 - γ^2) * (‖f j‖^2 / 2) ≤ 4 * Real.pi^2 * κ₀ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 ∧
            (ν : ℝ) * (‖f j‖^2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) ∧
          ((∃ j₀ : ℕ, ∀ i, R₀ i ≤ further i j₀) → P.CutoffConditions →
            (∀ e i, budget e ((P.family e).generator i) ≤ (P.family e).weight i) →
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle),
          sameNativeWeakCurvature S (y n).val H →
          ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ C₀) ∧
        (∀ (a : Completion.Ambient disk.disk) (δ : ℝ), 0 < δ →
          ∃ O : Set (Completion.Ambient disk.disk), IsOpen O ∧ a ∈ O ∧
            ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
              ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        (∀ (K : Set (Completion.Ambient disk.disk)), IsCompact K → ∀ δ : ℝ, 0 < δ →
          ∃ 𝒰 : Finset (Set (Completion.Ambient disk.disk)), K ⊆ ⋃₀ (𝒰 : Set _) ∧
            ∀ O ∈ 𝒰, IsOpen O ∧
              ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
                ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        ∀ (a : Completion.Ambient disk.disk) (U : ℕ → Set (NativeP S)),
          (∀ O : Set (Completion.Ambient disk.disk), IsOpen O → a ∈ O →
            ∀ᶠ j in atTop, U j ⊆ Subtype.val ⁻¹' O) →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ n,
            (∫ q in U j, ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          (∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x) ∧
      let h := fun p : NativeP S => actualCompletedHeight disk.disk p.val
      let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
      let κ := fun U => ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric U
      let Q := fun U (t : ℝ) => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ U q ∂S.measure)
      let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) ∨
      ∃ η δ ζ₀ : ℝ, 0 < η ∧ 0 < δ ∧ 0 < ζ₀ ∧
      ∀ R₀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ → ∀ N : ℕ,
      ∃ (j : ℕ) (t : ℝ) (ht : 1 < t), R₀ < t ∧ 2 < t ∧ η ≤ T j t ∧
        ∃ (n : ℕ) (Aₙ : ASDConfiguration.SmoothSU2Connection S.bundle)
                (R : EndRestrictionOutput S (coreConnection S (a j n))),
              N ≤ n ∧ sameNativeSmoothPrototype S (a j n) Aₙ (F j n) ∧
              sameUncutPhysicalSlices S P.family V path γ ε C M L B (a j n) R (F j n) (W j n) ∧
              ∃ A₀ : ∀ e, SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e),
              let Zt := fun e => R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
              let U := fun (e : Bool) (B₀ : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)) =>
                ∫ y, inner ℝ (formRows ν (Zt e) y - formRows ν B₀ y)
                  (spatialRows ν (Zt e) y - (1/3 : ℝ) • quadraticRows ν (Zt e) B₀ y)
                  ∂endBaseVolume disk.representative ν e
              let Γ := fun e => U e (S.boundary e) - U e (A₀ e)
              (∀ e : Bool,
                let μ := endBaseVolume disk.representative ν e
                let A := Zt e
                let Δ := fun y => formRows ν A y - formRows ν (A₀ e) y
                let q := quadraticRows ν A (A₀ e)
                let J := fun y => inner ℝ (Δ y) (spatialRows ν A y - (1/3 : ℝ) • q y)
                (∀ y, spatialRows ν (A₀ e) y = 0) ∧
                (∀ y, formRows ν ((V e).gradient (path e t) (A₀ e)) y = 0) ∧
                MemLp (spatialRows ν A) 2 μ ∧ MemLp Δ 2 μ ∧ MemLp q 2 μ ∧
                (∫ y, ‖spatialRows ν A y‖^2 ∂μ) < ζ ∧
                (∫ y, ‖Δ y‖^2 ∂μ) ≤ (2 * C e)^2 * ζ ∧
                (∫ y, ‖q y‖^2 ∂μ) < ζ ∧
                Integrable J μ ∧ |U e (A₀ e)| ≤ (8/3 : ℝ) * C e * ζ) ∧
              (∀ e : Bool,
                let k := ASDGeometry.endKnot (K := disk.representative) e
                let μ := endBaseVolume disk.representative ν e
                let β := fun y => formRows ν (A₀ e) y - formRows ν (S.boundary e) y
                let Q₀ := quadraticRows ν (A₀ e) (S.boundary e)
                MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
                Integrable (fun y => inner ℝ (β y) (Q₀ y)) μ ∧
                Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
                ∃ (D₀ F₀ : FlatConnection k),
                  D₀.val = A₀ e ∧ F₀.val = S.boundary e ∧
                  (∀ y, ((V e).gradient (path e t) D₀.val).val y = 0) ∧
                  (∀ (b₀ : Complement k) (p₀ : (x : Complement k) → Path.Homotopic.Quotient b₀ x),
                    let mer := collarBasedPositiveMeridian k b₀ p₀
                    ∃ u : SU2, holonomy D₀ b₀ mer = u * holonomy F₀ b₀ mer * u⁻¹) ∧
                  ∀ (G₀ : FlatConnection k) (b₀ : Complement k) (u : SU2),
                    (∀ c : FundamentalGroup (Complement k) b₀,
                      holonomy D₀ b₀ c = u * holonomy G₀ b₀ c * u⁻¹) ↔
                    ∃! g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge k,
                      g.val b₀ = u ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g G₀.val = A₀ e) ∧
              |Γ true - Γ false - Q (H j) t| < ((1 : ℝ) + (8/3 : ℝ) * (C true + C false)) * ζ ∧
              |Γ true - Γ false| < ‖f j‖^2 / 2 + ((1 : ℝ) + (8/3 : ℝ) * (C true + C false)) * ζ ∧
              ∀ σ z₀ : ℤ, |σ| ≤ 1 →
                δ ≤ |Γ true - Γ false - 2 * Real.pi^2 *
                  ((σ : ℝ) * x.phaseAction + 2 * (z₀ : ℝ) / (ν : ℝ))| := by
  intro m hm
  obtain ⟨D, hD, _, _, hsix⟩ :=
    the_six_original_conclusions_and_the_all_proper_lower_bound_are_each_equivalent_to_the_same_minimizing_source_disk_estimate.{u}
      m hm
  by_cases h : (m : ℝ) / 87 ≤ (positiveDoublePointCount D : ℝ)
  · exact Or.inl (hsix.mp h)
  have hlt : (positiveDoublePointCount D : ℝ) < (m : ℝ) / 87 := lt_of_not_ge h
  refine Or.inr ⟨D, hD, hlt, ?_⟩
  obtain ⟨a, ha, hfreq, hpos, hlo, hhi, d₀, ρ, hd₀, hρ, hρlt, hνreal, hcompat, hgap, hdisks⟩ :=
    the_same_actual_escape_is_tight_or_has_a_separated_pair_of_integrable_meridional_flat_cubics.{u}
      m hm
  refine ⟨a, ha, hfreq, hpos, hlo, hhi, d₀, ρ, hd₀, hρ, hρlt, ?_⟩
  intro ν
  refine ⟨hνreal, hcompat, hgap, ?_⟩
  exact hdisks ⟨OrientedDoubleTwistEmbedding.actualRepresentative m, rfl, D⟩ hlt.le

end KnotHolonomy.ProofExecution20261113.OriginalConclusionsOrASeparatedEscapeOnTheLiteralMinimizingSourceDisk
