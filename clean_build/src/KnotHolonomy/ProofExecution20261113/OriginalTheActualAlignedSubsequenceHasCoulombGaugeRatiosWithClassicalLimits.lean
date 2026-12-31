import KnotHolonomy.ProofExecution20261113.OriginalAllClassicalGaugeRatiosAndTheirFirstRowsConvergeOnOneRefinement
import KnotHolonomy.ProofExecution20261113.OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
set_option maxHeartbeats 110000000
open OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
set_option maxHeartbeats 117000000
set_option maxRecDepth 52000
open OriginalPointwisePhysicalLiftsGiveASingleContinuousActionOnTheWholeOpenCore OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle
set_option maxHeartbeats 140000000
open OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood
set_option maxHeartbeats 145000000
open OriginalOneDiagonalSubsequenceCarriesSummableComparisonsOnEveryPrescribedCompactCore OriginalEveryPhysicalLiftHasItsActualUniformLimitInTheSameOrderedFiberProducts OriginalUniformMatrixConvergenceLiftsToTheSameActualAdjointCoefficients
set_option maxHeartbeats 166000000
open OriginalSameOrderedProductsGiveUniformActualAdjointLimitsAlongOneStrictSubsequence
set_option maxRecDepth 64000
open OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits OriginalAllClassicalGaugeRatiosAndTheirFirstRowsConvergeOnOneRefinement
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open scoped BoundedContinuousFunction Classical
set_option maxHeartbeats 195000000
def KnotHolonomy.ProofExecution20261113.OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits.SameClassicalRatioLimits.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (ϕ : ℕ → ℕ) (u₀ : ↥D₀ → ℕ → E4 → SU2)
    (A : ↥D₀ → ℕ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V))
    (a : ↥D₀ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)) : Prop :=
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
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let V₀ := fun i => α i ⁻¹' valid i
    let q := fun i => proj i ∘ α i
    let e := S4StereographicMetric.basis
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let X₀ := ASDWeightedGauge.OriginalTotal E
    let Good := fun (U : Set P) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
      let Z₀ := (fun z : X₀ => z.proj) ⁻¹' U
      (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
      (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
      ContinuousOn (fun z : X₀ => (⟨z.proj, g z.proj z.snd⟩ : X₀)) Z₀ ∧
      ContinuousOn (fun z : X₀ => (⟨z.proj, (g z.proj).symm z.snd⟩ : X₀)) Z₀
    ∀ Z : Set M, IsCompact Z → ∃ d : ℕ,
      let idx := fun n => ψ (d + n)
      ∃ (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥D₀),
        (∀ p ∈ Z, ∃ W : ↥C₀, p ∈ W.val) ∧
        (∀ W : ↥C₀,
          let i := (τ W).val
          let X := V₀ i ∩ q i ⁻¹' W.val
          IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
            IsOpen X ∧ X ⊆ B₂) ∧
        let U := {p : P | ∃ W : ↥C₀, p.val ∈ W.val}
        IsOpen U ∧ (∀ p : P, p.val ∈ Z → p ∈ U) ∧
        ∃ (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
          (Q : ↥C₀ → ℕ → E4 → Matrix2) (B : ↥C₀ → ℕ → Fin 4 → E4 → V)
          (C₁ : ↥C₀ → Fin 4 → E4 → V),
          (∀ p v, f 0 p v = v) ∧ (∀ n, Good U (f n)) ∧
          (∀ W : ↥C₀,
            let i := (τ W).val
            let X := V₀ i ∩ q i ⁻¹' W.val
            (∀ᵐ z ∂(volume : Measure E4).restrict X,
              ∃ p : P, q i z = p.val ∧ ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
            (∀ z, Q W 0 z = 1) ∧
            (∀ n, ContDiffOn ℝ 1 (Q W n) X ∧
              ∀ z ∈ X, Q W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                ∀ p : P, q i z = p.val → ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
                  Frame i (α i z) p A → ∀ v, op (Q W n z) (A v) = A (f n p v)) ∧
            (∀ n j, ContinuousOn (B W n j) X ∧
              ∀ z ∈ X, fderiv ℝ (Q W n) z (e j) + matrixRead (B W n j z) * Q W n z =
                Q W n z * matrixRead (F (τ W) (idx n) j z)) ∧
            ∀ j, ContinuousOn (C₁ W j) X ∧
              TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop X) ∧
          ∃ (r : ℕ → ℕ) (h : ↥C₀ → E4 → Matrix2), StrictMono r ∧
            StrictMono (fun n => ψ (d + r n)) ∧ StrictMono (fun n => ϕ (d + r n)) ∧
            ∀ W : ↥C₀,
              let i := τ W
              let X := V₀ i.val ∩ q i.val ⁻¹' W.val
              let u := fun n z => (u₀ i (ϕ (d + n)) z : Matrix2)
              let H := fun n z => u n z * star (Q W n z)
              (∀ n, ContDiffOn ℝ 1 (H n) X) ∧
              (∀ n z, z ∈ X → H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                H n z * Q W n z = u n z ∧
                ∀ hz : z ∈ B₂, ∀ j, fderiv ℝ (H n) z (e j) =
                  H n z * matrixRead (B W n j z) -
                    matrixRead (A i (ϕ (d + n)) j ⟨z,Metric.ball_subset_closedBall hz⟩) * H n z) ∧
              ContDiffOn ℝ 1 (h W) X ∧
              (∀ z ∈ X, h W z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                ∀ hz : z ∈ B₂, ∀ j, fderiv ℝ (h W) z (e j) =
                  h W z * matrixRead (C₁ W j z) -
                    matrixRead (a i j ⟨z,Metric.ball_subset_closedBall hz⟩) * h W z) ∧
              ∀ K : Set E4, IsCompact K → K ⊆ X →
                TendstoUniformlyOn (fun n => H (r n)) (h W) atTop K ∧
                TendstoUniformlyOn (fun n => fderiv ℝ (H (r n))) (fderiv ℝ (h W)) atTop K

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits

universe u

private def readOnBall
    (g : ↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V) (z : E4) : V :=
  if hz : z ∈ Metric.closedBall (0 : E4) (1/8) then g ⟨z, hz⟩ else 0

private theorem readOnBall_eq
    (g : ↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)
    {z : E4} (hz : z ∈ Metric.ball (0 : E4) (1/8)) :
    readOnBall g z = g ⟨z, Metric.ball_subset_closedBall hz⟩ := by
  unfold readOnBall
  exact dite_eq_left (Metric.ball_subset_closedBall hz)

private theorem readOnBall_continuous
    (g : ↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)
    {X : Set E4} (hX : X ⊆ Metric.ball (0 : E4) (1/8)) :
    ContinuousOn (readOnBall g) X := by
  let inc : X → ↥(Metric.closedBall (0 : E4) (1/8)) :=
    fun z => ⟨z.val, Metric.ball_subset_closedBall (hX z.property)⟩
  have hi : Continuous inc :=
    continuous_subtype_val.subtype_mk _
  have heq : X.domRestrict (readOnBall g) = fun z => g (inc z) := by
    funext z
    exact readOnBall_eq g (hX z.property)
  apply continuousOn_iff_continuous_domRestrict.mpr
  rw [heq]
  exact g.continuous.comp hi

private theorem readOnBall_uniform
    (g : ℕ → ↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)
    (p : ↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)
    (hg : Tendsto g atTop (𝓝 p))
    {X : Set E4} (hX : X ⊆ Metric.ball (0 : E4) (1/8)) :
    TendstoUniformlyOn (fun n => readOnBall (g n)) (readOnBall p) atTop X := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hg ε hε] with n hn
  intro z hz
  rw [readOnBall_eq p (hX hz), readOnBall_eq (g n) (hX hz)]
  exact lt_of_le_of_lt
    (BoundedContinuousFunction.dist_coe_le_dist (f := p) (g := g n)
      ⟨z, Metric.ball_subset_closedBall (hX hz)⟩)
    ((dist_comm p (g n)).trans_lt hn)

private theorem shiftedReadings
    (A : ℕ → Fin 4 → ↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)
    (a : Fin 4 → ↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)
    (ha : ∀ j, Tendsto (fun n => A n j) atTop (𝓝 (a j)))
    (ϕ : ℕ → ℕ) (d : ℕ) (hϕ : StrictMono ϕ)
    {X : Set E4} (hX : X ⊆ Metric.ball (0 : E4) (1/8)) :
    ∀ j, ContinuousOn (readOnBall (a j)) X ∧
      TendstoUniformlyOn (fun n => readOnBall (A (ϕ (d + n)) j))
        (readOnBall (a j)) atTop X := by
  have hm : StrictMono (fun n => ϕ (d + n)) := by
    intro n m hnm
    exact hϕ (Nat.add_lt_add_left hnm d)
  intro j
  have lim : Tendsto (fun n => A (ϕ (d + n)) j) atTop (𝓝 (a j)) :=
    (ha j).comp hm.tendsto_atTop
  exact ⟨readOnBall_continuous (a j) hX,
    readOnBall_uniform (fun n => A (ϕ (d + n)) j) (a j) lim hX⟩


theorem on_every_actual_physical_core_the_same_aligned_sequence_has_all_its_actual_coulomb_ratio_limits :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (ϕ : ℕ → ℕ) (u₀ : ↥D₀ → ℕ → E4 → SU2)
    (A : ↥D₀ → ℕ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V))
    (a : ↥D₀ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)),
    let B₀ := Metric.ball (0 : E4) (1 / 8)
    let e := S4StereographicMetric.basis
    StrictMono ψ → StrictMono ϕ →
    (∀ i j, Tendsto (fun n => A i n j) atTop (𝓝 (a i j))) →
    (∀ i n, ContDiffOn ℝ 1 (fun z => (u₀ i (ϕ n) z : Matrix2)) B₀ ∧
      ∀ z, ∀ hz : z ∈ B₀, ∀ j,
        fderiv ℝ (fun y => (u₀ i (ϕ n) y : Matrix2)) z (e j) =
          (u₀ i (ϕ n) z : Matrix2) * matrixRead (F i (ψ n) j z) -
          matrixRead (A i (ϕ n) j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ i (ϕ n) z : Matrix2)) →
    SameAlignedPhysicalLimits S D₀ α O ψ F →
    SameClassicalRatioLimits S D₀ α O ψ F ϕ u₀ A a := by
  intro Knot disk ν omega S D₀ α O ψ F ϕ u₀ A a
  intro B₀ basis hψ hϕ ha hu halign
  unfold SameClassicalRatioLimits
  intro G E J P I C χ T proj obs valid M B₂
  intro Frame V₀ q e op X₀ Good Z hZ
  obtain ⟨d, C₀, τ, hcover, hgeom, hopen, hinside,
    f, Q, B, C₁, hid, hgood, hcoord⟩ := halign Z hZ
  refine ⟨d, C₀, τ, hcover, hgeom, hopen, hinside,
    f, Q, B, C₁, hid, hgood, hcoord, ?_⟩
  let X := fun W : ↥C₀ =>
    let i := (τ W).val
    V₀ i ∩ q i ⁻¹' W.val
  let Y := fun (W : ↥C₀) (n : ℕ) => F (τ W) (ψ (d + n))
  let R := fun (W : ↥C₀) (n : ℕ) (j : Fin 4) =>
    readOnBall (A (τ W) (ϕ (d + n)) j)
  let p := fun (W : ↥C₀) (j : Fin 4) => readOnBall (a (τ W) j)
  let U := fun (W : ↥C₀) (n : ℕ) (z : E4) =>
    (u₀ (τ W) (ϕ (d + n)) z : Matrix2)
  have hx : ∀ W, IsOpen (X W) := fun W => (hgeom W).2.2.2.1
  have hs : ∀ W, X W ⊆ B₀ := fun W => (hgeom W).2.2.2.2
  have hd : ∀ W n, ContDiffOn ℝ 1 (U W n) (X W) ∧
      ContDiffOn ℝ 1 (Q W n) (X W) := by
    intro W n
    exact ⟨(hu (τ W) (d + n)).1.mono (hs W),
      ((hcoord W).2.2.1 n).1⟩
  have hg : ∀ W n z, z ∈ X W →
      U W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Q W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro W n z hz
    exact ⟨(u₀ (τ W) (ϕ (d + n)) z).property,
      (((hcoord W).2.2.1 n).2 z hz).1⟩
  have hfirst : ∀ W n j z, z ∈ X W →
      fderiv ℝ (U W n) z (e j) =
        U W n z * matrixRead (Y W n j z) -
          matrixRead (R W n j z) * U W n z := by
    intro W n j z hz
    have hread : R W n j z =
        A (τ W) (ϕ (d + n)) j ⟨z, Metric.ball_subset_closedBall (hs W hz)⟩ :=
      readOnBall_eq _ (hs W hz)
    rw [hread]
    exact (hu (τ W) (d + n)).2 z (hs W hz) j
  have hsecond : ∀ W n j z, z ∈ X W →
      fderiv ℝ (Q W n) z (e j) + matrixRead (B W n j z) * Q W n z =
        Q W n z * matrixRead (Y W n j z) := by
    intro W n j z hz
    exact ((hcoord W).2.2.2.1 n j).2 z hz
  have hc : ∀ W n j,
      ContinuousOn (R W n j) (X W) ∧ ContinuousOn (B W n j) (X W) := by
    intro W n j
    exact ⟨readOnBall_continuous (A (τ W) (ϕ (d + n)) j) (hs W),
      ((hcoord W).2.2.2.1 n j).1⟩
  have hl : ∀ W j,
      ContinuousOn (p W j) (X W) ∧ ContinuousOn (C₁ W j) (X W) ∧
      TendstoUniformlyOn (fun n => R W n j) (p W j) atTop (X W) ∧
      TendstoUniformlyOn (fun n => B W n j) (C₁ W j) atTop (X W) := by
    intro W j
    obtain ⟨hp, hR⟩ :=
      shiftedReadings (A (τ W)) (a (τ W)) (ha (τ W)) ϕ d hϕ (hs W) j
    obtain ⟨hC, hB⟩ := (hcoord W).2.2.2.2 j
    exact ⟨hp, hC, hR, hB⟩
  obtain ⟨r, h, hr, hratio⟩ :=
    the_same_local_gauge_ratios_have_one_subsequence_preserving_all_actual_connection_rows_and_limit_equations
      X Y R B U Q p C₁ hx hd hg hfirst hsecond hc hl
  have hshift : StrictMono (fun n => d + r n) := by
    intro n m hnm
    exact Nat.add_lt_add_left (hr hnm) d
  refine ⟨r, h, hr, hψ.comp hshift, hϕ.comp hshift, ?_⟩
  intro W i XW u H
  obtain ⟨hreg, horig, hlim, hrow, hconv⟩ := hratio W
  refine ⟨hreg, ?_, hlim, ?_, hconv⟩
  · intro n z hz
    obtain ⟨hunit, hprod, heq⟩ := horig n z hz
    refine ⟨hunit, hprod, ?_⟩
    intro hz₂ j
    have hread : R W n j z =
        A i (ϕ (d + n)) j ⟨z, Metric.ball_subset_closedBall hz₂⟩ :=
      readOnBall_eq (A i (ϕ (d + n)) j) hz₂
    rw [← hread]
    exact heq j
  · intro z hz
    obtain ⟨hunit, heq⟩ := hrow z hz
    refine ⟨hunit, ?_⟩
    intro hz₂ j
    have hread : p W j z = a i j ⟨z, Metric.ball_subset_closedBall hz₂⟩ :=
      readOnBall_eq (a i j) hz₂
    rw [← hread]
    exact heq j

end KnotHolonomy.ProofExecution20261113.OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits
