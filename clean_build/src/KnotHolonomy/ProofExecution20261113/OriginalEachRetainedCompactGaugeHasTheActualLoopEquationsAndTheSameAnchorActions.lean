import KnotHolonomy.ProofExecution20261113.OriginalTheTrueLocalGaugeActionsAroundAnEntireSupportGiveTheCompleteAtomEquations
import KnotHolonomy.ProofExecution20261113.OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
set_option synthInstance.maxHeartbeats 1750000
set_option maxHeartbeats 59000000
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
set_option maxHeartbeats 76000000
open OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
set_option maxHeartbeats 125000000
set_option maxRecDepth 69000

open scoped Classical
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalEveryOrdinaryPatchAlongTheActualLoopHasTheSameReferenceAndDirectionalReadingAsTheLimit
open OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates
open OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining
open OriginalTheActualLocalTransportOnTheFiniteLoopPatchesGivesTheSameAtomChartEquations
open OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood
set_option maxHeartbeats 176000000
open OriginalTheTrueLocalGaugeActionsAroundAnEntireSupportGiveTheCompleteAtomEquations OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios
set_option maxHeartbeats 198000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEachRetainedCompactGaugeHasTheActualLoopEquationsAndTheSameAnchorActions

universe u

-- Reselect the physical tensors along the same map as the configurations.
-- The native reference, coefficient basis and cover chart stay fixed.
private theorem reindex_physical_rows
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R : ℝ) (A : ℕ → Fin 4 → Model 4 → V)
    (idx : ℕ → ℕ) (h : SameOriginalChartRows S x i R A) :
    SameOriginalChartRows S (fun n => x (idx n)) i R (fun n => A (idx n)) := by
  cases i with
  | inl a =>
    obtain ⟨r, H, hphys, hreg, hcoeff, hrow⟩ := h.2.2
    refine ⟨h.1, h.2.1, r, (fun n => H (idx n)), ?_, hreg, hcoeff, ?_⟩
    · exact fun n => hphys (idx n)
    · funext n
      exact congrFun hrow (idx n)
  | inr s =>
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro n
    obtain ⟨H, Y, Z, hphys, hconn, hleft, hbr, hrow⟩ := h.2.2.2 (idx n)
    exact ⟨H, Y, Z, hphys, hconn, hleft, hbr, hrow⟩

-- A singleton gives a lift. Membership of every other small lift follows
-- from validity on the ball, independently of this existential witness.
private theorem all_small_lifts_in_one_window
    {M : Type} [TopologicalSpace M] {J : Type}
    (Z : Set M) (U O : J → Set M)
    (valid : J → Set (Model 4)) (q : J → Model 4 → M)
    (B₂ : Set (Model 4))
    (hcover : ∀ p ∈ Z, ∃ j, p ∈ U j)
    (hinside : ∀ j, closure (U j) ⊆ O j)
    (hvalid : ∀ j, B₂ ⊆ valid j)
    (hlift : ∀ j (K : Set M), IsCompact K → K ⊆ closure (O j) →
      q j '' (valid j ∩ (q j ⁻¹' K)) = K)
    (p : M) (hp : p ∈ Z) :
    ∃ j, p ∈ O j ∧
      (∃ y ∈ valid j ∩ (q j ⁻¹' U j), q j y = p) ∧
      ∀ y ∈ B₂, q j y = p → y ∈ valid j ∩ (q j ⁻¹' U j) := by
  obtain ⟨j, hj⟩ := hcover p hp
  have ho : p ∈ O j := hinside j (subset_closure hj)
  have hs : ({p} : Set M) ⊆ closure (O j) :=
    singleton_subset_iff.mpr (subset_closure ho)
  have himage : p ∈ q j '' (valid j ∩ (q j ⁻¹' ({p} : Set M))) := by
    rw [hlift j {p} isCompact_singleton hs]
    exact mem_singleton p
  obtain ⟨y, hy, heq⟩ := himage
  refine ⟨j, ho, ⟨y, ⟨hy.1, ?_⟩, heq⟩, ?_⟩
  · exact show q j y ∈ U j from heq.symm ▸ hj
  · intro z hz hzp
    exact ⟨hvalid j hz, show q j z ∈ U j from hzp.symm ▸ hj⟩

-- Restrict once, then intersect countably many full-measure sets. The
-- equality delivered to the loop theorem is simultaneous in n and k.
private theorem restrict_physical_samples
    (X : Set (Model 4))
    (F A : ℕ → Fin 4 → Model 4 → V)
    (idx : ℕ → ℕ) (t : ℝ) (L : Model 4 ≃L[ℝ] Model 4)
    (α : Model 4 ≃ₜ Model 4) :
    let K := Metric.closedBall (0 : Model 4) (1 / 4 : ℝ)
    let e := S4StereographicMetric.basis
    X ⊆ Metric.ball (0 : Model 4) (1 / 8 : ℝ) →
    (∀ n, (∀ k, ContinuousOn (F n k) K) ∧
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict K,
        ∀ j, F n j z = t • ∑ k : Fin 4, (L (e j)) k • A n k (α z))) →
    (∀ n k, ContinuousOn (F (idx n) k) X) ∧
    (∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
      ∀ n j, F (idx n) j z = t • ∑ k : Fin 4, (L (e j)) k • A (idx n) k (α z)) := by
  intro K e hX hF
  have hsub : X ⊆ K :=
    hX.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num)))
  refine ⟨fun n k => ((hF (idx n)).1 k).mono hsub, ae_all_iff.mpr ?_⟩
  intro n
  exact (ae_mono (Measure.restrict_mono hsub le_rfl)) (hF (idx n)).2

-- The core sequence is already synchronized with ψ. Only the common
-- starting offset remains to be applied to its distance estimate.
private theorem offset_core_convergence
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p : ℕ → ActualCore S)
    (x : ℕ → S.Configuration) (ψ : ℕ → ℕ) (d : ℕ)
    (h : Tendsto (fun n => dist (actualCoreOf S (p n)) (x (ψ n))) atTop (𝓝 0)) :
    Tendsto (fun n => dist (actualCoreOf S (p (d + n))) (x (ψ (d + n)))) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => d + n) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans (Nat.le_add_left n d)
  exact h.comp hshift

theorem each_atom_supported_on_a_retained_core_has_the_true_loop_equations_and_cauchy_ratios_on_every_lift_of_a_selected_anchor :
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
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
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
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (p : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (D₀ : Set I) (ψ ϕ : ℕ → ℕ)
      (F : ↥D₀ → ℕ → Fin 4 → Model 4 → V) (u₀ : ↥D₀ → ℕ → Model 4 → SU2),
      let q := fun i => proj i ∘ α i
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun i (K : Set M) => ((α i) ⁻¹' valid i) ∩ (q i) ⁻¹' K
      let e := S4StereographicMetric.basis
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      (∀ n, (A₁ n).val.val = coreConnection S (p n)) →
      Tendsto (fun n => dist (actualCoreOf S (p n)) (x (ψ n))) atTop (𝓝 0) →
      (∀ i, SameOriginalChartRows S x i (R i) (A₀ i)) →
      (∀ i, 0 < t i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i)) →
      (∀ i (K : Set M), IsCompact K → K ⊆ closure (O i) →
        lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      (∀ i, B₂ ⊆ (α i) ⁻¹' valid i) →
      (∀ (i : ↥D₀) n,
        let K₀ := Metric.closedBall (0 : Model 4) (1 / 4 : ℝ)
        (∀ j, ContinuousOn (F i n j) K₀) ∧
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict K₀,
          ∀ j, F i n j z = t i.val • ∑ k : Fin 4, (L i.val (e j)) k • A₀ i.val n k (α i.val z))) →
      ∀ (X₀ : Atom S) (Z : Set M),
        (∀ a ∈ originalWholeLoopImage S X₀, a.val ∈ Z) →
        SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ Z →
        ∃ (d : ℕ) (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
          (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) ∧
          (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) ∧
          SameAtomChartEquations S X₀ (fun n => A₁ (d + n)) f ∧
          ∀ a : P, a.val ∈ Z → ∃ j : ↥D₀, a.val ∈ O j.val ∧
            ∀ y ∈ B₂, q j.val y = a.val → ∀ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
              Frame j.val (α j.val y) a B →
              ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (B w) = B (f n a w)) ∧
                CauchySeq (fun n => (u₀ j (ϕ (d + n)) y : Matrix2) * star (Q n)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame hgeom
    x p A₁ R A₀ L t α O D₀ ψ ϕ F u₀ q B₂ lifts e op
    hcore hdist hrows hscale hlifts hvalid hF X₀ Z hZ hwindows
  unfold SameActualCauchyWindows at hwindows
  obtain ⟨d, C₀, τ, hcover, hgeometry, _, _, f, Q, B, C₁, hgood, hcharts⟩ := hwindows
  let idx := fun n => ψ (d + n)
  let i := fun w : ↥C₀ => (τ w).val
  let X := fun w : ↥C₀ => lifts (i w) w.val
  have hHerm := fun n => (hgood n).1
  have hDet := fun n => (hgood n).2.1
  have hanchor :=
    all_small_lifts_in_one_window Z (fun w : ↥C₀ => w.val)
      (fun w => O (i w)) (fun w => (α (i w)) ⁻¹' valid (i w))
      (fun w => q (i w)) B₂ hcover
      (fun w => (hgeometry w).2.2.1)
      (fun w => hvalid (i w))
      (fun w K hK hsub => (hlifts (i w) K hK hsub).2)
  refine ⟨d, f, hHerm, hDet, ?_, ?_⟩
  · -- All input rows are evaluated at the same original sample idx n.
    let W := ULift.{u} ↥C₀
    let σ := fun w : W => i w.down
    let A := fun (w : W) n => F (τ w.down) (idx n)
    let A' := fun (j : I) n => A₀ j (idx n)
    have hX : ∀ w : ↥C₀, IsOpen (X w) ∧ X w ⊆ B₂ :=
      fun w => (hgeometry w).2.2.2
    have hsample := fun w : ↥C₀ =>
      restrict_physical_samples (X w) (F (τ w)) (A₀ (i w)) idx
        (t (i w)) (L (i w)) (α (i w)) (hX w).2 (hF (τ w))
    have hloop : ∀ a ∈ originalWholeLoopImage S X₀,
        ∃ w : W, ∃ y ∈ X w.down, q (σ w) y = a.val := by
      intro a ha
      obtain ⟨w, _, hy, _⟩ := hanchor a.val (hZ a ha)
      exact ⟨⟨w⟩, hy⟩
    refine the_actual_classical_windows_around_one_atom_satisfy_its_original_chart_equations
      S hgeom (fun n => x (idx n)) (fun n => p (d + n)) (fun n => A₁ (d + n))
      R A' L t α O (fun n => hcore (d + n))
      (offset_core_convergence S p x ψ d hdist)
      (fun j => reindex_physical_rows S x j (R j) (A₀ j) idx (hrows j))
      hscale hlifts X₀ W σ (fun w => X w.down)
      (fun w => Q w.down) A (fun w => B w.down) (fun w => C₁ w.down)
      f hloop (fun w => hX w.down) hHerm hDet ?_
      (fun w => (hsample w.down).1) (fun w => (hsample w.down).2) ?_ ?_
    · intro w n
      have hQ := (hcharts w.down).2.1 n
      exact ⟨hQ.1, fun z hz => (hQ.2 z hz).2⟩
    · intro w n k
      exact ((hcharts w.down).2.2.1 n k).2
    · intro w k
      exact ((hcharts w.down).2.2.2.1 k).2
  · -- The chosen window precedes the quantifier over lifts. At each
    -- lift, both conclusions use precisely its prescribed matrix sequence.
    intro a ha
    obtain ⟨w, ho, _, hall⟩ := hanchor a.val ha
    refine ⟨τ w, ho, ?_⟩
    intro y hy heq A hA
    have hyX : y ∈ X w := hall y hy heq
    refine ⟨fun n => Q w n y, ?_, (hcharts w).2.2.2.2 y hyX⟩
    intro n
    exact (((hcharts w).2.1 n).2 y hyX).2 a heq A hA

end KnotHolonomy.ProofExecution20261113.OriginalEachRetainedCompactGaugeHasTheActualLoopEquationsAndTheSameAnchorActions
