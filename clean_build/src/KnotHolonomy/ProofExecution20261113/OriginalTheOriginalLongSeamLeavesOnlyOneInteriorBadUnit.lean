import KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalTailLossForcesOneEndWithBothResidualsSmall
import KnotHolonomy.ProofExecution20261113.OriginalOneBoundedFurtherUnitExcludesAllPhysicalSeamLoss

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalAWholePhysicalTailLossForcesOneEndWithBothResidualsSmall
open OriginalOneBoundedFurtherUnitExcludesAllPhysicalSeamLoss
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOriginalLongSeamLeavesOnlyOneInteriorBadUnit

universe u

theorem the_original_long_seam_leaves_only_one_interior_bad_unit :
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
    let g := S.metricData.metric
    let m := S.order
    let k := m-1
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let T := ASDAdjoint.CovariantTensor E
    let _N := fun p j => ASDDomains.Sobolev E J S.atlas g μ A D p j
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let op := fun (q : P) (b : ASDAdjoint.Fiber E q) =>
      (J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) q)).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) b)
    let v := fun (q : P) i => CovariantSobolev.metricFrame g q i
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    S.GeometryConditions → Measured S →
    ∀ (N φ : ℕ → ℕ) (x y : ℕ → S.Configuration) (X Y : ℕ → T 1), StrictMono φ →
      let L := fun n : ℕ => n+1
      let t := fun n => N n - L n - 3
      let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
      let q := fun n (s : ℝ) =>
        (∑ i ∈ Finset.range (L n), θ (s - ((t n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
      (∀ n, (∫ p in U (N n - L n - 4), F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
      (∀ i, Phys (x (φ i)) (X (φ i)) ∧ Phys (y i) (Y i)) →
      (∀ i j, ∀ᵐ p ∂μ, q (φ i) (h p) = 1 → deriv (q (φ i)) (h p) = 0 →
        op p (X (φ i) p (fun _ => v p j)) = op p (Y i p (fun _ => v p j))) →
      (∀ (σ : ℕ → ℕ) (e : Bool) (d : ℕ → ℕ), StrictMono σ →
        (∀ i, d i < L (φ (σ i))) →
        ∃ (τ : ℕ → ℕ) (C : ℝ), StrictMono τ ∧
          ∀ i, (L (φ (σ (τ i))) : ℝ)^2 *
            (∫ p in W e (t (φ (σ (τ i))) + d (τ i)) 0, F (y (σ (τ i))) p ∂μ) ≤ C) →
      ∀ (i : Fin (k+1)) (δ : ℝ) (R : ℕ → ℝ), 0 < δ → Tendsto R atTop atTop →
      (∀ n, ENNReal.ofReal δ ≤ eLpNorm ((y n).val i) 2 (μ.restrict {p : P | R n ≤ h p})) →
      ∀ (Z : Bool → Type u) [∀ e, MeasurableSpace (Z e)]
        (ν₀ : ∀ _n : ℕ, ∀ e, Measure (ℝ × Z e)) (a b : ℕ → Bool → ℝ) (A₀ E₀ : ℝ)
        (r : ∀ n e, Lp F₄ 2 (ν₀ n e)),
      (∀ n e, a n e ≤ A₀) →
      (∀ n e, ∀ᵐ p ∂ν₀ n e, p.1 ∈ Icc (a n e) (b n e)) →
      (∀ n e, (∫ p, (1 + p.1 - a n e) * ‖r n e p‖ ^ 2 ∂ν₀ n e) ≤ 25 * E₀) →
      let Δ := fun (n : ℕ) (e : Bool) (j : ℕ) =>
        ∫ p in {p : ℝ × Z e | |p.1 - (j : ℝ)| ≤ 2}, ‖r n e p‖ ^ 2 ∂ν₀ n e
      let u := fun (n : ℕ) (e : Bool) (j : ℕ) => ∫ p in W e j 0, F (y n) p ∂μ
      ∃ (e : Bool) (σ j : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧ Tendsto j atTop atTop ∧
        (∀ n, 3 ≤ j n ∧ A₀ + 3 < (j n : ℝ) ∧ j n < t (φ (σ n)) ∧ 0 < c n) ∧
        Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
        Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
        Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) := by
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
  intro μ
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
  intro g m k A D T _N Phys op v h Emap W F U hGeom hMeasured N φ x y X Y hφ L t θ q
    hlarge hsmall hphys hrows hbound
    i δ R hδ hR hloss Z _ ν₀ a b A₀ E₀ r ha hs hw Δ u
  have htail :=
    one_bounded_further_unit_excludes_all_physical_seam_loss
      S hGeom hMeasured N φ x y X Y hφ hlarge hsmall hphys hrows hbound
  have htime : ∀ n, n ≤ t n := by
    intro n
    have hn := hlarge n
    change n ≤ N n - L n - 3
    omega
  have ht : Tendsto (t ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun n => htime (φ n)) hφ.tendsto_atTop
  exact a_whole_physical_tail_loss_forces_one_end_with_both_residuals_small
    S hGeom hMeasured y Y (t ∘ φ) (fun n => (hphys n).2) ht htail
    i δ R hδ hR hloss Z ν₀ a b A₀ E₀ r ha hs hw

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
    let g := S.metricData.metric
    let m := S.order
    let k := m-1
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let T := ASDAdjoint.CovariantTensor E
    let _N := fun p j => ASDDomains.Sobolev E J S.atlas g μ A D p j
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let op := fun (q : P) (b : ASDAdjoint.Fiber E q) =>
      (J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) q)).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) b)
    let v := fun (q : P) i => CovariantSobolev.metricFrame g q i
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    S.GeometryConditions → Measured S →
    ∀ (N φ : ℕ → ℕ) (x y : ℕ → S.Configuration) (X Y : ℕ → T 1), StrictMono φ →
      let L := fun n : ℕ => n+1
      let t := fun n => N n - L n - 3
      let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
      let q := fun n (s : ℝ) =>
        (∑ i ∈ Finset.range (L n), θ (s - ((t n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
      (∀ n, (∫ p in U (N n - L n - 4), F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
      (∀ i, Phys (x (φ i)) (X (φ i)) ∧ Phys (y i) (Y i)) →
      (∀ i j, ∀ᵐ p ∂μ, q (φ i) (h p) = 1 → deriv (q (φ i)) (h p) = 0 →
        op p (X (φ i) p (fun _ => v p j)) = op p (Y i p (fun _ => v p j))) →
      (∀ (σ : ℕ → ℕ) (e : Bool) (d : ℕ → ℕ), StrictMono σ →
        (∀ i, d i < L (φ (σ i))) →
        ∃ (τ : ℕ → ℕ) (C : ℝ), StrictMono τ ∧
          ∀ i, (L (φ (σ (τ i))) : ℝ)^2 *
            (∫ p in W e (t (φ (σ (τ i))) + d (τ i)) 0, F (y (σ (τ i))) p ∂μ) ≤ C) →
      ∀ (i : Fin (k+1)) (δ : ℝ) (R : ℕ → ℝ), 0 < δ → Tendsto R atTop atTop →
      (∀ n, ENNReal.ofReal δ ≤ eLpNorm ((y n).val i) 2 (μ.restrict {p : P | R n ≤ h p})) →
      ∀ (Z : Bool → Type u) [∀ e, MeasurableSpace (Z e)]
        (ν₀ : ∀ _n : ℕ, ∀ e, Measure (ℝ × Z e)) (a b : ℕ → Bool → ℝ) (A₀ E₀ : ℝ)
        (r : ∀ n e, Lp F₄ 2 (ν₀ n e)),
      (∀ n e, a n e ≤ A₀) →
      (∀ n e, ∀ᵐ p ∂ν₀ n e, p.1 ∈ Icc (a n e) (b n e)) →
      (∀ n e, (∫ p, (1 + p.1 - a n e) * ‖r n e p‖ ^ 2 ∂ν₀ n e) ≤ 25 * E₀) →
      let Δ := fun (n : ℕ) (e : Bool) (j : ℕ) =>
        ∫ p in {p : ℝ × Z e | |p.1 - (j : ℝ)| ≤ 2}, ‖r n e p‖ ^ 2 ∂ν₀ n e
      let u := fun (n : ℕ) (e : Bool) (j : ℕ) => ∫ p in W e j 0, F (y n) p ∂μ
      ∃ (e : Bool) (σ j : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧ Tendsto j atTop atTop ∧
        (∀ n, 3 ≤ j n ∧ A₀ + 3 < (j n : ℝ) ∧ j n < t (φ (σ n)) ∧ 0 < c n) ∧
        Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
        Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
        Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) := the_original_long_seam_leaves_only_one_interior_bad_unit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOriginalLongSeamLeavesOnlyOneInteriorBadUnit
