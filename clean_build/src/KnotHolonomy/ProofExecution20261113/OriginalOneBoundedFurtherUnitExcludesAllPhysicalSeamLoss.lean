import KnotHolonomy.ProofExecution20261113.OriginalArbitraryCofinalSeamsWithIdentityOutsideStillForceOneWorstUnit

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBoundedFurtherUnitExcludesAllPhysicalSeamLoss

universe u

theorem one_bounded_further_unit_excludes_all_physical_seam_loss :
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
      Tendsto (fun i => ∫ p in U (t (φ i)), F (y i) p ∂μ) atTop (𝓝 0) := by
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
  by_contra hres
  obtain ⟨σ, e, d, hσ, hd, hg⟩ :=
    OriginalArbitraryCofinalSeamsWithIdentityOutsideStillForceOneWorstUnit.arbitrary_cofinal_seams_with_identity_outside_still_force_one_worst_unit
      S hGeom hMeasured N φ x y X Y hφ hlarge hsmall hphys hrows hres
  obtain ⟨τ, C, hτ, hC⟩ := hbound σ e d hσ hd
  obtain ⟨i, hi⟩ := ((hg.comp hτ.tendsto_atTop).eventually (eventually_gt_atTop C)).exists
  exact (not_lt_of_ge (hC i)) hi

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
      Tendsto (fun i => ∫ p in U (t (φ i)), F (y i) p ∂μ) atTop (𝓝 0) := one_bounded_further_unit_excludes_all_physical_seam_loss.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBoundedFurtherUnitExcludesAllPhysicalSeamLoss
