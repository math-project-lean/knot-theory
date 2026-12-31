import KnotHolonomy.ProofExecution20261113.OriginalEveryActualEscapeSelectsOneCommonWindowWithTwoVanishingResiduals
import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameShiftAndCoefficientLeaveOneInescapablePhysicalPoint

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
open OriginalEveryActualEscapeSelectsOneCommonWindowWithTwoVanishingResiduals
open OriginalTheVerySameShiftAndCoefficientLeaveOneInescapablePhysicalPoint
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalBothEscapeLocationsConcentrateAtTheSameTranslatedPhysicalPoint

universe u

theorem both_escape_locations_concentrate_at_the_same_translated_physical_point :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν →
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
    let Uend := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ Uend e ∧ 5/2 < h p ∧ h p < 129/32}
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
        (∀ n, 3 ≤ j n ∧ j n < N (φ (σ n)) - 3 ∧ 0 < c n) ∧
        ((∀ n, j n < t (φ (σ n))) ∨
          (∀ n, t (φ (σ n)) ≤ j n ∧ c n = (L (φ (σ n)) : ℝ))) ∧
        Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
        Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
        Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) ∧
      ∃ (f : ℕ → OpenPartialHomeomorph P P) (y' : ℕ → S.Configuration) (B : ℕ → T 1),
        (∀ n : ℕ,
        let a := ((j n - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        (f n).source = Uend e ∧ (f n).target = {q | q ∈ Uend e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
        (∀ q ∈ Uend e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ Uend e, h (f n q) = h q + a) ∧
        (let push : P → P := by classical exact (Uend e).piecewise (f n) id
         MeasurePreserving push (μ.restrict (Uend e)) (μ.restrict (f n).target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (j n) l))) ∧
        Phys (y' n) (B n) ∧
        (∀ p ∈ mid e, B n p =
          c n • originalActualAdjointTensorPullback E J e (f n) (Y (σ n)) p) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
          ‖(y' n).val j q‖ = c n * ‖(y (σ n)).val j (f n q)‖) ∧
        (∫ p in W e 3 0, F (y' n) p ∂μ) =
          (c n)^2 * (∫ p in W e (j n) 0, F (y (σ n)) p ∂μ) ∧
        (∀ p ∈ mid e, (j n : ℝ) - 1/2 < h (f n p) ∧
          h (f n p) < (j n : ℝ) + 1 + 1/32) ∧
        (∀ b : ℕ, j n < b → ∀ p ∈ mid e, h (f n p) < (b : ℝ) + 1/8)) ∧
        ∃ (x₀ : Completion.Ambient disk) (τ : ℕ → ℕ),
        x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
        StrictMono τ ∧
        ∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (τ (ρ m))).val j p - (y' (τ (ρ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε) := by
  classical
  intro K disk ν omega S hν G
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
  intro g m k A D T _N Phys op v h Emap W F U Uend mid hGeom hMeasured N φ x y X Y hφ L t θ q
    hlarge hsmall hphys hrows
    i δ R hδ hR hloss Z _ ν₀ a b A₀ E₀ r ha hs hw Δ u
  obtain ⟨e, σ, j, c, hσ, hj, hloc, hside, hmass, hraw, hscaled⟩ :=
    every_actual_escape_selects_one_common_window_with_two_vanishing_residuals
      S hGeom hMeasured N φ x y X Y hφ hlarge hsmall hphys hrows
      i δ R hδ hR hloss Z ν₀ a b A₀ E₀ r ha hs hw
  refine ⟨e, σ, j, c, hσ, hj, hloc, hside, hmass, hraw, hscaled, ?_⟩
  exact the_very_same_shift_and_coefficient_leave_one_inescapable_physical_point
    S hν hGeom hMeasured e j c (y ∘ σ) (Y ∘ σ)
    (fun n => ⟨(hloc n).1, (hloc n).2.2, (hphys (σ n)).2⟩) hmass

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν →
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
    let Uend := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ Uend e ∧ 5/2 < h p ∧ h p < 129/32}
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
        (∀ n, 3 ≤ j n ∧ j n < N (φ (σ n)) - 3 ∧ 0 < c n) ∧
        ((∀ n, j n < t (φ (σ n))) ∨
          (∀ n, t (φ (σ n)) ≤ j n ∧ c n = (L (φ (σ n)) : ℝ))) ∧
        Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
        Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
        Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) ∧
      ∃ (f : ℕ → OpenPartialHomeomorph P P) (y' : ℕ → S.Configuration) (B : ℕ → T 1),
        (∀ n : ℕ,
        let a := ((j n - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        (f n).source = Uend e ∧ (f n).target = {q | q ∈ Uend e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
        (∀ q ∈ Uend e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ Uend e, h (f n q) = h q + a) ∧
        (let push : P → P := by classical exact (Uend e).piecewise (f n) id
         MeasurePreserving push (μ.restrict (Uend e)) (μ.restrict (f n).target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (j n) l))) ∧
        Phys (y' n) (B n) ∧
        (∀ p ∈ mid e, B n p =
          c n • originalActualAdjointTensorPullback E J e (f n) (Y (σ n)) p) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
          ‖(y' n).val j q‖ = c n * ‖(y (σ n)).val j (f n q)‖) ∧
        (∫ p in W e 3 0, F (y' n) p ∂μ) =
          (c n)^2 * (∫ p in W e (j n) 0, F (y (σ n)) p ∂μ) ∧
        (∀ p ∈ mid e, (j n : ℝ) - 1/2 < h (f n p) ∧
          h (f n p) < (j n : ℝ) + 1 + 1/32) ∧
        (∀ b : ℕ, j n < b → ∀ p ∈ mid e, h (f n p) < (b : ℝ) + 1/8)) ∧
        ∃ (x₀ : Completion.Ambient disk) (τ : ℕ → ℕ),
        x₀ ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x₀ ∈ Set.Icc 3 4 ∧
        StrictMono τ ∧
        ∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (τ (ρ m))).val j p - (y' (τ (ρ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε) := both_escape_locations_concentrate_at_the_same_translated_physical_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothEscapeLocationsConcentrateAtTheSameTranslatedPhysicalPoint
