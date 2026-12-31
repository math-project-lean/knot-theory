import KnotHolonomy.ProofExecution20261113.OriginalTheActualLongSeamAndItsExteriorCostOnlyOneWorstUnit
import KnotHolonomy.ProofExecution20261113.OriginalAnyNonvanishingPhysicalSeamForcesQuadraticSingleUnitBlowup
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothTimeRampHasAllTheActualShiftedPlateaus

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

namespace KnotHolonomy.ProofExecution20261113.OriginalArbitraryCofinalSeamsWithIdentityOutsideStillForceOneWorstUnit

universe u

open private singleUnitGrowth from
  KnotHolonomy.ProofExecution20261113.OriginalAnyNonvanishingPhysicalSeamForcesQuadraticSingleUnitBlowup

private theorem rampExterior
    (t L : ℕ) (hL : 0 < L) :
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun s : ℝ =>
      (∑ i ∈ Finset.range L, θ (s - ((t : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    ∀ s : ℝ, ((t + L : ℕ) : ℝ) - 1 / 4 < s →
      q s = 1 ∧ deriv q s = 0 := by
  intro θ q s hs
  have plateau : ∀ r : ℝ, (t : ℝ) + (L : ℝ) - 1 + 3 / 8 ≤ r → q r = 1 :=
    (OriginalOneSmoothTimeRampHasAllTheActualShiftedPlateaus.one_smooth_time_ramp_has_all_the_actual_shifted_plateaus
      t L hL).2.2.2.2.1
  rw [Nat.cast_add] at hs
  have hlt : (t : ℝ) + (L : ℝ) - 1 + 3 / 8 < s := by linarith only [hs]
  have he : q =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hlt] with r hr
    exact plateau r hr.le
  exact ⟨plateau s hlt.le, he.deriv_eq.trans (deriv_const _ _)⟩

private theorem exteriorLimit
    {P : Type*} [MeasurableSpace P] (μ : Measure P) (h : P → ℝ)
    (N L : ℕ → ℕ) (f : ℕ → P → ℝ)
    (hint : ∀ n, Integrable (f n) μ)
    (hn : ∀ n p, 0 ≤ f n p)
    (hsmall : ∀ n, (∫ p in {p | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p},
      f n p ∂μ) ≤ (1/4 : ℝ)^n) :
    Tendsto (fun n => ∫ p in {p | ((N n - L n - 3 + L n : ℕ) : ℝ) ≤ h p},
      f n p ∂μ) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (1/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n => integral_nonneg (hn n)) ?_
  intro n
  have hle : N n - L n - 4 ≤ N n - L n - 3 + L n := by omega
  have hpos : 0 ≤ᵐ[μ] f n := Eventually.of_forall (hn n)
  refine le_trans ?_ (hsmall n)
  apply setIntegral_mono_set (hint n).integrableOn (ae_restrict_of_ae hpos)
  refine Eventually.of_forall fun p hp => ?_
  change ((N n - L n - 3 + L n : ℕ) : ℝ) ≤ h p at hp
  change ((N n - L n - 4 : ℕ) : ℝ) ≤ h p
  exact le_trans (Nat.cast_le.mpr hle) hp

private theorem relativeWorstUnit
    (t L : ℕ → ℕ) (a c : ℕ → ℝ) (b : Bool → ℕ → ℕ → ℝ)
    (hl : Tendsto L atTop atTop)
    (hn : ∀ n, 0 ≤ a n)
    (ha : ¬ Tendsto a atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ∃ (e : Bool) (s : ℕ),
      t n ≤ s ∧ s < t n + L n ∧
        a n ≤ 2 * (L n : ℝ) * b e n s + c n) :
    ∃ (σ : ℕ → ℕ) (e : Bool) (d : ℕ → ℕ), StrictMono σ ∧
      (∀ i, d i < L (σ i)) ∧
      Tendsto (fun i => (L (σ i) : ℝ)^2 * b e (σ i) (t (σ i) + d i)) atTop atTop := by
  obtain ⟨σ, e, s, hσ, bounds, hg⟩ := singleUnitGrowth t L a c b hl hn ha hc hs
  let d := fun i => s i - t (σ i)
  refine ⟨σ, e, d, hσ, ?_, ?_⟩
  · intro i
    obtain ⟨h₁, h₂⟩ := bounds i
    dsimp only [d]
    omega
  · refine hg.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [d]
    rw [Nat.add_sub_of_le (bounds i).1]

theorem arbitrary_cofinal_seams_with_identity_outside_still_force_one_worst_unit :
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
      ¬ Tendsto (fun i => ∫ p in U (t (φ i)), F (y i) p ∂μ) atTop (𝓝 0) →
      ∃ (σ : ℕ → ℕ) (e : Bool) (d : ℕ → ℕ), StrictMono σ ∧
        (∀ i, d i < L (φ (σ i))) ∧
        Tendsto (fun i => (L (φ (σ i)) : ℝ)^2 *
          (∫ p in W e (t (φ (σ i)) + d i) 0, F (y (σ i)) p ∂μ)) atTop atTop := by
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
    hlarge hsmall hphys hrows hres
  obtain ⟨t₀, hseam⟩ :=
    OriginalTheActualLongSeamAndItsExteriorCostOnlyOneWorstUnit.the_actual_long_seam_and_its_exterior_cost_only_one_worst_unit
      S hGeom hMeasured
  have hc : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have rows (i : ℕ) (j : Fin 4) :
      ∀ᵐ p ∂μ.restrict {p : P | ((t (φ i) + L (φ i) : ℕ) : ℝ) - 1/4 < h p},
        op p (X (φ i) p (fun _ => v p j)) = op p (Y i p (fun _ => v p j)) := by
    apply (ae_restrict_iff' (isOpen_lt continuous_const hc).measurableSet).mpr
    filter_upwards [hrows i j] with p hp
    intro hgt
    obtain ⟨hone, hzero⟩ := rampExterior (t (φ i)) (L (φ i)) (Nat.succ_pos _) (h p) hgt
    exact hp hone hzero
  have hint (z : S.Configuration) (j : Fin (k+1)) :
      Integrable (fun p : P => ‖z.val j p‖ ^ 2) μ :=
    (Lp.memLp (z.val j)).norm.integrable_sq
  have energy (n : ℕ) : Integrable (F (x n)) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hint (x n) j)
  have pos (z : S.Configuration) (p : P) : 0 ≤ F z p :=
    Finset.sum_nonneg fun j _ => sq_nonneg ‖z.val j p‖
  have hext : Tendsto (fun n => ∫ p in U (t n + L n), F (x n) p ∂μ) atTop (𝓝 0) :=
    exteriorLimit μ h N L (fun n => F (x n)) energy (fun n => pos (x n)) hsmall
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    change n ≤ N n - L n - 3
    have hn := hlarge n
    omega
  have hl : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  refine relativeWorstUnit (fun i => t (φ i)) (fun i => L (φ i))
    (fun i => ∫ p in U (t (φ i)), F (y i) p ∂μ)
    (fun i => ∫ p in U (t (φ i) + L (φ i)), F (x (φ i)) p ∂μ)
    (fun e i s => ∫ p in W e s 0, F (y i) p ∂μ)
    (hl.comp hφ.tendsto_atTop) (fun i => integral_nonneg (pos (y i))) hres
    (hext.comp hφ.tendsto_atTop) ?_
  filter_upwards [(ht.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop t₀)] with i hi
  exact (hseam (t (φ i)) (L (φ i)) hi (Nat.succ_pos _) (x (φ i)) (y i) (X (φ i)) (Y i)
    (hphys i).1 (hphys i).2 (rows i)).2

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
      ¬ Tendsto (fun i => ∫ p in U (t (φ i)), F (y i) p ∂μ) atTop (𝓝 0) →
      ∃ (σ : ℕ → ℕ) (e : Bool) (d : ℕ → ℕ), StrictMono σ ∧
        (∀ i, d i < L (φ (σ i))) ∧
        Tendsto (fun i => (L (φ (σ i)) : ℝ)^2 *
          (∫ p in W e (t (φ (σ i)) + d i) 0, F (y (σ i)) p ∂μ)) atTop atTop := arbitrary_cofinal_seams_with_identity_outside_still_force_one_worst_unit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalArbitraryCofinalSeamsWithIdentityOutsideStillForceOneWorstUnit
