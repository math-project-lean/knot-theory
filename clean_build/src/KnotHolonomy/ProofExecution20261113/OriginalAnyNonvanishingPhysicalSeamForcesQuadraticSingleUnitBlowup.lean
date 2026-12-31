import KnotHolonomy.ProofExecution20261113.OriginalTheActualLongSeamAndItsExteriorCostOnlyOneWorstUnit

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAnyNonvanishingPhysicalSeamForcesQuadraticSingleUnitBlowup

universe u

private theorem residualMass
    (a : ℕ → ℝ) (hn : ∀ n, 0 ≤ a n)
    (ha : ¬ Tendsto a atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ a n := by
  by_contra h
  apply ha
  refine tendsto_order.2 ⟨fun _ hx => Eventually.of_forall fun n =>
    lt_of_lt_of_le hx (hn n), ?_⟩
  intro δ hδ
  have hf : ¬ ∃ᶠ n in atTop, δ ≤ a n := fun he => h ⟨δ, hδ, he⟩
  exact (not_frequently.mp hf).mono fun _ he => lt_of_not_ge he

private theorem singleUnitGrowth
    (t L : ℕ → ℕ) (a c : ℕ → ℝ) (b : Bool → ℕ → ℕ → ℝ)
    (hl : Tendsto L atTop atTop)
    (hn : ∀ n, 0 ≤ a n)
    (ha : ¬ Tendsto a atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ∃ (e : Bool) (s : ℕ),
      t n ≤ s ∧ s < t n + L n ∧
        a n ≤ 2 * (L n : ℝ) * b e n s + c n) :
    ∃ (σ : ℕ → ℕ) (e : Bool) (s : ℕ → ℕ), StrictMono σ ∧
      (∀ n, t (σ n) ≤ s n ∧ s n < t (σ n) + L (σ n)) ∧
      Tendsto (fun n => (L (σ n) : ℝ)^2 * b e (σ n) (s n)) atTop atTop := by
  obtain ⟨δ, hδ, hres⟩ := residualMass a hn ha
  have hsmall : ∀ᶠ n in atTop, c n < δ/2 :=
    (tendsto_order.1 hc).2 _ (half_pos hδ)
  let Good (e : Bool) (n : ℕ) := ∃ s : ℕ, t n ≤ s ∧ s < t n + L n ∧
    δ/4 ≤ (L n : ℝ) * b e n s
  have hgood : ∃ᶠ n in atTop, ∃ e, Good e n := by
    refine (hres.and_eventually (hsmall.and hs)).mono ?_
    rintro n ⟨ha', hc', e, s, hs₁, hs₂, hb⟩
    refine ⟨e, s, hs₁, hs₂, ?_⟩
    linarith only [ha', hc', hb]
  obtain ⟨e, he⟩ := (frequently_exists (p := Good)).mp hgood
  obtain ⟨σ, hσ, hσe⟩ := extraction_of_frequently_atTop he
  unfold Good at hσe
  let s : ℕ → ℕ := fun n => Classical.choose (hσe n)
  have spec (n : ℕ) : t (σ n) ≤ s n ∧ s n < t (σ n) + L (σ n) ∧
      δ/4 ≤ (L (σ n) : ℝ) * b e (σ n) (s n) :=
    Classical.choose_spec (hσe n)
  refine ⟨σ, e, s, hσ, fun n => ⟨(spec n).1, (spec n).2.1⟩, ?_⟩
  have hn' : Tendsto (fun n => (L (σ n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hl.comp hσ.tendsto_atTop)
  have lower : Tendsto (fun n => (L (σ n) : ℝ) * (δ/4)) atTop atTop :=
    hn'.atTop_mul_const (by positivity : 0 < δ/4)
  refine tendsto_atTop_mono (fun n => ?_) lower
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (spec n).2.2 (Nat.cast_nonneg _)

theorem any_nonvanishing_physical_seam_forces_quadratic_single_unit_blowup :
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
    ∀ (t : ℕ → ℕ) (x y : ℕ → S.Configuration) (X Y : ℕ → T 1),
      let L := fun n : ℕ => n+1
      Tendsto t atTop atTop →
      (∀ n, Phys (x n) (X n) ∧ Phys (y n) (Y n)) →
      (∀ n i, ∀ᵐ p ∂μ.restrict {p : P | ((t n + L n : ℕ) : ℝ) - 1/4 < h p},
        op p (X n p (fun _ => v p i)) = op p (Y n p (fun _ => v p i))) →
      Tendsto (fun n => ∫ p in U (t n + L n), F (x n) p ∂μ) atTop (𝓝 0) →
      ¬ Tendsto (fun n => ∫ p in U (t n), F (y n) p ∂μ) atTop (𝓝 0) →
      ∃ (σ : ℕ → ℕ) (e : Bool) (s : ℕ → ℕ), StrictMono σ ∧
        (∀ n, t (σ n) ≤ s n ∧ s n < t (σ n) + L (σ n)) ∧
        Tendsto (fun n => (L (σ n) : ℝ)^2 *
          (∫ p in W e (s n) 0, F (y (σ n)) p ∂μ)) atTop atTop := by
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
  intro g m k A D T _N Phys op v h Emap W F U hGeom hMeasured t x y X Y L ht hphys hrows hext hres
  obtain ⟨t₀, hseam⟩ :=
    OriginalTheActualLongSeamAndItsExteriorCostOnlyOneWorstUnit.the_actual_long_seam_and_its_exterior_cost_only_one_worst_unit
      S hGeom hMeasured
  have hl : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  refine singleUnitGrowth t L
    (fun n => ∫ p in U (t n), F (y n) p ∂μ)
    (fun n => ∫ p in U (t n + L n), F (x n) p ∂μ)
    (fun e n s => ∫ p in W e s 0, F (y n) p ∂μ)
    hl ?_ hres hext ?_
  · intro n
    apply integral_nonneg
    intro p
    exact Finset.sum_nonneg fun j _ => sq_nonneg ‖(y n).val j p‖
  · filter_upwards [ht.eventually (eventually_ge_atTop t₀)] with n hn
    exact (hseam (t n) (L n) hn (Nat.succ_pos n) (x n) (y n) (X n) (Y n)
      (hphys n).1 (hphys n).2 (hrows n)).2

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
    ∀ (t : ℕ → ℕ) (x y : ℕ → S.Configuration) (X Y : ℕ → T 1),
      let L := fun n : ℕ => n+1
      Tendsto t atTop atTop →
      (∀ n, Phys (x n) (X n) ∧ Phys (y n) (Y n)) →
      (∀ n i, ∀ᵐ p ∂μ.restrict {p : P | ((t n + L n : ℕ) : ℝ) - 1/4 < h p},
        op p (X n p (fun _ => v p i)) = op p (Y n p (fun _ => v p i))) →
      Tendsto (fun n => ∫ p in U (t n + L n), F (x n) p ∂μ) atTop (𝓝 0) →
      ¬ Tendsto (fun n => ∫ p in U (t n), F (y n) p ∂μ) atTop (𝓝 0) →
      ∃ (σ : ℕ → ℕ) (e : Bool) (s : ℕ → ℕ), StrictMono σ ∧
        (∀ n, t (σ n) ≤ s n ∧ s n < t (σ n) + L (σ n)) ∧
        Tendsto (fun n => (L (σ n) : ℝ)^2 *
          (∫ p in W e (s n) 0, F (y (σ n)) p ∂μ)) atTop atTop := any_nonvanishing_physical_seam_forces_quadratic_single_unit_blowup.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnyNonvanishingPhysicalSeamForcesQuadraticSingleUnitBlowup
