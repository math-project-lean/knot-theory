import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSlotSuppliesTheTailFloorAndEveryOneStepLoss
import KnotHolonomy.ProofExecution20261113.OriginalOneDecreaseInTheAdjustedPhysicalTailChoosesTheUnitAndItsScale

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
open OriginalTheSamePhysicalSlotSuppliesTheTailFloorAndEveryOneStepLoss
open OriginalOneDecreaseInTheAdjustedPhysicalTailChoosesTheUnitAndItsScale
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalDropNeedsNeitherAnOverlapCoverNorARatioDenominator

universe u

theorem the_single_physical_drop_needs_neither_an_overlap_cover_nor_a_ratio_denominator :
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
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    S.GeometryConditions → Measured S →
    ∃ t₀ : ℕ, ∀ (x : S.Configuration) (X : T 1), Phys x X →
      let V := fun j : ℕ => ∫ p in U j, F x p ∂μ
      let u := fun (e : Bool) (j : ℕ) => ∫ p in W e j 0, F x p ∂μ
      ∀ (i : Fin (k+1)) (δ R : ℝ), 0 < δ →
      ENNReal.ofReal δ ≤ eLpNorm (x.val i) 2 (μ.restrict {p : P | R ≤ h p}) →
      ∀ (Y : Bool → Type u) [∀ e, MeasurableSpace (Y e)]
        (ν₀ : ∀ e, Measure (ℝ × Y e)) (a b : Bool → ℝ) (A₀ E₀ : ℝ)
        (r : ∀ e, Lp F₄ 2 (ν₀ e)),
      (∀ e, a e ≤ A₀) →
      (∀ e, ∀ᵐ p ∂ν₀ e, p.1 ∈ Icc (a e) (b e)) →
      (∀ e, (∫ p, (1 + p.1 - a e) * ‖r e p‖ ^ 2 ∂ν₀ e) ≤ 25 * E₀) →
      let Δ := fun (e : Bool) (j : ℕ) =>
        ∫ p in {p : ℝ × Y e | |p.1 - (j : ℝ)| ≤ 2}, ‖r e p‖ ^ 2 ∂ν₀ e
      ∀ (J t : ℕ) (l : ℝ),
      0 < l → t₀ ≤ J → J < t → (J : ℝ) ≤ R → A₀ + 1 < (J : ℝ) →
      2000 * l ^ 4 * E₀ < ((J : ℝ) - A₀ - 1) * δ ^ 2 → V t < δ ^ 2 / 2 →
      ∃ (j : ℕ) (e : Bool), J ≤ j ∧ j < t ∧ 0 < u e j ∧
        0 ≤ Δ e j ∧ l ^ 4 * Δ e j < u e j ∧ Δ e j < δ ^ 2 / (8 * l ^ 4) ∧
        let T := l / Real.sqrt (u e j)
        0 < T ∧ T ^ 2 * u e j = l ^ 2 ∧ T ^ 2 * Δ e j < 1 / l ^ 2 := by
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
  intro g m k A D T Phys h Emap W F U hGeom hMeasured
  obtain ⟨t₀, hphys⟩ :=
    the_same_physical_slot_supplies_the_tail_floor_and_every_one_step_loss
      S hGeom hMeasured
  refine ⟨t₀, ?_⟩
  intro x X hx V u i δ R hδ hlarge Y _ ν₀ a b A₀ E₀ r ha ht hw Δ
    J₁ t l hl hstart hJt hJR hA hgap hend
  obtain ⟨hfloor, hstep, _, _⟩ := hphys x X hx
  have hJ : δ ^ 2 ≤ V J₁ :=
    hfloor i δ R J₁ hδ hJR hlarge
  have hunit : ∀ j, J₁ ≤ j → j < t → ∃ e, V j ≤ 2 * u e j + V (j+1) := by
    intro j hj _
    exact hstep j (hstart.trans hj)
  exact one_decrease_in_the_adjusted_physical_tail_chooses_the_unit_and_its_scale
    Y ν₀ a b A₀ E₀ r ha ht hw V u J₁ t (δ ^ 2) l
    (pow_pos hδ 2) hl hJt hA hgap hJ hend hunit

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
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    S.GeometryConditions → Measured S →
    ∃ t₀ : ℕ, ∀ (x : S.Configuration) (X : T 1), Phys x X →
      let V := fun j : ℕ => ∫ p in U j, F x p ∂μ
      let u := fun (e : Bool) (j : ℕ) => ∫ p in W e j 0, F x p ∂μ
      ∀ (i : Fin (k+1)) (δ R : ℝ), 0 < δ →
      ENNReal.ofReal δ ≤ eLpNorm (x.val i) 2 (μ.restrict {p : P | R ≤ h p}) →
      ∀ (Y : Bool → Type u) [∀ e, MeasurableSpace (Y e)]
        (ν₀ : ∀ e, Measure (ℝ × Y e)) (a b : Bool → ℝ) (A₀ E₀ : ℝ)
        (r : ∀ e, Lp F₄ 2 (ν₀ e)),
      (∀ e, a e ≤ A₀) →
      (∀ e, ∀ᵐ p ∂ν₀ e, p.1 ∈ Icc (a e) (b e)) →
      (∀ e, (∫ p, (1 + p.1 - a e) * ‖r e p‖ ^ 2 ∂ν₀ e) ≤ 25 * E₀) →
      let Δ := fun (e : Bool) (j : ℕ) =>
        ∫ p in {p : ℝ × Y e | |p.1 - (j : ℝ)| ≤ 2}, ‖r e p‖ ^ 2 ∂ν₀ e
      ∀ (J t : ℕ) (l : ℝ),
      0 < l → t₀ ≤ J → J < t → (J : ℝ) ≤ R → A₀ + 1 < (J : ℝ) →
      2000 * l ^ 4 * E₀ < ((J : ℝ) - A₀ - 1) * δ ^ 2 → V t < δ ^ 2 / 2 →
      ∃ (j : ℕ) (e : Bool), J ≤ j ∧ j < t ∧ 0 < u e j ∧
        0 ≤ Δ e j ∧ l ^ 4 * Δ e j < u e j ∧ Δ e j < δ ^ 2 / (8 * l ^ 4) ∧
        let T := l / Real.sqrt (u e j)
        0 < T ∧ T ^ 2 * u e j = l ^ 2 ∧ T ^ 2 * Δ e j < 1 / l ^ 2 := the_single_physical_drop_needs_neither_an_overlap_cover_nor_a_ratio_denominator.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalDropNeedsNeitherAnOverlapCoverNorARatioDenominator
