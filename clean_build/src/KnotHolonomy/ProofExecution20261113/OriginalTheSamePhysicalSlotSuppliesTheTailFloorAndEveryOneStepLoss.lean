import KnotHolonomy.ProofExecution20261113.OriginalTheActualLongSeamAndItsExteriorCostOnlyOneWorstUnit
import KnotHolonomy.ProofExecution20261113.OriginalTheSameBadPointExcludesEvenOneFurtherLocalJetLimit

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
open OriginalTheActualLongSeamAndItsExteriorCostOnlyOneWorstUnit
open OriginalTheSameBadPointExcludesEvenOneFurtherLocalJetLimit
open OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets
open private slotIntegral from KnotHolonomy.ProofExecution20261113.OriginalTheSameBadPointExcludesEvenOneFurtherLocalJetLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSlotSuppliesTheTailFloorAndEveryOneStepLoss

universe u

/-- Work in the restricted measure itself. The representative chosen by
toLp can differ on a null set from the original physical slot. -/
private theorem restrictedSlotFloor
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : P → H) (hf : MemLp f 2 μ)
    (s t : Set P) (hst : s ⊆ t)
    (δ : ℝ) (hδ : 0 < δ)
    (hlower : ENNReal.ofReal δ ≤ eLpNorm f 2 (μ.restrict s)) :
    δ ^ 2 ≤ ∫ p in t, ‖f p‖ ^ 2 ∂μ := by
  have hμ : μ.restrict s ≤ μ.restrict t :=
    Measure.restrict_mono hst le_rfl
  have hlower' : ENNReal.ofReal δ ≤ eLpNorm f 2 (μ.restrict t) :=
    hlower.trans (eLpNorm_mono_measure f hμ)
  have ht : MemLp f 2 (μ.restrict t) :=
    hf.mono_measure Measure.restrict_le_self
  let a : Lp H 2 (μ.restrict t) := ht.toLp f
  have ha : ⇑a =ᵐ[μ.restrict t] f := ht.coeFn_toLp
  have hnorm : δ ≤ ‖a‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae ha]
    calc
      δ = (ENNReal.ofReal δ).toReal := (ENNReal.toReal_ofReal hδ.le).symm
      _ ≤ (eLpNorm f 2 (μ.restrict t)).toReal :=
        ENNReal.toReal_mono ht.eLpNorm_lt_top.ne hlower'
  calc
    δ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hδ.le hnorm 2
    _ = ∫ p, ‖a p‖ ^ 2 ∂μ.restrict t := (slotIntegral a).symm
    _ = ∫ p in t, ‖f p‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ha] with p hp
      rw [hp]

/-- The energy used for the tail is the sum over *all* slots. Only
one summand needs a lower bound, and no constant depends on the order. -/
private theorem slotToTotalEnergy
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : P → H) (hf : MemLp f 2 μ)
    (F : P → ℝ) (hF : Integrable F μ)
    (hdom : ∀ p, ‖f p‖ ^ 2 ≤ F p)
    (h : P → ℝ) (δ R : ℝ) (j : ℕ)
    (hδ : 0 < δ) (hj : (j : ℝ) ≤ R)
    (hslot : ENNReal.ofReal δ ≤ eLpNorm f 2 (μ.restrict {p | R ≤ h p})) :
    δ ^ 2 ≤ ∫ p in {p | (j : ℝ) ≤ h p}, F p ∂μ := by
  let s := {p | R ≤ h p}
  let t := {p | (j : ℝ) ≤ h p}
  have hst : s ⊆ t := by
    intro p hp
    exact hj.trans hp
  have hsq : Integrable (fun p => ‖f p‖ ^ 2) μ :=
    hf.norm.integrable_sq
  calc
    δ ^ 2 ≤ ∫ p in t, ‖f p‖ ^ 2 ∂μ :=
      restrictedSlotFloor f hf s t hst δ hδ hslot
    _ ≤ ∫ p in t, F p ∂μ :=
      integral_mono hsq.integrableOn hF.integrableOn hdom

/-- Enlarging the height threshold shrinks the set. This also applies
below the first threshold at which the geometric seam lemma is valid. -/
private theorem tailOrder
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (F : P → ℝ) (hF : Integrable F μ)
    (hpos : ∀ p, 0 ≤ F p) (h : P → ℝ) :
    let V := fun j : ℕ => ∫ p in {p | (j : ℝ) ≤ h p}, F p ∂μ
    Antitone V ∧ (∀ j, 0 ≤ V j) := by
  intro V
  constructor
  · intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hsub : {p | (j : ℝ) ≤ h p} ⊆ {p | (i : ℝ) ≤ h p} := by
      intro p hp
      exact hij'.trans hp
    exact setIntegral_mono_set hF.integrableOn
      (Eventually.of_forall hpos)
      (Eventually.of_forall fun _ hp => hsub hp)
  · intro j
    exact integral_nonneg hpos

/-- In a length-one interval the worst index must be the starting
index. There is still a genuine choice of the end, made separately
for every index. -/
private theorem unitAtStart
    (V : ℕ → ℝ) (u : Bool → ℕ → ℝ) (j : ℕ)
    (h : ∃ (e : Bool) (s : ℕ), j ≤ s ∧ s < j + 1 ∧
      V j ≤ 2 * ((1 : ℕ) : ℝ) * u e s + V (j+1)) :
    ∃ e : Bool, V j ≤ 2 * u e j + V (j+1) := by
  obtain ⟨e, s, hjs, hsj, hw⟩ := h
  have hs : s = j := le_antisymm (Nat.le_of_lt_succ hsj) hjs
  refine ⟨e, ?_⟩
  simpa only [hs, Nat.cast_one, mul_one] using hw

theorem the_same_physical_slot_supplies_the_tail_floor_and_every_one_step_loss :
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
      (∀ (i : Fin (k+1)) (δ R : ℝ) (j : ℕ), 0 < δ → (j : ℝ) ≤ R →
        ENNReal.ofReal δ ≤ eLpNorm (x.val i) 2 (μ.restrict {p : P | R ≤ h p}) →
        δ ^ 2 ≤ V j) ∧
      (∀ j : ℕ, t₀ ≤ j → ∃ e : Bool, V j ≤ 2 * u e j + V (j+1)) ∧
      Antitone V ∧ (∀ j, 0 ≤ V j) := by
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
  have energy :=
    (one_real_end_and_one_uniform_plateau_preserve_the_whole_core_strip_and_control_every_native_slot
      S hGeom hMeasured).2.1
  obtain ⟨t₀, seam⟩ :=
    the_actual_long_seam_and_its_exterior_cost_only_one_worst_unit
      S hGeom hMeasured
  refine ⟨t₀, ?_⟩
  intro x X hphys V u
  have hF : Integrable (F x) μ := (energy x).1
  have hpos (p : P) : 0 ≤ F x p :=
    Finset.sum_nonneg fun i _ => sq_nonneg ‖x.val i p‖
  have hslot (i : Fin (k+1)) (p : P) :
      ‖x.val i p‖ ^ 2 ≤ F x p := by
    exact Finset.single_le_sum
      (f := fun j : Fin (k+1) => ‖x.val j p‖ ^ 2)
      (fun j _ => sq_nonneg ‖x.val j p‖)
      (Finset.mem_univ i)
  refine ⟨?_, ?_, tailOrder (F x) hF hpos h⟩
  · intro i δ R j hδ hj hlarge
    exact slotToTotalEnergy (x.val i) (Lp.memLp (x.val i))
      (F x) hF (hslot i) h δ R j hδ hj hlarge
  · intro j hj
    apply unitAtStart V u j
    exact (seam j 1 hj Nat.zero_lt_one x x X X hphys hphys
      (fun _ => Eventually.of_forall fun _ => rfl)).2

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
      (∀ (i : Fin (k+1)) (δ R : ℝ) (j : ℕ), 0 < δ → (j : ℝ) ≤ R →
        ENNReal.ofReal δ ≤ eLpNorm (x.val i) 2 (μ.restrict {p : P | R ≤ h p}) →
        δ ^ 2 ≤ V j) ∧
      (∀ j : ℕ, t₀ ≤ j → ∃ e : Bool, V j ≤ 2 * u e j + V (j+1)) ∧
      Antitone V ∧ (∀ j, 0 ≤ V j) := the_same_physical_slot_supplies_the_tail_floor_and_every_one_step_loss.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSlotSuppliesTheTailFloorAndEveryOneStepLoss
