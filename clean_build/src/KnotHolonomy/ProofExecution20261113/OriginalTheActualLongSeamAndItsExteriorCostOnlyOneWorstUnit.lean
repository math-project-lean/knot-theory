import KnotHolonomy.ProofExecution20261113.OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets
import KnotHolonomy.ProofExecution20261113.OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualLongSeamAndItsExteriorCostOnlyOneWorstUnit

universe u

private theorem twoEndsOneStep
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (h : P → ℝ) (side : P → Bool) (f : P → ℝ) (hf : Integrable f μ)
    (U : ℕ → Set P) (W : Bool → ℕ → Set P)
    (hU : ∀ t, U t = {p : P | (t : ℝ) ≤ h p})
    (mU : ∀ t, MeasurableSet (U t))
    (s : ℕ)
    (hW : ∀ e, MeasurableSet (W e s) ∧
      W e s = {p : P | (s : ℝ) ≤ h p ∧ h p < ((s+1 : ℕ) : ℝ)} ∩
        {p | side p = e}) :
    (∫ p in U s, f p ∂μ) =
      (∫ p in W false s, f p ∂μ) + (∫ p in W true s, f p ∂μ) +
      (∫ p in U (s+1), f p ∂μ) := by
  let B := {p : P | (s : ℝ) ≤ h p ∧ h p < ((s+1 : ℕ) : ℝ)}
  have left : W false s = B ∩ {p | side p = false} := (hW false).2
  have right : W true s = B ∩ {p | side p = true} := (hW true).2
  have sides : W false s ∪ W true s = B := by
    rw [left, right]
    ext p
    constructor
    · rintro (hp | hp)
      · exact hp.1
      · exact hp.1
    · intro hp
      cases hs : side p with
      | false => exact Or.inl ⟨hp, hs⟩
      | true => exact Or.inr ⟨hp, hs⟩
  have disj : Disjoint (W false s) (W true s) := by
    rw [left, right]
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    have hf' : side p = false := hp.2
    have ht' : side p = true := hq.2
    exact Bool.false_ne_true (hf'.symm.trans ht')
  have slice :
      (∫ p in B, f p ∂μ) =
        (∫ p in W false s, f p ∂μ) + (∫ p in W true s, f p ∂μ) := by
    rw [← sides]
    exact setIntegral_union disj (hW true).1 hf.integrableOn hf.integrableOn
  have split : U s = B ∪ U (s+1) := by
    rw [hU s, hU (s+1)]
    ext p
    constructor
    · intro hp
      rcases lt_or_ge (h p) ((s+1 : ℕ) : ℝ) with hlo | hhi
      · exact Or.inl ⟨hp, hlo⟩
      · exact Or.inr hhi
    · rintro (hp | hp)
      · exact hp.1
      · have hs : (s : ℝ) ≤ ((s+1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ s
        exact hs.trans hp
  have sep : Disjoint B (U (s+1)) := by
    rw [hU (s+1)]
    exact Set.disjoint_left.mpr fun _ hp hq => (not_lt.mpr hq) hp.2
  rw [split, ← slice]
  exact setIntegral_union sep (mU _) hf.integrableOn hf.integrableOn

private theorem oneStepChoice
    (a : ℕ → ℝ) (b : Bool → ℕ → ℝ) (s : ℕ)
    (h : a s = b false s + b true s + a (s+1)) :
    ∃ e : Bool, a s ≤ 2 * b e s + a (s+1) := by
  rcases le_total (b false s) (b true s) with hl | hr
  · refine ⟨true, ?_⟩
    linarith only [h, hl]
  · refine ⟨false, ?_⟩
    linarith only [h, hr]

private theorem extendChoice
    (c d x y z : ℝ) (l : ℕ)
    (hp : x ≤ 2 * (l : ℝ) * c + y)
    (hq : y ≤ 2 * d + z) :
    x ≤ 2 * ((l+1 : ℕ) : ℝ) * max c d + z := by
  have h₁ : 2 * (l : ℝ) * c ≤ 2 * (l : ℝ) * max c d :=
    mul_le_mul_of_nonneg_left (le_max_left c d) (by positivity)
  have h₂ : 2 * d ≤ 2 * max c d :=
    mul_le_mul_of_nonneg_left (le_max_right c d) (by norm_num)
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hp, hq, h₁, h₂]

private theorem worstSideAndIndex
    (a : ℕ → ℝ) (b : Bool → ℕ → ℝ) (t : ℕ)
    (step : ∀ s, t ≤ s → a s = b false s + b true s + a (s+1))
    (L : ℕ) (hL : 0 < L) :
    ∃ (e : Bool) (s : ℕ), t ≤ s ∧ s < t+L ∧
      a t ≤ 2 * (L : ℝ) * b e s + a (t+L) := by
  induction L with
  | zero => exact False.elim (Nat.lt_irrefl 0 hL)
  | succ l ih =>
    obtain ⟨d, hd⟩ := oneStepChoice a b (t+l) (step _ (Nat.le_add_right _ _))
    by_cases hl : l = 0
    · subst l
      refine ⟨d, t, le_rfl, Nat.lt_succ_self _, ?_⟩
      simpa only [Nat.add_zero, Nat.zero_add, Nat.cast_one, mul_one] using hd
    obtain ⟨e, s, hs, hlt, hcost⟩ := ih (Nat.pos_of_ne_zero hl)
    have hmax := extendChoice (b e s) (b d (t+l))
      (a t) (a (t+l)) (a (t+l+1)) l hcost hd
    rcases le_total (b e s) (b d (t+l)) with he | he
    · rw [max_eq_right he] at hmax
      exact ⟨d, t+l, Nat.le_add_right _ _, Nat.lt_succ_self _, hmax⟩
    · rw [max_eq_left he] at hmax
      exact ⟨e, s, hs, Nat.lt_succ_of_lt hlt, hmax⟩

private theorem exteriorIncluded
    {P : Type*} (h : P → ℝ) (n : ℕ) :
    {p : P | (n : ℝ) ≤ h p} ⊆ {p : P | (n : ℝ) - 1/4 < h p} := by
  intro p hp
  have hq : (0 : ℝ) < 1/4 := by norm_num
  exact lt_of_lt_of_le (sub_lt_self _ hq) hp

theorem the_actual_long_seam_and_its_exterior_cost_only_one_worst_unit :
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
    ∃ t₀ : ℕ, ∀ (t L : ℕ), t₀ ≤ t → 0 < L →
      ∀ (x y : S.Configuration) (X Y : T 1), Phys x X → Phys y Y →
      (∀ i, ∀ᵐ p ∂μ.restrict {p : P | ((t+L : ℕ) : ℝ) - 1/4 < h p},
        op p (X p (fun _ => v p i)) = op p (Y p (fun _ => v p i))) →
      (∀ j, ∀ᵐ p ∂μ.restrict (U (t+L)), x.val j p = y.val j p) ∧
      ∃ (e : Bool) (s : ℕ), t ≤ s ∧ s < t+L ∧
        (∫ p in U t, F y p ∂μ) ≤
          2 * (L : ℝ) * (∫ p in W e s 0, F y p ∂μ) +
          (∫ p in U (t+L), F x p ∂μ) := by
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
  intro g m k A D T _N Phys op v h Emap W F U hGeom hMeasured
  have hc : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have mU (n : ℕ) : MeasurableSet (U n) :=
    (isClosed_le continuous_const hc).measurableSet
  obtain ⟨_, hF, side, t₀, _, _, _, _, strips, _⟩ :=
    OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets.one_real_end_and_one_uniform_plateau_preserve_the_whole_core_strip_and_control_every_native_slot
      S hGeom hMeasured
  refine ⟨t₀, ?_⟩
  intro t L ht hL x y X Y hx hy hrows
  let V := {p : P | ((t+L : ℕ) : ℝ) - 1/4 < h p}
  have hopen : IsOpen V := isOpen_lt continuous_const hc
  have hV :=
    (OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads.the_open_physical_value_in_its_four_true_metric_directions_determines_every_native_jet_on_that_same_set
      S hGeom V hopen).2.1 x y X Y hx hy hrows
  have hU : U (t+L) ⊆ V := exteriorIncluded h (t+L)
  have equal : ∀ j, ∀ᵐ p ∂μ.restrict (U (t+L)), x.val j p = y.val j p :=
    fun j => ae_restrict_of_ae_restrict_of_subset hU (hV j)
  refine ⟨equal, ?_⟩
  have exterior :
      (∫ p in U (t+L), F x p ∂μ) = (∫ p in U (t+L), F y p ∂μ) := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr equal] with p hp
    exact Finset.sum_congr rfl fun j _ => by rw [hp j]
  let a (s : ℕ) := ∫ p in U s, F y p ∂μ
  let b (e : Bool) (s : ℕ) := ∫ p in W e s 0, F y p ∂μ
  have step (s : ℕ) (hs : t ≤ s) :
      a s = b false s + b true s + a (s+1) := by
    refine twoEndsOneStep h side (F y) (hF y).1 U (fun e i => W e i 0)
      (fun _ => rfl) mU s ?_
    intro e
    have hw := strips e s 0 (ht.trans hs)
    exact ⟨hw.1, hw.2.1⟩
  rw [exterior]
  exact worstSideAndIndex a b t step L hL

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
    ∃ t₀ : ℕ, ∀ (t L : ℕ), t₀ ≤ t → 0 < L →
      ∀ (x y : S.Configuration) (X Y : T 1), Phys x X → Phys y Y →
      (∀ i, ∀ᵐ p ∂μ.restrict {p : P | ((t+L : ℕ) : ℝ) - 1/4 < h p},
        op p (X p (fun _ => v p i)) = op p (Y p (fun _ => v p i))) →
      (∀ j, ∀ᵐ p ∂μ.restrict (U (t+L)), x.val j p = y.val j p) ∧
      ∃ (e : Bool) (s : ℕ), t ≤ s ∧ s < t+L ∧
        (∫ p in U t, F y p ∂μ) ≤
          2 * (L : ℝ) * (∫ p in W e s 0, F y p ∂μ) +
          (∫ p in U (t+L), F x p ∂μ) := the_actual_long_seam_and_its_exterior_cost_only_one_worst_unit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualLongSeamAndItsExteriorCostOnlyOneWorstUnit
