import KnotHolonomy.ProofExecution20261113.OriginalTheActualUncutEndNormSpendsOnlyItsNativeTail

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheActualUncutEndNormSpendsOnlyItsNativeTail

open MeasureTheory Filter
open scoped _root_.Topology ENNReal
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLastMovingSlabHasVanishingPhysicalColumnMass

universe u

private theorem left_edge_bounds (m l k s : ℕ)
    (hk : m + l + 12 + l ^ 6 ≤ k) (hs : k - l - 3 ≤ s) :
    1 < (s : ℝ) - 1 ∧ ((k - l - 4 : ℕ) : ℝ) ≤ (s : ℝ) - 1 := by
  have h₁ : 2 < s := by omega
  have h₂ : k - l - 4 + 1 ≤ s := by omega
  constructor
  · have hh : (2 : ℝ) < s := by exact_mod_cast h₁
    linarith
  · apply le_sub_iff_add_le.mpr
    exact_mod_cast h₂

private theorem decay (d : ℕ → ℕ) (hd : ∀ n, n ≤ d n) :
    Tendsto (fun n => ENNReal.ofReal ((1/4 : ℝ)^(d n))) atTop (𝓝 0) := by
  have ht : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  have hp : Tendsto (fun k : ℕ => (1/4 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp (hp.comp ht)

theorem every_last_moving_slab_has_vanishing_physical_column_mass :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel _
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e)),
      ActualUncutEndRead S e c →
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (T : H) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x T
    ∀ (a : ℕ → S.Configuration) (A : ℕ → H), (∀ n, Phys (a n) (A n)) →
    let L := fun n : ℕ => n + 1
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    ∀ N : ℕ → ℕ,
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
      (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
        F (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
    ∀ (d t : ℕ → ℕ), (∀ n, n ≤ d n) →
      (∀ n, N (d n) - L (d n) - 3 ≤ t n ∧ t n < N (d n) - 3) →
      let slab := fun n => ((volume : Measure ℝ).restrict
        (Icc ((t n : ℝ) - 1) ((t n : ℝ) + 2))).prod (endBaseVolume K ν e)
      let η := fun n => ENNReal.ofReal ((1/4 : ℝ)^(d n))
      Tendsto η atTop (𝓝 0) ∧
      (∀ n, AEMeasurable (fun p => ‖X (A (d n)) p‖) (slab n)) ∧
      (∀ n, (∫⁻ p, ENNReal.ofReal (‖X (A (d n)) p‖ ^ 2) ∂slab n) ≤ η n) := by
  intro K disk ν omega S hGeom hν e ψ hψ
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement G
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let η := ψ.comp SU2HilbertTrace.toMatrix
  let Y := EndBase K e
  let r (t : ℝ) : Completion.PositiveTime :=
    ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
  let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
    actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
  let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
    WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
  letI : MeasurableSpace P := borel _
  refine fun c hc a A hA N hN htail d t hd ht => ?_
  let L := fun n : ℕ => n + 1
  let slab := fun n => ((volume : Measure ℝ).restrict
    (Icc ((t n : ℝ) - 1) ((t n : ℝ) + 2))).prod (endBaseVolume K ν e)
  let bound := fun n => ENNReal.ofReal ((1/4 : ℝ)^(d n))
  have hslab (n : ℕ) :
      AEMeasurable (fun p => ‖X (A (d n)) p‖) (slab n) ∧
      (∫⁻ p, ENNReal.ofReal (‖X (A (d n)) p‖ ^ 2) ∂slab n) ≤ bound n := by
    obtain ⟨ha, hr⟩ := left_edge_bounds (d n) (L (d n)) (N (d n)) (t n)
      (hN (d n)) (ht n).1
    obtain ⟨hm, hi⟩ := the_actual_uncut_end_norm_spends_only_its_native_tail
      S hGeom hν e ψ hψ c hc (a (d n)) (A (d n)) (hA (d n))
      ((t n : ℝ) - 1) ((t n : ℝ) + 2) ((N (d n) - L (d n) - 4 : ℕ) : ℝ) ha hr
    exact ⟨hm, hi.trans (ENNReal.ofReal_le_ofReal (htail (d n)))⟩
  exact ⟨decay d hd, fun n => (hslab n).1, fun n => (hslab n).2⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel _
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e)),
      ActualUncutEndRead S e c →
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (T : H) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x T
    ∀ (a : ℕ → S.Configuration) (A : ℕ → H), (∀ n, Phys (a n) (A n)) →
    let L := fun n : ℕ => n + 1
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    ∀ N : ℕ → ℕ,
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
      (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ actualCompletedHeight disk p.val},
        F (a n) p ∂S.measure) ≤ (1/4 : ℝ)^n) →
    ∀ (d t : ℕ → ℕ), (∀ n, n ≤ d n) →
      (∀ n, N (d n) - L (d n) - 3 ≤ t n ∧ t n < N (d n) - 3) →
      let slab := fun n => ((volume : Measure ℝ).restrict
        (Icc ((t n : ℝ) - 1) ((t n : ℝ) + 2))).prod (endBaseVolume K ν e)
      let η := fun n => ENNReal.ofReal ((1/4 : ℝ)^(d n))
      Tendsto η atTop (𝓝 0) ∧
      (∀ n, AEMeasurable (fun p => ‖X (A (d n)) p‖) (slab n)) ∧
      (∀ n, (∫⁻ p, ENNReal.ofReal (‖X (A (d n)) p‖ ^ 2) ∂slab n) ≤ η n) := every_last_moving_slab_has_vanishing_physical_column_mass.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLastMovingSlabHasVanishingPhysicalColumnMass
