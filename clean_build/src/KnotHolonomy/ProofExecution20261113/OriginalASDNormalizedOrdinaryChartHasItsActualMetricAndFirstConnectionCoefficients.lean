import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
universe u

def the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficientsExpected : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let V := Model 4;
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let read0 := fun (T : T0) (x : V) => b.repr (fiber x (T (qMap x) 0));
    let dir := fun (x : V) (i : Fin 4) =>
      mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let gram : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V =>
      (fun i j : Fin 4 => g.tensor (qMap x) (dir x i) (dir x j) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen Uhat → IsCompact (closure Uhat) → closure Uhat ⊆ U →
    ∃ (U' : Set V) (gV : SmoothMetric (n := 4) V)
      (B : Fin 4 → V → F →L[ℝ] F) (H : V → F →L[ℝ] F →L[ℝ] F),
      IsOpen U' ∧ closure Uhat ⊆ U' ∧ U' ⊆ U ∧
      ContDiffOn ℝ ∞ gram U' ∧ (∀ x ∈ U', Matrix.PosDef (gram x)) ∧
      (∀ x ∈ U', ∀ i j : Fin 4,
        gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) = gram x i j) ∧
      (∀ i, ContDiffOn ℝ ∞ (B i) U') ∧ ContDiffOn ℝ ∞ H U' ∧
      (∀ x ∈ U', ∀ i : Fin 4, ∀ j k : Fin (Module.finrank ℝ ad),
        (B i x (EuclideanSpace.single k (1 : ℝ))) j =
          AdjointConnectionCoordinates.connectionCoefficient E J S.reference.val.val Dref a₀ b
            j k (qMap x) (dir x i)) ∧
      (∀ x ∈ U', ∀ a b₀ : ASDAdjoint.Fiber E (qMap x),
        H x (b.repr (fiber x a)) (b.repr (fiber x b₀)) =
          b.repr (fiber x (originalAdjointCommutator (E.Fiber (qMap x)) a b₀))) ∧
      (∀ T : T0, CovariantSobolev.SmoothTensor ad T → ∀ x ∈ U', ∀ i : Fin 4,
        b.repr (fiber x (CovariantSobolev.jetAt ad g Dref.val T 1 (qMap x)
          (fun _ => dir x i))) = fderiv ℝ (read0 T) x (d i) + B i x (read0 T x))

open private actualFixedFrameComm ordinaryAffineLocalDiffeo globalSmoothFieldInSameLocalDirection
  from KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder

private abbrev X4 := Model 4
private abbrev MetricForm := X4 →L[ℝ] X4 →L[ℝ] ℝ
private abbrev Coord (r : ℕ) := EuclideanSpace ℝ (Fin r)

private abbrev axis {r : ℕ} (i : Fin r) : Coord r :=
  EuclideanSpace.single i 1

private theorem coordinate_sum {r : ℕ} (v : Coord r) :
    (∑ i, v.ofLp i • axis i) = v := by
  convert (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr v using 1
  simp [EuclideanSpace.basisFun_apply]

/-- The exact coordinate matrix of a positive continuous bilinear form. -/
private theorem positiveGram (Q : MetricForm) (hSymm : ∀ v w, Q v w = Q w v)
    (hPos : ∀ v, v ≠ 0 → 0 < Q v v) :
    Matrix.PosDef (fun i j : Fin 4 => Q (axis i) (axis j)) := by
  classical
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    exact hSymm _ _
  · intro x hx
    let v : X4 := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
    have hvSum : (∑ i, x i • axis i) = v := coordinate_sum v
    have heq : dotProduct (star x)
        (Matrix.mulVec (fun i j : Fin 4 => Q (axis i) (axis j)) x) = Q v v := by
      rw [← hvSum]
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      rw [hSymm (axis k) (axis l), mul_comm (x k)]
    rw [heq]
    exact hPos v hv

/-- The standard model chart sends the literal coordinate vector to itself. -/
private theorem modelChartFrame (a x : X4) (i : Fin 4) :
    chartFrame a x i = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis i) := by
  have hChart : extChartAt (𝓡 4) a = PartialEquiv.refl X4 :=
    extChartAt_model_space_eq_id (𝕜 := ℝ) a
  have hInv : ((extChartAt (𝓡 4) a).symm : X4 → X4) = id :=
    congrArg (fun e : PartialEquiv X4 X4 => (e.symm : X4 → X4)) hChart
  unfold chartFrame
  rw [hInv]
  simp [mfderiv_id, EuclideanSpace.basisFun_apply]

/-- Extend the exact pullback on an inner neighborhood using a compactly
supported scalar plateau and a convex combination with the Euclidean metric. -/
private theorem extendPositiveMetric
    (Q : X4 → MetricForm) (W K : Set X4) (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hSymm : ∀ x ∈ W, ∀ v w, Q x v w = Q x w v)
    (hPos : ∀ x ∈ W, ∀ v, v ≠ 0 → 0 < Q x v v)
    (hSmooth : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => Q x (axis i) (axis j)) W) :
    ∃ (W' : Set X4) (gV : SmoothMetric (n := 4) X4),
      IsOpen W' ∧ K ⊆ W' ∧ W' ⊆ W ∧
      ∀ x ∈ W', ∀ i j : Fin 4,
        gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis j)) =
            Q x (axis i) (axis j) := by
  classical
  obtain ⟨V, hV, hKV, hVW, hVcompact⟩ :=
    exists_open_between_and_isCompact_closure hK hW hKW
  obtain ⟨O, hO, hVO, hOW, _⟩ :=
    exists_open_between_and_isCompact_closure hVcompact hW hVW
  obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hO isClosed_closure hVO
  have hTs : tsupport χ ⊆ W := by
    rw [tsupport, hχsupp]
    exact hOW
  let I : MetricForm := innerSL ℝ
  let Q' : X4 → MetricForm := fun x => χ x • Q x + (1 - χ x) • I
  have hQApply (x v w : X4) :
      Q' x v w = χ x * Q x v w + (1 - χ x) * inner ℝ v w := rfl
  have hZero (x : X4) (hx : x ∉ tsupport χ) : χ x = 0 :=
    notMem_support.mp fun h => hx (subset_closure h)
  have hGlobal : ∀ i j : Fin 4, ContDiff ℝ ∞ (fun x => Q' x (axis i) (axis j)) := by
    intro i j
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · simp only [hQApply]
      exact (hχ.contDiffAt.mul ((hSmooth i j x hx).contDiffAt (hW.mem_nhds hx))).add
        ((contDiffAt_const.sub hχ.contDiffAt).mul contDiffAt_const)
    · apply (contDiffAt_const (c := inner ℝ (axis i : X4) (axis j))).congr_of_eventuallyEq
      have hn : x ∉ tsupport χ := fun h => hx (hTs h)
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with y hy
      rw [hQApply, hZero y hy]
      simp
  let gV : SmoothMetric (n := 4) X4 := {
    tensor := fun x =>
      let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
      ((ContinuousLinearMap.precomp ℝ e).comp (Q' x)).comp e
    symmetric := by
      intro x v w
      let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      change Q' x (e v) (e w) = Q' x (e w) (e v)
      rw [hQApply, hQApply, real_inner_comm (e w) (e v)]
      by_cases hx : x ∈ W
      · rw [hSymm x hx (e w) (e v)]
      · rw [hZero x (fun h => hx (hTs h))]
        simp
    positive := by
      intro x v hv
      let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      have hv' : e v ≠ 0 := e.map_ne_zero_iff.mpr hv
      have hI : 0 < inner ℝ (e v) (e v) := real_inner_self_pos.mpr hv'
      change 0 < Q' x (e v) (e v)
      rw [hQApply]
      by_cases hx : x ∈ W
      · have hχx := hχrange (mem_range_self x)
        have hp := hPos x hx (e v) hv'
        by_cases hχx0 : χ x = 0
        · simpa [hχx0] using hI
        · exact add_pos_of_pos_of_nonneg
            (mul_pos (lt_of_le_of_ne hχx.1 (Ne.symm hχx0)) hp)
            (mul_nonneg (sub_nonneg.mpr hχx.2) hI.le)
      · simpa [hZero x (fun h => hx (hTs h))] using hI
    coefficients_smooth := by
      intro a i j
      have hChart : extChartAt (𝓡 4) a = PartialEquiv.refl X4 :=
        extChartAt_model_space_eq_id (𝕜 := ℝ) a
      have hInv : ((extChartAt (𝓡 4) a).symm : X4 → X4) = id :=
        congrArg (fun e : PartialEquiv X4 X4 => (e.symm : X4 → X4)) hChart
      simp only [hInv, id_eq, modelChartFrame]
      change ContDiffOn ℝ ∞
        (fun x : X4 => Q' x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis i)))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis j)))) _
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hGlobal i j).contDiffOn
  }
  refine ⟨V, gV, hV, hKV, subset_closure.trans hVW, ?_⟩
  intro x hx i j
  have hχx : χ x = 1 := (hχone x).mp (subset_closure hx)
  change Q' x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis i)))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis j))) = _
  simp [hQApply, hχx]

/-- Realize a coefficient array as a continuous operator on the same
Euclidean frame, with its literal coordinate formula. -/
private def coordinateAction {r : ℕ} (A : Fin r → Fin r → ℝ) :
    Coord r →L[ℝ] Coord r :=
  ∑ j, ∑ k, A j k •
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) k).smulRight (axis j)

private theorem coordinateAction_apply {r : ℕ} (A : Fin r → Fin r → ℝ)
    (v : Coord r) (j : Fin r) :
    (coordinateAction A v) j = ∑ k, A j k * v k := by
  classical
  let p : Coord r →L[ℝ] ℝ := PiLp.proj 2 _ j
  have hAxis (l : Fin r) : p (axis l) = if j = l then 1 else 0 :=
    PiLp.single_apply 2 ℝ l 1 j
  have hSummand (l k : Fin r) :
      p ((A l k • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) k).smulRight (axis l)) v) =
        A l k * v k * (if j = l then 1 else 0) := by
    change p (A l k • (v k • axis l)) = _
    rw [map_smul, map_smul, hAxis]
    simp only [smul_eq_mul, mul_assoc]
  change p (coordinateAction A v) = _
  calc
    _ = ∑ l, ∑ k, p ((A l k • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) k).smulRight (axis l)) v) := by
      simp only [coordinateAction, sum_apply, map_sum]
    _ = ∑ l, ∑ k, A l k * v k * (if j = l then 1 else 0) := by
      simp only [hSummand]
    _ = _ := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hne
        simp [Ne.symm hne]
      · simp

private theorem coordinateAction_smooth {r : ℕ} {W : Set X4}
    (A : X4 → Fin r → Fin r → ℝ)
    (hA : ∀ j k, ContDiffOn ℝ ∞ (fun x => A x j k) W) :
    ContDiffOn ℝ ∞ (fun x => coordinateAction (A x)) W := by
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro k _
  exact (hA j k).smul contDiffOn_const



set_option linter.style.haveILetI false in
set_option maxHeartbeats 12000000 in
theorem the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficients :
    the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficientsExpected := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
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
  letI : MeasurableSpace P := borel P
  intro E J g Dref _μ ad _hGeometry V F b d T0 a₀ L Uhat c coord qMap U fiber read0 dir gram
    _hUhat hCompact hClosure

  let frame := trivializationAt ad (ASDAdjoint.Fiber E) a₀
  have hU : IsOpen U :=
    (AdjointTensorLocalOperator.chartDomain_isOpen E J a₀).preimage
      (continuous_const.add L.continuous)
  have hTarget (x : V) (hx : x ∈ U) : coord x ∈ c.target := hx.1
  have hBase (x : V) (hx : x ∈ U) : qMap x ∈ frame.baseSet := hx.2
  obtain ⟨rawChart, hRawChart, hRawData⟩ := ordinaryAffineLocalDiffeo G a₀ L
  let pchart := rawChart.toPartialEquiv.copy qMap hRawChart rawChart.symm rfl
    rawChart.source rfl rawChart.target rfl
  let e := rawChart.replacePartialEquiv pchart (PartialEquiv.copy_eq _ _ _ _ _ _ _ _ _).symm
  have hChartEq : e = rawChart := rawChart.replacePartialEquiv_eq_self _ _
  have hChart (x : V) (hx : x ∈ U) :
      x ∈ e.source ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ e x ∧
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm (e x) := by
    rw [hChartEq]
    exact hRawData x (hTarget x hx)
  have hMap (x : V) (hx : x ∈ U) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ qMap x :=
    (hChart x hx).2.1
  have hDiff (x : V) (hx : x ∈ U) :
      (mfderiv (𝓡 4) (𝓡 4) qMap x).IsInvertible :=
    original_smooth_local_coordinate_mfderiv_invertible
      e x (hChart x hx).1 (hChart x hx).2.1 (hChart x hx).2.2
  have hDirection (x : V) (hx : x ∈ U) (i : Fin 4) :
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 4) P)) ∧
        ∀ᶠ z in 𝓝 x, X (qMap z) = dir z i := by
    exact globalSmoothFieldInSameLocalDirection G e U hU
      (fun _ hz => (hChart _ hz).1) (fun z hz => (hChart z hz).2.1)
      (fun z hz => (hChart z hz).2.2) x hx (d i)

  let Q : V → MetricForm := fun x =>
    let R : V →L[ℝ] TangentSpace (𝓡 4) (qMap x) :=
      (mfderiv (𝓡 4) (𝓡 4) qMap x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
    ((ContinuousLinearMap.precomp ℝ R).comp (g.tensor (qMap x))).comp R
  have hGramValue (x : V) (i j : Fin 4) : Q x (axis i) (axis j) = gram x i j := rfl
  have hSymm (x : V) (_hx : x ∈ U) (v w : V) : Q x v w = Q x w v :=
    g.symmetric _ _ _
  have hPos (x : V) (hx : x ∈ U) (v : V) (hv : v ≠ 0) : 0 < Q x v v := by
    let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
    have hw : w ≠ 0 :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.map_ne_zero_iff.mpr hv
    have hR := (hDiff x hx).injective.ne_iff.mpr hw
    change 0 < g.tensor (qMap x) (mfderiv (𝓡 4) (𝓡 4) qMap x w)
      (mfderiv (𝓡 4) (𝓡 4) qMap x w)
    apply g.positive
    simpa only [map_zero] using hR
  have hEntry (i j : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => Q x (axis i) (axis j)) U := by
    intro x hx
    obtain ⟨Xi, hXi, hXiDir⟩ := hDirection x hx i
    obtain ⟨Xj, hXj, hXjDir⟩ := hDirection x hx j
    have hMetric := LeviCivitaSmooth.metric_pairing_contMDiffOn g univ isOpen_univ
      Xi Xj hXi.contMDiffOn hXj.contMDiffOn
    have hMetricAt := (hMetric (qMap x) (mem_univ _)).contMDiffAt univ_mem
    apply ((hMetricAt.comp x (hMap x hx)).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hXiDir, hXjDir] with z hzi hzj
    rw [hGramValue]
    change g.tensor (qMap z) (dir z i) (dir z j) =
      g.tensor (qMap z) (Xi (qMap z)) (Xj (qMap z))
    rw [hzi, hzj]
  have hGramSmooth : ContDiffOn ℝ ∞ gram U := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    exact (hEntry i j).congr (fun x _ => (hGramValue x i j).symm)
  obtain ⟨U', gV, hU', hClosure', hSub, hgV⟩ :=
    extendPositiveMetric Q U (closure Uhat) hU hCompact hClosure hSymm hPos hEntry

  let β := fun (i : Fin 4) (x : V) (j k : Fin (Module.finrank ℝ ad)) =>
    AdjointConnectionCoordinates.connectionCoefficient E J S.reference.val.val Dref a₀ b
      j k (qMap x) (dir x i)
  let B : Fin 4 → V → F →L[ℝ] F := fun i x => coordinateAction (β i x)
  have hβ (i : Fin 4) (j k : Fin (Module.finrank ℝ ad)) :
      ContDiffOn ℝ ∞ (fun x => β i x j k) U := by
    intro x hx
    obtain ⟨X, hX, hXDir⟩ := hDirection x hx i
    have hC := AdjointConnectionCoordinates.connectionCoefficient_contMDiffOn
      E J a₀ b S.reference.val.val Dref frame.baseSet frame.open_baseSet
      (subset_refl _) X hX.contMDiffOn j k
    have hCAt := (hC (qMap x) (hBase x hx)).contMDiffAt
      (frame.open_baseSet.mem_nhds (hBase x hx))
    apply ((hCAt.comp x (hMap x hx)).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hXDir] with z hzi
    change β i z j k = AdjointConnectionCoordinates.connectionCoefficient E J
      S.reference.val.val Dref a₀ b j k (qMap z) (X (qMap z))
    rw [hzi]
  have hB (i : Fin 4) : ContDiffOn ℝ ∞ (B i) U :=
    coordinateAction_smooth (β i) (hβ i)

  let H₀ : F →L[ℝ] F →L[ℝ] F :=
    ContinuousLinearMap.bilinearComp
      (ContinuousLinearMap.comp (ContinuousLinearMap.compL ℝ ad ad F b.repr.toContinuousLinearMap)
        originalModelCommutatorBilinear)
      b.repr.symm.toContinuousLinearMap b.repr.symm.toContinuousLinearMap
  let H : V → F →L[ℝ] F →L[ℝ] F := fun _ => H₀

  refine ⟨U', gV, B, H, hU', hClosure', hSub, hGramSmooth.mono hSub, ?_,
    ?_, fun i => (hB i).mono hSub, contDiffOn_const, ?_, ?_, ?_⟩
  · intro x hx
    exact positiveGram (Q x) (hSymm x (hSub hx)) (hPos x (hSub hx))
  · intro x hx i j
    exact (hgV x hx i j).trans (hGramValue x i j)
  · intro x _ i j k
    change (coordinateAction (β i x) (axis k)) j = β i x j k
    rw [coordinateAction_apply]
    simp [axis, PiLp.single_apply]
  · intro x hx a b₀
    have hBracket := actualFixedFrameComm E J a₀ (qMap x) (hBase x (hSub hx)) a b₀
    change b.repr (originalModelCommutatorBilinear
      (b.repr.symm (b.repr (fiber x a))) (b.repr.symm (b.repr (fiber x b₀)))) =
      b.repr (fiber x (originalAdjointCommutator (E.Fiber (qMap x)) a b₀))
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    exact congrArg b.repr hBracket.symm
  · intro T hT x hx i
    let σ : ASDAdjoint.Section E := fun q => T q 0
    let C := fun (τ : ASDAdjoint.Section E) (j : Fin (Module.finrank ℝ ad)) =>
      AdjointConnectionCoordinates.sectionComponent E J a₀ b τ j
    have hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun q => (⟨q, σ q⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) :=
      original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hComp (τ : ASDAdjoint.Section E) (j : Fin (Module.finrank ℝ ad))
        (z : V) (hz : z ∈ U) : C τ j (qMap z) = (b.repr (fiber z (τ (qMap z)))) j := by
      change AdjointConnectionCoordinates.sectionComponent E J a₀ b τ j (qMap z) = _
      rw [AdjointConnectionCoordinates.sectionComponent_eq_inner E J a₀ b _ (hBase z hz)]
      change inner ℝ (fiber z (τ (qMap z))) (b j) = _
      rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
    have hAt (j : Fin (Module.finrank ℝ ad)) :
        ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (C σ j) (qMap x) := by
      have hs := AdjointConnectionCoordinates.sectionComponent_contMDiffOn E J a₀ b
        frame.baseSet frame.open_baseSet (subset_refl _) σ hσ.contMDiffOn j
      exact (hs (qMap x) (hBase x (hSub hx))).contMDiffAt
        (frame.open_baseSet.mem_nhds (hBase x (hSub hx)))
    have hReadGerm (j : Fin (Module.finrank ℝ ad)) :
        (fun z => read0 T z j) =ᶠ[𝓝 x] fun z => C σ j (qMap z) :=
      (show ∀ᶠ z in 𝓝 x, z ∈ U from hU.mem_nhds (hSub hx)).mono
        (fun z hz => (hComp σ j z hz).symm)
    have hRead : DifferentiableAt ℝ (read0 T) x := by
      apply (differentiableAt_piLp 2).2
      intro j
      have hd := ((hAt j).comp x (hMap x (hSub hx))).contDiffAt.differentiableAt (by simp)
      exact hd.congr_of_eventuallyEq (hReadGerm j)
    have hReadD (j : Fin (Module.finrank ℝ ad)) :
        (fderiv ℝ (read0 T) x (d i)) j = mvfderiv (𝓡 4) (C σ j) (qMap x) (dir x i) := by
      let proj : F →L[ℝ] ℝ := PiLp.proj 2 _ j
      have hProjection := (proj.hasFDerivAt.comp x hRead.hasFDerivAt).fderiv
      change fderiv ℝ (fun z => read0 T z j) x = _ at hProjection
      rw [(hReadGerm j).fderiv_eq] at hProjection
      change fderiv ℝ ((C σ j) ∘ qMap) x = _ at hProjection
      have hChain := mvfderiv_comp x ((hAt j).mdifferentiableAt (by simp))
        ((hMap x (hSub hx)).mdifferentiableAt (by simp))
      rw [mvfderiv_eq_fderiv, hProjection] at hChain
      exact congrArg (fun M : TangentSpace (𝓡 4) x →L[ℝ] ℝ => M (d i)) hChain
    rw [original_adjoint_scalar_first_native_jet_value E J g Dref.val T]
    ext j
    have hFormula := AdjointConnectionCoordinates.connection_coordinate_formula
      E J a₀ b S.reference.val.val Dref (qMap x) (hBase x (hSub hx)) σ
      (hσ.contMDiffAt.mdifferentiableAt (by simp)) (dir x i) j
    let τ : ASDAdjoint.Section E :=
      FiberBundle.extend ad (Dref.val σ (qMap x) (dir x i))
    have hτ : τ (qMap x) = Dref.val σ (qMap x) (dir x i) := FiberBundle.extend_apply_self ad _
    have hFormulaL :
        frame.localFrameCoeff (𝓡 4) b.toBasis j (qMap x) (Dref.val σ (qMap x) (dir x i)) =
          (b.repr (fiber x (Dref.val σ (qMap x) (dir x i)))) j := by
      rw [← hτ]
      exact hComp τ j x (hSub hx)
    change frame.localFrameCoeff (𝓡 4) b.toBasis j (qMap x)
      (Dref.val σ (qMap x) (dir x i)) =
        mvfderiv (𝓡 4) (C σ j) (qMap x) (dir x i) +
          ∑ k, β i x j k * C σ k (qMap x) at hFormula
    rw [hFormulaL] at hFormula
    change (b.repr (fiber x (Dref.val σ (qMap x) (dir x i)))) j =
      (fderiv ℝ (read0 T) x (d i)) j + (coordinateAction (β i x) (read0 T x)) j
    rw [hReadD, coordinateAction_apply, hFormula]
    simp only [hComp σ _ x (hSub hx)]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients

