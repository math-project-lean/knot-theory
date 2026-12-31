import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndLaplacianHasItsActualReciprocalWeightedSplit

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1248:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d2e23215d14f_B1248_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ∃ (hp : ∀ y : B, off e (y.val,tm)) (sl : ConeSmoothSection Kb C),
        let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
          (idColor (originalActualAdjointEndCoefficient E e p x) : C);
        let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
        (∀ y : B, sl y = read (q y) (T (q y) 0)) ∧
        ∀ y : B,
          let timeCurve := fun (s : ℝ) =>
            (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm);
          let coeff := fun (s : ℝ) => (idColor
            (originalModelAdjointCoefficientRetraction
              ((originalActualAdjointEndSection E e
                (fun p => T p 0) (timeCurve s)).restrictScalars ℝ)) : C);
          let spatial := -(div (d sl) y);
          let temporal := deriv (deriv coeff) tm.val;
          ContDiffAt ℝ ∞ coeff tm.val ∧ coeff tm.val = sl y ∧
          read (q y) (Δ T (q y) 0) = spatial - temporal ∧
          read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0) =
            spatial - temporal - (2 * κ e) • deriv coeff tm.val - (κ e)^2 • sl y ∧
          read (q y) (φ (q y) • Δ (fun p : P => (φ p)⁻¹ • T p) (q y) 0) =
            spatial - temporal + (2 * κ e) • deriv coeff tm.val - (κ e)^2 • sl y

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem exponential_product_second
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (k t : ℝ) (f fInv : ℝ → A) (hf : ContDiffAt ℝ ∞ f t)
    (hInv : fInv =ᶠ[𝓝 t] fun s => Real.exp (-k * s) • f s) :
    Real.exp (k * t) • deriv (deriv fInv) t =
      deriv (deriv f) t - (2 * k) • deriv f t + k ^ 2 • f t := by
  let r := fun s : ℝ => Real.exp (-k * s)
  have hR (s : ℝ) : HasDerivAt r ((-k) * r s) s := by
    have hLinear : HasDerivAt (fun z : ℝ => -k * z) (-k) s :=
      hasDerivAt_const_mul (x := s) (-k)
    simpa only [r, mul_comm] using hLinear.exp
  have hf1 : ContDiffAt ℝ 1 f t := hf.of_le (by simp)
  have hFirst : deriv (fun s => r s • f s) =ᶠ[𝓝 t]
      fun s => r s • deriv f s + ((-k) * r s) • f s := by
    filter_upwards [hf1.eventually (by simp)] with s hs
    exact ((hR s).smul (hs.differentiableAt (by simp)).hasDerivAt).deriv
  have hdf : ContDiffAt ℝ 1 (deriv f) t := hf.derivWithin (by simp)
  have hProduct : HasDerivAt (fun s => r s • deriv f s + ((-k) * r s) • f s)
      (r t • deriv (deriv f) t + ((-k) * r t) • deriv f t +
        (((-k) * r t) • deriv f t + ((-k) * ((-k) * r t)) • f t)) t :=
    ((hR t).smul (hdf.differentiableAt (by simp)).hasDerivAt).add
      (((hR t).const_mul (-k)).smul (hf1.differentiableAt (by simp)).hasDerivAt)
  have hCancel : Real.exp (k * t) * r t = 1 := by
    change Real.exp (k * t) * Real.exp (-k * t) = 1
    rw [← Real.exp_add, show k * t + -k * t = 0 by ring, Real.exp_zero]
  have hScale (c : ℝ) : Real.exp (k * t) * (c * r t) = c := by
    calc
      Real.exp (k * t) * (c * r t) = c * (Real.exp (k * t) * r t) := by ring
      _ = c := by rw [hCancel, mul_one]
  have hMul : (-k) * ((-k) * r t) = k ^ 2 * r t := by ring
  rw [hInv.deriv.deriv_eq, hFirst.deriv_eq, hProduct.deriv, hMul]
  simp only [smul_add, smul_smul, hCancel, hScale, one_smul]
  first | module

private theorem subtract_weighted_time_term {A : Type*} [AddCommGroup A] [Module ℝ A]
    (a r k : ℝ) (s t t' d v : A) (hCancel : a * r = 1)
    (hD : a • t' = t - (2 * k) • d + k^2 • v) :
    a • (r • s - t') = s - t + (2 * k) • d - k^2 • v := by
  rw [smul_sub, smul_smul, hCancel, one_smul, hD]
  first | module

run_cmd recordBoundary "EXACT_SCALAR_EXPONENTIAL_GERM_SECOND_DERIVATIVE"


private theorem smoothTensor_scale
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : P → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace A V)] [FiberBundle A V] [VectorBundle ℝ A V]
    [ContMDiffVectorBundle ∞ A V (𝓡 4)] {p : ℕ}
    (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
    (F : CovariantSobolev.Tensor (n := 4) (V := V) p)
    (hF : CovariantSobolev.SmoothTensor A F) :
    CovariantSobolev.SmoothTensor A (fun q => a q • F q) := by
  intro q k
  let chart := extChartAt (𝓡 4) q
  let e := trivializationAt A V q
  have haChart : ContDiffOn ℝ ∞ (fun x => a (chart.symm x)) chart.target := by
    exact (ha.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q)).contDiffOn
  refine ((haChart.mono Set.inter_subset_left).smul (hF q k)).congr ?_
  intro x hx
  let y := chart.symm x
  have hy : y ∈ e.baseSet := hx.2
  let L := e.continuousLinearEquivAt ℝ y hy
  change (e ⟨y, (a y • F y) (fun j => chartFrame q x (k j))⟩).2 =
    a y • (e ⟨y, F y (fun j => chartFrame q x (k j))⟩).2
  rw [smul_apply]
  change L (a y • F y (fun j => chartFrame q x (k j))) =
    a y • L (F y (fun j => chartFrame q x (k j)))
  exact map_smul L _ _


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_original_physical_product_has_the_reciprocal_weighted_scalar_split : literalOriginalJudgment.{u} := by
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
  intro E J g Aref Dref ad cyl off C idColor Δ φ κ hGeom hReg e U hU hRegion hν z₀ tm ht
    Kb B A hA hreg cov hcov d div T hT
  obtain ⟨hOriginalWeight,hWeight,hPositive,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hReg
  have hTail (p : cyl) (hp : off e p) (htp : 1 < p.2.val) :
      φ (ASDGeometry.endPoint G e p hp) = Real.exp (κ e * p.2.val) := by
    have h := hOriginalWeight.1.2.2.2 e p htp hp
    cases e <;> simpa [κ] using h
  have hInvSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => (φ p)⁻¹) :=
    hWeight.inv₀ (fun p => (hPositive p).1.ne')
  let T' : ASDAdjoint.CovariantTensor E 0 := fun p => (φ p)⁻¹ • T p
  have hT' : CovariantSobolev.SmoothTensor ad T' :=
    smoothTensor_scale (fun p : P => (φ p)⁻¹) hInvSmooth T hT
  run_tac liftM (recordBoundary "SAME_ACTUAL_POSITIVE_WEIGHT_AND_RECIPROCAL_TENSOR")
  have hB1041 :=
    OriginalASDEndScalarLaplacianHasItsActualProductSplit.same_original_reference_scalar_laplacian_splits_on_its_literal_product_colors
      S hGeom hOriginalWeight e U hU hRegion hν z₀ tm ht
  obtain ⟨hp,sl,hValue,hSplit⟩ := hB1041 T hT
  obtain ⟨hp',sl',hValue',hSplit'⟩ := hB1041 T' hT'
  run_tac liftM (recordBoundary "TWO_APPLICATIONS_OF_THE_SAME_NATIVE_PRODUCT_SPLIT")
  refine ⟨hp,sl,?_⟩
  intro read q
  refine ⟨hValue,?_⟩
  have hReadSMul (p : P) (a : ℝ) (v : ASDAdjoint.Fiber E p) :
      read p (a • v) = a • read p v := by
    let L : ASDAdjoint.Fiber E p →L[ℝ] C := idColor.toLinearIsometry.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear E e p)
    have hL (w : ASDAdjoint.Fiber E p) : L w = read p w :=
      congrArg idColor (original_actual_adjoint_end_coefficient_linear_full_value E e p w)
    exact (hL _).symm.trans ((map_smul L a v).trans (congrArg (a • ·) (hL v)))
  let r := Real.exp (-(κ e) * tm.val)
  have hPhi (y : B) : φ (q y) = Real.exp (κ e * tm.val) :=
    hTail (y.val,tm) (hp y) ht
  have hInvAt (y : B) : (φ (q y))⁻¹ = r := by
    change (φ (q y))⁻¹ = Real.exp (-(κ e) * tm.val)
    rw [hPhi y, neg_mul, Real.exp_neg]
  have hSl : sl' = r • sl := by
    apply ContMDiffSection.ext
    intro y
    change sl' y = r • sl y
    calc
      sl' y = read (q y) (T' (q y) 0) := hValue' y
      _ = (φ (q y))⁻¹ • read (q y) (T (q y) 0) := by
        change read (q y) (((φ (q y))⁻¹ • T (q y)) 0) = _
        rw [smul_apply, hReadSMul]
      _ = r • sl y := by rw [hInvAt y, hValue y]
  have hDiv : div (d sl') = r • div (d sl) := by
    have hD : d sl' = r • d sl := by rw [hSl, map_smul]
    rw [hD, map_smul]
  run_tac liftM (recordBoundary "SAME_BOUNDARY_COVARIANT_LAPLACIAN_WITH_CONSTANT_TIME_SCALE")
  intro y timeCurve coeff spatial temporal
  obtain ⟨hSmooth,hCenter,hUnweighted,hForward⟩ := hSplit y
  refine ⟨hSmooth,hCenter,hUnweighted,hForward,?_⟩
  let coeff' : ℝ → C := fun s => (idColor
    (originalModelAdjointCoefficientRetraction
      ((originalActualAdjointEndSection E e (fun p => T' p 0) (timeCurve s)).restrictScalars ℝ)) : C)
  have hAlong (F : ASDAdjoint.CovariantTensor E 0) (s : ℝ) (hs : off e (timeCurve s)) :
      (idColor (originalModelAdjointCoefficientRetraction
        ((originalActualAdjointEndSection E e (fun p => F p 0) (timeCurve s)).restrictScalars ℝ)) : C) =
      read (ASDGeometry.endPoint G e (timeCurve s) hs)
        (F (ASDGeometry.endPoint G e (timeCurve s) hs) 0) := by
    have hs' : ASDGeometry.openEndMap (d := disk) e (timeCurve s) ∉
        Set.range (Completion.surfaceMap disk) := hs
    rw [originalActualAdjointEndSection, dite_eq_left hs']
    rfl
  have hGerm : coeff' =ᶠ[𝓝 tm.val] fun s => Real.exp (-(κ e) * s) • coeff s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hsPos : 0 < s := lt_trans zero_lt_one hs
    have hsTime : (timeCurve s).2.val = s := by
      change (if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm).val = s
      rw [dite_eq_left hsPos]
    have hsOff : off e (timeCurve s) := by
      change off e (y.val, (timeCurve s).2)
      exact original_actual_end_same_spatial_point_avoids_surface G e (y.val,tm) (hp y)
        (timeCurve s).2
    let p := ASDGeometry.endPoint G e (timeCurve s) hsOff
    have hExp : φ p = Real.exp (κ e * s) := by
      have hts : 1 < (timeCurve s).2.val := by
        rw [hsTime]
        exact hs
      exact (hTail (timeCurve s) hsOff hts).trans
        (congrArg (fun x => Real.exp (κ e * x)) hsTime)
    have hVal : coeff s = read p (T p 0) := hAlong T s hsOff
    have hVal' : coeff' s = read p (T' p 0) := hAlong T' s hsOff
    rw [hVal,hVal']
    change read p (((φ p)⁻¹ • T p) 0) = _
    rw [smul_apply, hReadSMul, hExp, neg_mul, Real.exp_neg]
  have hDD := exponential_product_second (κ e) tm.val coeff coeff' hSmooth hGerm
  have hCenterValue : coeff tm.val = sl y := hCenter
  rw [← hPhi y, hCenterValue] at hDD
  run_tac liftM (recordBoundary "EXACT_SAME_NATIVE_TIME_GERM_AND_SECOND_DERIVATIVE")
  have hUnweighted' := (hSplit' y).2.2.1
  change read (q y) (Δ T' (q y) 0) = -(div (d sl') y) - deriv (deriv coeff') tm.val at hUnweighted'
  have hScaledSpatial : -(div (d sl') y) = r • spatial := by
    have hAt := congrArg (fun u : ConeSmoothSection Kb C => u y) hDiv
    change div (d sl') y = r • div (d sl) y at hAt
    change -(div (d sl') y) = r • (-(div (d sl) y))
    rw [hAt, smul_neg]
  have hCancel : φ (q y) * r = 1 := by
    rw [← hInvAt y, mul_inv_cancel₀ (hPositive (q y)).1.ne']
  change read (q y) (φ (q y) • Δ T' (q y) 0) =
    spatial - temporal + (2 * κ e) • deriv coeff tm.val - (κ e)^2 • sl y
  calc
    _ = φ (q y) • read (q y) (Δ T' (q y) 0) := hReadSMul (q y) _ _
    _ = φ (q y) • (r • spatial - deriv (deriv coeff') tm.val) := by
      rw [hUnweighted', hScaledSpatial]
    _ = _ := subtract_weighted_time_term (φ (q y)) r (κ e) spatial temporal
      (deriv (deriv coeff') tm.val) (deriv coeff tm.val) (sl y) hCancel hDD


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_physical_product_has_the_reciprocal_weighted_scalar_split

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndLaplacianHasItsActualReciprocalWeightedSplit
