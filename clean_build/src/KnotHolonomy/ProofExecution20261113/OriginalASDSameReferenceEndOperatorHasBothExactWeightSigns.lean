import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedEndCutoffHasItsCovariantTimeCommutator
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceEndOperatorHasBothExactWeightSigns

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1240:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eb2800f74359_B1240_BOUNDARIES.log" .append fun out => do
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  ∀ (s : Completion.Surface disk) (endSide : Bool),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let V := Model 4;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let em := ASDGeometry.openEndMap (d := disk) endSide;
    let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
    let time := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ F;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      ASDAdjoint.coverPoint ν C.chart z;
    let EndA := ad →L[ℝ] ad;
    let κ := @ite ℝ (reducible endSide) (Classical.propDecidable _) (-(S.delta endSide)) 0;
    ∃ w : V → ℝ,
      ContDiffOn ℝ ∞ w U ∧
      (∀ x ∈ U, 0 < w x) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) ∧
      Set.EqOn w (fun x => Real.exp (κ * time x)) O ∧
      Set.EqOn (fun x => (w x)⁻¹) (fun x => Real.exp (-κ * time x)) O ∧
    ∃ (gc : SmoothMetric (n := 4) (Model 4))
        (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
          (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      let gram := fun x : Model 4 => (fun i j : Fin 4 =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
      let Γ := fun (i j k : Fin 4) (x : Model 4) =>
        (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
      let I := ContinuousLinearMap.id ℝ ad;
      let Bφ := fun (i : Fin 4) (x : Model 4) =>
        B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
      let lower := fun (k : Fin 4) (x : Model 4) =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
      let zero := fun x : Model 4 =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
            ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
      ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      ∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          θ z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          C.fiberIsometry z (((S.weight (pc z))⁻¹) •
              scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
            -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
            (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val) ∧
      let m := fun (x u v : V) =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
      let gi := fun x => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x);
      let N := fun (f : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, gi x i j •
          fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ f x (dir i))) + zero x (f x);
      IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
      (∀ x ∈ O, ∀ u v : V,
        (fderiv ℝ (fderiv ℝ time) x) u v =
          fderiv ℝ time x (originalCoverChristoffelLinear gc x u v)) ∧
      ∃ T : V → V,
        ContDiffOn ℝ ∞ T O ∧
        (∀ x ∈ O, ∀ v, m x (T x) v = fderiv ℝ time x v) ∧
        (∀ x ∈ O, m x (T x) (T x) = 1 ∧ fderiv ℝ time x (T x) = 1) ∧
        (∀ x ∈ O, ∀ v, fderiv ℝ T x v + originalCoverChristoffelLinear gc x v (T x) = 0) ∧
        (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ O →
          ∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val → em p = F z.val →
            ∀ hp : em p ∉ Set.range (Completion.surfaceMap disk),
              ∃ h : ASDGeometry.endPoint G endSide p hp = ASDAdjoint.coverPoint ν C.chart z,
                Eq.mp (congrArg (fun q : P => TangentSpace (𝓡 4) q) h)
                  (ASDGeometry.endVector G endSide p hp (0,1)) =
                  ASDAdjoint.coverTangent ν C.chart z (T z.val)) ∧
        let weight := fun (c : ℝ) (x : V) => Real.exp (c * time x);
        let dTime := fun (f : V → ad) (x : V) =>
          fderiv ℝ f x (T x) + B x (T x) (f x);
        let N0 := fun (f : V → ad) (x : V) =>
          weight κ x • N (fun y => weight (-κ) y • f y) x;
        let Nm := fun (f : V → ad) (x : V) =>
          weight (2 * κ) x • N (fun y => weight (-2 * κ) y • f y) x;
        (∀ (f : V → ad), ContDiffOn ℝ ∞ f O → ∀ x ∈ O,
          N f x = N0 f x - (2 * κ) • dTime f x - (κ ^ 2) • f x ∧
          Nm f x = N0 f x + (2 * κ) • dTime f x - (κ ^ 2) • f x) ∧
        ∀ (F0 : ASDAdjoint.CovariantTensor E 0) (f : V → ad),
          CovariantSobolev.SmoothTensor ad F0 → ContDiffOn ℝ ∞ f U →
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
            f z.val = C.fiberIsometry z (F0 (pc z) 0)) →
          ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ O →
            C.fiberIsometry z (scalarNativeDeltaCore E J g Aref Dref F0 (pc z) 0) = N0 f z.val ∧
            C.fiberIsometry z (S.weight (pc z) • scalarNativeDeltaCore E J g Aref Dref
              (fun p => (S.weight p)⁻¹ • F0 p) (pc z) 0) = Nm f z.val


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem exp_profile_smooth (c : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => Real.exp (c * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private theorem exp_profile_first (c t : ℝ) :
    deriv (fun s : ℝ => Real.exp (c * s)) t = c * Real.exp (c * t) := by
  have h := ((hasDerivAt_id t).const_mul c).exp.deriv
  simpa only [id_eq, mul_one, mul_comm] using h

private theorem exp_profile_second (c t : ℝ) :
    deriv (deriv (fun s : ℝ => Real.exp (c * s))) t = c ^ 2 * Real.exp (c * t) := by
  have hfun : deriv (fun s : ℝ => Real.exp (c * s)) =
      (fun s : ℝ => c * Real.exp (c * s)) := funext (exp_profile_first c)
  rw [hfun]
  have he : HasDerivAt (fun s : ℝ => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
    simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul c).exp
  rw [(he.const_mul c).deriv, pow_two, mul_assoc]

private theorem cancel_exponential (c t : ℝ) :
    Real.exp (-c * t) * Real.exp (c * t) = 1 := by
  rw [← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero]

private theorem signed_conjugation {A : Type*} [AddCommGroup A] [Module ℝ A]
    (c k t : ℝ) (n d a nCut : A)
    (h : nCut - Real.exp (c * t) • n =
      -((c ^ 2 * Real.exp (c * t)) • a) -
        (2 * (c * Real.exp (c * t))) • (d + k • a)) :
    Real.exp (-c * t) • nCut = n - (2 * c) • d - (c ^ 2 + 2 * c * k) • a := by
  have hScale (b : ℝ) (v : A) :
      Real.exp (-c * t) • ((b * Real.exp (c * t)) • v) = b • v := by
    rw [smul_smul]
    congr 1
    calc
      Real.exp (-c * t) * (b * Real.exp (c * t)) =
          b * (Real.exp (-c * t) * Real.exp (c * t)) := by ring
      _ = b := by rw [cancel_exponential, mul_one]
  rw [← mul_assoc] at h
  rw [sub_eq_iff_eq_add.mp h]
  simp only [smul_add, smul_sub, smul_neg]
  have hBase : Real.exp (-c * t) • (Real.exp (c * t) • n) = n := by
    rw [smul_smul, cancel_exponential, one_smul]
  rw [hScale (c ^ 2) a, hScale (2 * c) d, hScale (2 * c) (k • a), hBase]
  first | module

private theorem signed_drift_differences {A : Type*} [AddCommGroup A] [Module ℝ A]
    (k : ℝ) (n n0 nm d a : A)
    (h0 : n0 = n - (2 * (-k)) • d - ((-k) ^ 2 + 2 * (-k) * k) • a)
    (hm : nm = n - (2 * (-2 * k)) • d - ((-2 * k) ^ 2 + 2 * (-2 * k) * k) • a) :
    n = n0 - (2 * k) • d - (k ^ 2) • a ∧
      nm = n0 + (2 * k) • d - (k ^ 2) • a := by
  rw [h0, hm]
  constructor <;> first | module

private theorem local_second_order
    {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (dir : Fin 4 → V) (a : V → Fin 4 → Fin 4 → ℝ)
    (b : Fin 4 → V → A →L[ℝ] A) (c : V → A →L[ℝ] A)
    {f g : V → A} {x : V} (h : f =ᶠ[𝓝 x] g) :
    (-(∑ i, ∑ j, a x i j • fderiv ℝ (fun y => fderiv ℝ f y (dir j)) x (dir i)) +
      (∑ i, b i x (fderiv ℝ f x (dir i))) + c x (f x)) =
    (-(∑ i, ∑ j, a x i j • fderiv ℝ (fun y => fderiv ℝ g y (dir j)) x (dir i)) +
      (∑ i, b i x (fderiv ℝ g x (dir i))) + c x (g x)) := by
  have hFirst : fderiv ℝ f x = fderiv ℝ g x := h.fderiv_eq
  have hSecond (j : Fin 4) :
      fderiv ℝ (fun y => fderiv ℝ f y (dir j)) x =
        fderiv ℝ (fun y => fderiv ℝ g y (dir j)) x :=
    ((h.fderiv (𝕜 := ℝ)).fun_comp (fun L : V →L[ℝ] A => L (dir j))).fderiv_eq
  simp only [hFirst, hSecond, h.eq_of_nhds]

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

private theorem inv_scale_cancel {A : Type*} [AddCommGroup A] [Module ℝ A]
    (a : ℝ) (ha : a ≠ 0) (v : A) :
    a • (a⁻¹ • v) = v := by
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul]

private theorem inv_square_scale_cancel {A : Type*} [AddCommGroup A] [Module ℝ A]
    (a : ℝ) (ha : a ≠ 0) (v : A) :
    a • ((a⁻¹)^2 • v) = a⁻¹ • v := by
  rw [pow_two, mul_smul, inv_scale_cancel a ha]

private theorem square_inv_scale_cancel {A : Type*} [AddCommGroup A] [Module ℝ A]
    (a : ℝ) (ha : a ≠ 0) (v : A) :
    a^2 • (a⁻¹ • v) = a • v := by
  rw [pow_two, mul_smul, inv_scale_cancel a ha]


private theorem square_inverse_isometry_read
    {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : A ≃ₗᵢ[ℝ] V) (a : ℝ) (ha : a ≠ 0) (v : A) :
    L (a • v) = a^2 • L (a⁻¹ • v) :=
  (congrArg (fun b : A => L b) (square_inv_scale_cancel a ha v).symm).trans
    (map_smul L (a ^ 2) (a⁻¹ • v))

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_original_reference_end_operator_has_both_signed_time_drifts : literalOriginalJudgment.{u} := by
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
  intro E J g Aref Dref ad geo reducible hReg s endSide C U V F em O time dir pc EndA κ
  obtain ⟨_,hWeight,hWeightPos,hChart⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S geo reducible hReg
  obtain ⟨w,hw,hwRead,_,hwPos,_,hEnd⟩ := hChart s
  obtain ⟨_,_,hExp,hExpInv,hLog⟩ := hEnd endSide
  run_tac liftM (recordBoundary "SAME_ACTUAL_WEIGHT_AND_LOG_DERIVATIVE")
  obtain ⟨gc,B,hB,hPull,hCoeffs⟩ :=
    OriginalASDActualWeightedEndCutoffHasItsCovariantTimeCommutator.actual_weight_normalized_end_operator_has_its_literal_time_cutoff_commutator
      S geo hWeight s endSide w hw hwPos hwRead
  obtain ⟨hGramS,hGramPos,hLower,hZero,hAll⟩ := hCoeffs
  refine ⟨w,hw,hwPos,hwRead,hExp,hExpInv,gc,B,hB,hPull,?_⟩
  intro gram Γ I Bφ lower zero
  refine ⟨hGramS,hGramPos,hLower,hZero,?_⟩
  intro Fcore θ hFcore hθ hθRead z
  obtain ⟨hCore,hGeometry⟩ := hAll Fcore θ hFcore hθ hθRead z
  refine ⟨hCore,?_⟩
  intro m gi N
  obtain ⟨hO,hTime,hTimeH,T,hT,hDual,hUnit,hParallel,hTRead,hComm⟩ := hGeometry
  refine ⟨hO,hTime,hTimeH,T,hT,hDual,hUnit,hParallel,hTRead,?_⟩
  intro weight dTime N0 Nm
  run_tac liftM (recordBoundary "SAME_ACTUAL_REFERENCE_CHART_OPERATOR")
  have hSigned (a : ℝ) (f : V → ad) (hf : ContDiffOn ℝ ∞ f O)
      (x : V) (hx : x ∈ O) :
      weight (-a) x • N (fun y => weight a y • f y) x =
        N f x - (2 * a) • dTime f x - (a ^ 2 + 2 * a * κ) • f x := by
    have ha := hComm (fun t : ℝ => Real.exp (a * t)) f (exp_profile_smooth a) hf x hx
    have hLogT : (w x)⁻¹ * fderiv ℝ w x (T x) = κ := by
      rw [(hLog x hx (T x)).1, (hUnit x hx).2, mul_one]
    change N (fun y => weight a y • f y) x - weight a x • N f x =
      -(deriv (deriv (fun t : ℝ => Real.exp (a * t))) (time x) • f x) -
        (2 * deriv (fun t : ℝ => Real.exp (a * t)) (time x)) •
          (dTime f x + ((w x)⁻¹ * fderiv ℝ w x (T x)) • f x) at ha
    rw [exp_profile_first, exp_profile_second, hLogT] at ha
    exact signed_conjugation a κ (time x) (N f x) (dTime f x) (f x)
      (N (fun y => weight a y • f y) x) ha
  constructor
  · intro f hf x hx
    have h0 := hSigned (-κ) f hf x hx
    rw [neg_neg] at h0
    have hm := hSigned (-2 * κ) f hf x hx
    rw [show -(-2 * κ) = 2 * κ by ring] at hm
    exact signed_drift_differences κ (N f x) (N0 f x) (Nm f x)
      (dTime f x) (f x) h0 hm
  run_tac liftM (recordBoundary "BOTH_SIGNED_EXPONENTIAL_CONJUGATIONS")
  intro F0 f hF0 hf hfRead z' hz'
  have hRecip : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => (S.weight p)⁻¹) :=
    hWeight.inv₀ (fun p => (hWeightPos p).1.ne')
  have hRecipSq : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => ((S.weight p)⁻¹) ^ 2) := by
    have hs : (fun p : P => ((S.weight p)⁻¹)^2) =
        (fun p : P => (S.weight p)⁻¹) * (fun p : P => (S.weight p)⁻¹) := by
      funext p
      exact pow_two ((S.weight p)⁻¹)
    rw [hs]
    exact hRecip.mul hRecip
  have hwInv : ContDiffOn ℝ ∞ (fun y : V => (w y)⁻¹) U :=
    hw.inv (fun y hy => (hwPos y hy).ne')
  let F1 : ASDAdjoint.CovariantTensor E 0 := fun p => (S.weight p)⁻¹ • F0 p
  let F2 : ASDAdjoint.CovariantTensor E 0 := fun p => ((S.weight p)⁻¹)^2 • F0 p
  let f1 : V → ad := fun y => (w y)⁻¹ • f y
  let f2 : V → ad := fun y => ((w y)⁻¹)^2 • f y
  have hF1 : CovariantSobolev.SmoothTensor ad F1 :=
    smoothTensor_scale (fun p : P => (S.weight p)⁻¹) hRecip F0 hF0
  have hF2 : CovariantSobolev.SmoothTensor ad F2 :=
    smoothTensor_scale (fun p : P => ((S.weight p)⁻¹)^2) hRecipSq F0 hF0
  have hf1 : ContDiffOn ℝ ∞ f1 U := hwInv.smul hf
  have hf2 : ContDiffOn ℝ ∞ f2 U := (hwInv.pow 2).smul hf
  have hRead1 (zz : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
      f1 zz.val = C.fiberIsometry zz (F1 (pc zz) 0) := by
    dsimp only [f1,F1]
    rw [smul_apply, map_smul, hwRead zz, hfRead zz]
  have hRead2 (zz : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
      f2 zz.val = C.fiberIsometry zz (F2 (pc zz) 0) := by
    dsimp only [f2,F2]
    rw [smul_apply, map_smul, hwRead zz, hfRead zz]
  have hMul1 : (fun p : P => S.weight p • F1 p) = F0 := by
    funext p
    exact inv_scale_cancel (S.weight p) (hWeightPos p).1.ne' (F0 p)
  have hMul2 : (fun p : P => S.weight p • F2 p) = F1 := by
    funext p
    exact inv_square_scale_cancel (S.weight p) (hWeightPos p).1.ne' (F0 p)
  let a := S.weight (pc z')
  have hNonzero : a ≠ 0 := (hWeightPos (pc z')).1.ne'
  let d0 := scalarNativeDeltaCore E J g Aref Dref F0 (pc z') 0
  let d1 := scalarNativeDeltaCore E J g Aref Dref F1 (pc z') 0
  have hNative1 := (hAll F1 f1 hF1 hf1 hRead1 z').1
  have hNative2 := (hAll F2 f2 hF2 hf2 hRead2 z').1
  rw [hMul1] at hNative1
  rw [hMul2] at hNative2
  have hValue1 : C.fiberIsometry z' (a⁻¹ • d0) = N f1 z'.val := hNative1
  have hValue2 : C.fiberIsometry z' (a⁻¹ • d1) = N f2 z'.val := hNative2
  run_tac liftM (recordBoundary "TWO_APPLIED_ACTUAL_NATIVE_READS")
  have hInvSquare (y : V) (hy : y ∈ O) :
      ((w y)⁻¹)^2 = weight (-2 * κ) y := by
    change ((w y)⁻¹)^2 = Real.exp ((-2 * κ) * time y)
    have hi : (w y)⁻¹ = Real.exp (-κ * time y) := hExpInv hy
    rw [hi, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hScale1 : a = weight κ z'.val :=
    (hwRead z').symm.trans (hExp hz')
  have hScale2 : a ^ 2 = weight (2 * κ) z'.val := by
    rw [hScale1]
    change Real.exp (κ * time z'.val) ^ 2 = Real.exp ((2 * κ) * time z'.val)
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have germ1 : f1 =ᶠ[𝓝 z'.val] fun y => weight (-κ) y • f y := by
    filter_upwards [hO.mem_nhds hz'] with y hy
    exact congrArg (fun c : ℝ => c • f y) (hExpInv hy)
  have germ2 : f2 =ᶠ[𝓝 z'.val] fun y => weight (-2 * κ) y • f y := by
    filter_upwards [hO.mem_nhds hz'] with y hy
    exact congrArg (fun c : ℝ => c • f y) (hInvSquare y hy)
  have hN1 : N f1 z'.val = N (fun y => weight (-κ) y • f y) z'.val :=
    local_second_order dir gi lower zero germ1
  have hN2 : N f2 z'.val = N (fun y => weight (-2 * κ) y • f y) z'.val :=
    local_second_order dir gi lower zero germ2
  change C.fiberIsometry z' d0 = N0 f z'.val ∧
    C.fiberIsometry z' (a • d1) = Nm f z'.val
  constructor
  · calc
      C.fiberIsometry z' d0 = a • C.fiberIsometry z' (a⁻¹ • d0) := by
        rw [← map_smul, inv_scale_cancel a hNonzero]
      _ = N0 f z'.val := by
        rw [hValue1,hN1,hScale1]
  · calc
      C.fiberIsometry z' (a • d1) = a^2 • C.fiberIsometry z' (a⁻¹ • d1) :=
        square_inverse_isometry_read (C.fiberIsometry z') a hNonzero d1
      _ = Nm f z'.val := by
        rw [hValue2,hN2,hScale2]


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_reference_end_operator_has_both_signed_time_drifts

end KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceEndOperatorHasBothExactWeightSigns
