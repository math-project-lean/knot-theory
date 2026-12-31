import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryColorL2HasItsActualTimeSlices

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarComplexificationHasTheActualFourierInput

universe u v

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
open KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryColorL2HasItsActualTimeSlices

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let time ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B1020_BOUNDARY {label} {time}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Pair (H : Type*) := WithLp 2 (H × H)

section Pairing

variable {A H : Type*} [MeasurableSpace A] [NormedAddCommGroup H]

section PairingLinearMaps

variable [NormedSpace ℝ H]

private def pairFirst (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Pair F →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ F F).comp (WithLp.prodContinuousLinearEquiv 2 ℝ F F).toContinuousLinearMap

private def pairSecond (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Pair F →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ F F).comp (WithLp.prodContinuousLinearEquiv 2 ℝ F F).toContinuousLinearMap

private def pairInl : H →L[ℝ] Pair H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ H H)

private def pairInr : H →L[ℝ] Pair H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ H H)

private def pairCurvesLinear (μ : Measure A) : Pair (Lp H 2 μ) →ₗ[ℝ] Lp (Pair H) 2 μ :=
  (((pairInl (H := H)).compLpₗ 2 μ).comp (pairFirst (Lp H 2 μ)).toLinearMap) +
  (((pairInr (H := H)).compLpₗ 2 μ).comp (pairSecond (Lp H 2 μ)).toLinearMap)

private theorem pairCurvesLinear_values (μ : Measure A) (a : Pair (Lp H 2 μ)) :
    ∀ᵐ t ∂μ, pairCurvesLinear μ a t = WithLp.toLp 2 (a.fst t, a.snd t) := by
  let L := pairInl (H := H)
  let R := pairInr (H := H)
  change ∀ᵐ t ∂μ, (L.compLp a.fst + R.compLp a.snd) t = WithLp.toLp 2 (a.fst t, a.snd t)
  filter_upwards [Lp.coeFn_add (L.compLp a.fst) (R.compLp a.snd),
    L.coeFn_compLp a.fst, R.coeFn_compLp a.snd] with t hSum hL hR
  change (L.compLp a.fst + R.compLp a.snd) t = L.compLp a.fst t + R.compLp a.snd t at hSum
  rw [hSum,hL,hR]
  change WithLp.toLp 2 (a.fst t, (0 : H)) + WithLp.toLp 2 ((0 : H), a.snd t) = _
  simp only [← WithLp.toLp_add,Prod.mk_add_mk,add_zero,zero_add]

private theorem pairCurvesLinear_surjective (μ : Measure A) :
    Function.Surjective (pairCurvesLinear (H := H) μ) := by
  intro g
  let f₁ := (pairFirst H).compLp g
  let f₂ := (pairSecond H).compLp g
  refine ⟨WithLp.toLp 2 (f₁,f₂),Lp.ext ?_⟩
  filter_upwards [pairCurvesLinear_values μ (WithLp.toLp 2 (f₁,f₂)),
    (pairFirst H).coeFn_compLp g, (pairSecond H).coeFn_compLp g] with t hPair h₁ h₂
  rw [hPair]
  change WithLp.toLp 2 (f₁ t,f₂ t) = g t
  rw [show f₁ t = (g t).fst from h₁,show f₂ t = (g t).snd from h₂]
  rfl

end PairingLinearMaps

private theorem lp_norm_sq_integral {F X : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure X} (g : Lp F 2 μ) :
    ‖g‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq g,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

variable [InnerProductSpace ℝ H]

private theorem pairCurvesLinear_norm (μ : Measure A) (a : Pair (Lp H 2 μ)) :
    ‖pairCurvesLinear μ a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [lp_norm_sq_integral,WithLp.prod_norm_sq_eq_of_L2,lp_norm_sq_integral a.fst,lp_norm_sq_integral a.snd]
  have hi (x : Lp H 2 μ) : Integrable (fun t => ‖x t‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  rw [← integral_add (hi a.fst) (hi a.snd)]
  apply integral_congr_ae
  filter_upwards [pairCurvesLinear_values μ a] with t ht
  rw [ht,WithLp.prod_norm_sq_eq_of_L2]
  rfl

private def pairCurves (μ : Measure A) : Pair (Lp H 2 μ) ≃ₗᵢ[ℝ] Lp (Pair H) 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := pairCurvesLinear μ
      norm_map' := pairCurvesLinear_norm μ }
    (pairCurvesLinear_surjective μ)

private theorem pairCurves_values (μ : Measure A) (a : Pair (Lp H 2 μ)) :
    ∀ᵐ t ∂μ, pairCurves μ a t = WithLp.toLp 2 (a.fst t,a.snd t) :=
  pairCurvesLinear_values μ a

end Pairing

run_cmd recordBoundary "L2_PAIR_ISOMETRY_ONTO_AND_VALUES_END"

section ValueIsometry

variable {A H V : Type*} [MeasurableSpace A]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

private def valueLinearIsometry (μ : Measure A) (read : H ≃ₗᵢ[ℝ] V) :
    Lp H 2 μ →ₗᵢ[ℝ] Lp V 2 μ := by
  let L := read.toLinearIsometry.toContinuousLinearMap
  refine { toLinearMap := L.compLpₗ 2 μ, norm_map' := ?_ }
  intro f
  change ‖L.compLp f‖ = ‖f‖
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f)
  filter_upwards [L.coeFn_compLp f] with t ht
  rw [ht]
  exact read.norm_map (f t)

private theorem valueLinearIsometry_onto (μ : Measure A) (read : H ≃ₗᵢ[ℝ] V) :
    Function.Surjective (valueLinearIsometry μ read) := by
  let L := read.toLinearIsometry.toContinuousLinearMap
  let R := read.symm.toLinearIsometry.toContinuousLinearMap
  intro g
  refine ⟨R.compLp g,Lp.ext ?_⟩
  change L.compLp (R.compLp g) =ᵐ[μ] g
  filter_upwards [L.coeFn_compLp (R.compLp g),R.coeFn_compLp g] with t hL hR
  rw [hL,hR]
  exact read.apply_symm_apply (g t)

private def valueEquiv (μ : Measure A) (read : H ≃ₗᵢ[ℝ] V) :
    Lp H 2 μ ≃ₗᵢ[ℝ] Lp V 2 μ :=
  LinearIsometryEquiv.ofSurjective (valueLinearIsometry μ read) (valueLinearIsometry_onto μ read)

private theorem valueEquiv_values (μ : Measure A) (read : H ≃ₗᵢ[ℝ] V) (f : Lp H 2 μ) :
    ∀ᵐ t ∂μ, valueEquiv μ read f t = read (f t) :=
  read.toLinearIsometry.toContinuousLinearMap.coeFn_compLp f

end ValueIsometry

run_cmd recordBoundary "POINTWISE_ORIGINAL_COMPLEXIFICATION_ISOMETRY_END"

section ComplexTime

variable {A F H V : Type*} [MeasurableSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def complexTime (μ : Measure A) (channel : F ≃ₗᵢ[ℝ] Lp H 2 μ)
    (read : V ≃ₗᵢ[ℝ] Pair H) : Pair F ≃ₗᵢ[ℝ] Lp V 2 μ :=
  (LinearIsometryEquiv.withLpProdCongr 2 channel channel).trans
    ((pairCurves μ).trans (valueEquiv μ read.symm))

private theorem complexTime_values (μ : Measure A) (channel : F ≃ₗᵢ[ℝ] Lp H 2 μ)
    (read : V ≃ₗᵢ[ℝ] Pair H) (a : Pair F) :
    ∀ᵐ t ∂μ, read (complexTime μ channel read a t) =
      WithLp.toLp 2 (channel a.fst t,channel a.snd t) := by
  let b := LinearIsometryEquiv.withLpProdCongr 2 channel channel a
  let c := pairCurves μ b
  filter_upwards [valueEquiv_values μ read.symm c,pairCurves_values μ b] with t hv hp
  change read (valueEquiv μ read.symm c t) = _
  rw [hv,read.apply_symm_apply]
  exact hp

private theorem complexTime_rotation [NormedSpace ℂ V]
    (μ : Measure A) (channel : F ≃ₗᵢ[ℝ] Lp H 2 μ) (read : V ≃ₗᵢ[ℝ] Pair H)
    (hI : ∀ x, read (Complex.I • x) = WithLp.toLp 2 (-(read x).snd,(read x).fst)) (a : Pair F) :
    complexTime μ channel read (WithLp.toLp 2 (-a.snd,a.fst)) =
      (Complex.I : ℂ) • complexTime μ channel read a := by
  apply Lp.ext
  let U := complexTime μ channel read
  let b := WithLp.toLp 2 (-a.snd,a.fst)
  change U b =ᵐ[μ] ((Complex.I : ℂ) • U a : Lp V 2 μ)
  filter_upwards [complexTime_values μ channel read b, complexTime_values μ channel read a,
    Lp.coeFn_smul Complex.I (U a),Lp.coeFn_neg (channel a.snd)] with t hb ha hs hn
  apply read.injective
  change (Complex.I • U a : Lp V 2 μ) t = Complex.I • U a t at hs
  rw [hs,hI,ha,hb]
  change WithLp.toLp 2 (channel (-a.snd) t,channel a.fst t) =
    WithLp.toLp 2 (-(channel a.snd t),channel a.fst t)
  rw [map_neg channel]
  exact congrArg (fun y : H => WithLp.toLp 2 (y,channel a.fst t)) hn

end ComplexTime

run_cmd recordBoundary "ORIGINAL_IMAGINARY_ROTATION_END"

private theorem nested_end_ae {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    (μ : Measure B) (τ : Measure A) [SFinite μ] [SFinite τ] {p : B × A → Prop}
    (h : ∀ᵐ x ∂(μ.prod τ), p x) : ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, p (y,t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := τ) (ν := μ)).quasiMeasurePreserving.ae h)

section ZeroExtension

variable {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V]

private theorem zeroExtension_mem (μ : Measure A) {s : Set A} (hs : MeasurableSet s)
    (g : Lp V 2 (μ.restrict s)) : MemLp (s.indicator (fun t => g t)) 2 μ :=
  (memLp_indicator_iff_restrict hs).mpr (Lp.memLp g)

private def zeroExtensionFun (μ : Measure A) {s : Set A} (hs : MeasurableSet s)
    (g : Lp V 2 (μ.restrict s)) : Lp V 2 μ :=
  (zeroExtension_mem μ hs g).toLp (s.indicator (fun t => g t))

private theorem zeroExtensionFun_values (μ : Measure A) {s : Set A} (hs : MeasurableSet s)
    (g : Lp V 2 (μ.restrict s)) :
    (fun t => zeroExtensionFun μ hs g t) =ᵐ[μ] s.indicator (fun t => g t) :=
  (zeroExtension_mem μ hs g).coeFn_toLp

variable [NormedSpace ℂ V]

private def zeroExtension (μ : Measure A) {s : Set A} (hs : MeasurableSet s) :
    Lp V 2 (μ.restrict s) →ₗᵢ[ℂ] Lp V 2 μ where
  toFun := zeroExtensionFun μ hs
  map_add' := by
    intro f g
    apply Lp.ext
    have he := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add f g)
    filter_upwards [he,zeroExtensionFun_values μ hs (f+g),zeroExtensionFun_values μ hs f,
      zeroExtensionFun_values μ hs g,Lp.coeFn_add (zeroExtensionFun μ hs f) (zeroExtensionFun μ hs g)]
      with t hRes hSum hf hg hAdd
    change zeroExtensionFun μ hs (f+g) t = (zeroExtensionFun μ hs f + zeroExtensionFun μ hs g) t
    change (zeroExtensionFun μ hs f + zeroExtensionFun μ hs g) t =
      zeroExtensionFun μ hs f t + zeroExtensionFun μ hs g t at hAdd
    rw [hSum,hRes,hAdd,hf,hg]
    by_cases ht : t ∈ s
    · simp only [Set.indicator_of_mem ht,Pi.add_apply]
    · simp only [Set.indicator_of_notMem ht,add_zero]
  map_smul' := by
    intro c f
    apply Lp.ext
    have he := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul c f)
    filter_upwards [he,zeroExtensionFun_values μ hs (c • f),zeroExtensionFun_values μ hs f,
      Lp.coeFn_smul c (zeroExtensionFun μ hs f)] with t hRes hMul hf hSMul
    change (c • zeroExtensionFun μ hs f : Lp V 2 μ) t = c • zeroExtensionFun μ hs f t at hSMul
    change zeroExtensionFun μ hs (c • f) t = (c • zeroExtensionFun μ hs f : Lp V 2 μ) t
    rw [hMul,hRes,hSMul,hf]
    by_cases ht : t ∈ s
    · simp only [Set.indicator_of_mem ht,Pi.smul_apply]
    · simp only [Set.indicator_of_notMem ht,smul_zero]
  norm_map' := by
    intro g
    change ‖zeroExtensionFun μ hs g‖ = ‖g‖
    rw [zeroExtensionFun,Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hs,← Lp.norm_def]

private theorem zeroExtension_values (μ : Measure A) {s : Set A} (hs : MeasurableSet s)
    (g : Lp V 2 (μ.restrict s)) :
    (fun t => zeroExtension μ hs g t) =ᵐ[μ] s.indicator (fun t => g t) :=
  zeroExtensionFun_values μ hs g

end ZeroExtension

run_cmd recordBoundary "COMPLEX_LINEAR_FOURIER_ZERO_EXTENSION_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem same_original_physical_end_colors_supply_the_exact_complex_time_l2_input :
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let dt := (volume : Measure ℝ);
  let dtTail := dt.restrict timeSet;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap
        (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let Input := fun e : Bool => WithLp 2 (Lp Color 2 (physVol e) × Lp Color 2 (physVol e));
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
        (∀ e u, let xy := WithLp.ofLp (readScalar e u);
          readScalar e ((Complex.I : ℂ) • u) = WithLp.toLp 2 (-xy.2,xy.1)) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∃ (U : ∀ e, Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail)
          (zeroExtend : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt),
          (∀ e (a : Input e),
            U e (WithLp.toLp 2 (-a.snd,a.fst)) = (Complex.I : ℂ) • U e a) ∧
          (∀ e (a : Input e), ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
             let xy := WithLp.ofLp (readScalar e ((U e a) t.val));
             xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) ∧
          (∀ (g : Lp V 2 dtTail), (fun t => zeroExtend g t) =ᵐ[dt]
            timeSet.indicator (fun t => g t))
:= by
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap Color EndR
    dt dtTail hS region readTime hOpen hRegion hTime physVol Input V vNorm vInner vComplete readScalar hI
  let : MeasurableSpace P := borel P
  obtain ⟨cyl,hPoint,hRead,hMeasure,L,hL,_,_⟩ :=
    actual_end_scalar_color_space_transports_isometrically_with_exact_values S
      hS region readTime hOpen hRegion hTime
  have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hS.metric.1
  let : SigmaFinite timeVol := SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe isOpen_Ioi.measurableSet]
    infer_instance)
  have hTail (e : Bool) :
      ∃ W : Lp Color 2 (cylVol e) ≃ₗᵢ[ℝ] Lp (EndR e) 2 dtTail,
        ∀ f : Lp Color 2 (cylVol e), ∀ᵐ t : Time ∂timeVol, ∀ᵐ y ∂baseVol e,
          (W f t.val : EndR e) y = f (y,t) := by
    obtain ⟨_,W,_,_,hW,_⟩ :=
      actual_boundary_color_product_L2_is_the_same_space_of_time_slices (ASDGeometry.endKnot (K := K) e) (ν : ℝ) hν
    exact ⟨W,hW⟩
  choose W hW using hTail
  let channel (e : Bool) : Lp Color 2 (physVol e) ≃ₗᵢ[ℝ] Lp (EndR e) 2 dtTail := (L e).trans (W e)
  have hChannel (e : Bool) (f : Lp Color 2 (physVol e)) :
      ∀ᵐ t : Time ∂timeVol, ∀ᵐ y ∂baseVol e, (channel e f t.val : EndR e) y = f (cyl e (y,t)) := by
    let : IsFiniteMeasure (baseVol e) :=
      KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_isFinite
        (ASDGeometry.endKnot (K := K) e) hν
    filter_upwards [hW e (L e f),nested_end_ae (baseVol e) timeVol (hL e f)] with t hSlice hPhysical
    filter_upwards [hSlice,hPhysical] with y hs hp
    exact hs.trans hp
  let U (e : Bool) : Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail := complexTime dtTail (channel e) (readScalar e)
  let Z : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt := zeroExtension dt isOpen_Ioi.measurableSet
  refine ⟨cyl,hPoint,hRead,hMeasure,U,Z,?_,?_,?_⟩
  · intro e a
    exact complexTime_rotation dtTail (channel e) (readScalar e) (hI e) a
  · intro e a
    have hPres : MeasurePreserving (Subtype.val : Time → ℝ) timeVol dtTail :=
      measurePreserving_subtype_coe isOpen_Ioi.measurableSet
    have hVals := hPres.quasiMeasurePreserving.ae (complexTime_values dtTail (channel e) (readScalar e) a)
    filter_upwards [hVals,hChannel e a.fst,hChannel e a.snd] with t ht h₁ h₂
    filter_upwards [h₁,h₂] with y hy₁ hy₂
    exact ⟨(congrArg (fun p : Pair (EndR e) => p.fst y) ht).trans hy₁,
      (congrArg (fun p : Pair (EndR e) => p.snd y) ht).trans hy₂⟩
  · intro g
    exact zeroExtension_values dt isOpen_Ioi.measurableSet g

run_cmd recordBoundary "EXACT_ORIGINAL_FOURIER_INPUT_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarComplexificationHasTheActualFourierInput
