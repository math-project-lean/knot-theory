import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
open AdjointTensorEvaluation LeviCivitaSmooth

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChartSmoothScalarCorrectionGivesItsActualSmoothAdjointTensor

universe u

section LocalCotangent

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

/-- The derivative in the hypothesis is taken within the target of the actual
chart. Compare it to the derivative within the range of the model with corners
at the same point, before applying the inverse rule. -/
private theorem target_derivative_on_chart_vector
    (p : P) (Y : VectorField (n := 4) (M := P))
    (w : Model 4) (hw : w ∈ (extChartAt (𝓡 4) p).target) :
    let c := extChartAt (𝓡 4) p
    let L : Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w
    L (chartVector p Y w) = Y (c.symm w) := by
  intro c L
  let R : Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
    mfderivWithin (𝓡 4) (𝓡 4) c.symm (Set.range (⇑(𝓡 4))) w
  have hopen : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 4) p
  have hderiv : L = R := by
    unfold L R
    rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds hw),
      ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  rw [hderiv]
  let J : TangentSpace (𝓡 4) (c.symm w) →L[ℝ] Model 4 :=
    mfderiv (𝓡 4) (𝓡 4) c (c.symm w)
  have hinv : R.comp J = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) (c.symm w)) :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 4) hw
  exact congrArg (fun A : TangentSpace (𝓡 4) (c.symm w) →L[ℝ]
    TangentSpace (𝓡 4) (c.symm w) => A (Y (c.symm w))) hinv

/-- Evaluate in the target first. No identification of fibres over
propositionally equal base points is needed in this calculation. -/
private theorem chart_contraction
    (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (p : P) (Y : VectorField (n := 4) (M := P)) :
    let c := extChartAt (𝓡 4) p
    let L : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w
    let A := fun w : Model 4 => (α (c.symm w)).comp (L w)
    let f := fun x : P => α x (Y x)
    Set.EqOn (fun w => A w (chartVector p Y w)) (f ∘ c.symm) c.target := by
  intro c L A f w hw
  change α (c.symm w) (L w (chartVector p Y w)) = α (c.symm w) (Y (c.symm w))
  exact congrArg (α (c.symm w)) (target_derivative_on_chart_vector p Y w hw)

/-- The coordinates of the field and of the covector can both vary.
The smoothness of their pairing only uses the open target germ. -/
private theorem chart_contraction_smooth
    (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (p : P) (Y : VectorField (n := 4) (M := P))
    (U : Set P) (hU : IsOpen U)
    (hY : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) P)) U) :
    let c := extChartAt (𝓡 4) p
    let L : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w
    let A := fun w : Model 4 => (α (c.symm w)).comp (L w)
    let f := fun x : P => α x (Y x)
    ContDiffOn ℝ ∞ A c.target →
    ∀ w : Model 4, w ∈ c.target → c.symm w ∈ U →
      ContDiffAt ℝ ∞ (f ∘ c.symm) w := by
  intro c L A f hA w hw hwu
  have htarget : c.target ∈ 𝓝 w :=
    (isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds hw
  have hc : ContDiffAt ℝ ∞ A w := (hA w hw).contDiffAt htarget
  have hv : ContDiffAt ℝ ∞ (chartVector p Y) w :=
    chartVector_smoothAt p Y U hU hY hw hwu
  have hpair : ContDiffAt ℝ ∞ (fun z => A z (chartVector p Y z)) w :=
    hc.clm_apply hv
  apply hpair.congr_of_eventuallyEq
  filter_upwards [htarget] with z hz
  exact (chart_contraction α p Y hz).symm

/-- Transfer a scalar chart germ back to its centre, taking the inverse
identity only on the source of that chart. -/
private theorem scalar_germ_at_center
    (f : P → ℝ) (p : P) :
    let c := extChartAt (𝓡 4) p
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c p) →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ f p := by
  intro c hf
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ c p :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 4) p)
  have hcomp : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ ((f ∘ c.symm) ∘ c) p :=
    hf.contMDiffAt.comp p hc
  have hsource : c.source ∈ 𝓝 p :=
    (isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds (mem_extChartAt_source p)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hsource] with q hq
  exact congrArg f (c.left_inv hq).symm

/-- Arbitrary local smooth fields may be tested, including those for which
there is no smooth global extension. -/
private theorem local_scalar_evaluation
    (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) :
    let c := fun p : P => extChartAt (𝓡 4) p
    let L : ∀ (p : P) (w : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm w) :=
      fun p w => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target w
    (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
      (α ((c p).symm w)).comp (L p w)) (c p).target) →
    ∀ (U : Set P), IsOpen U →
    ∀ Y : VectorField (n := 4) (M := P),
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) P)) U →
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => α x (Y x)) U := by
  intro c L hα U hU Y hY p hp
  have ht : c p p ∈ (c p).target :=
    (c p).map_source (mem_extChartAt_source p)
  have hu : (c p).symm (c p p) ∈ U := by
    simpa only [c, extChartAt_to_inv] using hp
  have hat := chart_contraction_smooth α p Y U hU hY (hα p) (c p p) ht hu
  exact (scalar_germ_at_center (fun x => α x (Y x)) p hat).contMDiffWithinAt

end LocalCotangent

section AdjointSections

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The degree zero section is evaluated on the unique tuple of empty
arity. This extracts precisely the fibre element used in the product. -/
private theorem zero_slot_section
    : let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      ∀ (j : ASDAdjoint.CovariantTensor E 0),
        SmoothTensor ASDAdjoint.AdjointModel j →
        ∀ U : Set P, IsOpen U →
          ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
            (fun q => (⟨q, j q 0⟩ :
              TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U := by
  intro P
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro j hj U hU
  let Y : Fin 0 → VectorField (n := 4) (M := P) := fun _ _ => 0
  have hY : ∀ i : Fin 0,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q, Y i q⟩ : TangentBundle (𝓡 4) P)) U :=
    fun i => Fin.elim0 i
  exact tensorEvaluation_contMDiffOn E J j hj U hU Y hY

/-- Local smooth evaluation of the scalar functional suffices for the full
adjoint tensor. The scalar and the section live over the very same point. -/
private theorem smooth_from_scalar_evaluation
    : let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      let Tan := TangentSpace (𝓡 4) (M := P)
      ∀ (j : ASDAdjoint.CovariantTensor E 0)
        (α : ∀ q : P, Tan q →L[ℝ] ℝ)
        (T : ASDAdjoint.CovariantTensor E 1),
        SmoothTensor ASDAdjoint.AdjointModel j →
        (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
        (∀ (U : Set P), IsOpen U →
          ∀ Y : VectorField (n := 4) (M := P),
            ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
              (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) P)) U →
            ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => α x (Y x)) U) →
        SmoothTensor ASDAdjoint.AdjointModel T := by
  intro P
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro Tan j α T hj hval hα
  apply (originalSmoothTensor_iff_local_evaluations E J T).mpr
  intro U hU Y hY
  let f : P → ℝ := fun q => α q (Y 0 q)
  let s : ∀ q : P, ASDAdjoint.Fiber E q := fun q => j q 0
  have hf : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ f U :=
    hα U hU (Y 0) (hY 0)
  have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U :=
    zero_slot_section E J j hj U hU
  have hprod : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q, f q • s q⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U :=
    hf.smul_section hs
  apply hprod.congr
  intro q _
  exact congrArg (fun a : ASDAdjoint.Fiber E q =>
    (⟨q, a⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
    (hval q (fun i => Y i q))

end AdjointSections

theorem one_chart_smooth_scalar_correction_gives_its_actual_smooth_adjoint_tensor :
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
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j →
    let c := fun p : P => extChartAt (𝓡 4) p;
    let L : ∀ (p : P) (w : Model 4), Model 4 →L[ℝ] Tan ((c p).symm w) :=
      fun p w => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target w;
    (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
      (α ((c p).symm w)).comp (L p w)) (c p).target) →
    ∃ T : ASDAdjoint.CovariantTensor E 1, SmoothTensor ad T ∧
      (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0)
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E ad Tan j α hj c L hα
  let A : ∀ q : P, Tan q →L[ℝ] ASDAdjoint.Fiber E q :=
    fun q => (α q).smulRight (j q 0)
  let T : ASDAdjoint.CovariantTensor E 1 :=
    fun q => ContinuousMultilinearMap.ofSubsingleton ℝ (Tan q)
      (ASDAdjoint.Fiber E q) (0 : Fin 1) (A q)
  have hval : ∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0 := by
    intro q v
    rfl
  refine ⟨T, ?_, hval⟩
  exact smooth_from_scalar_evaluation E S.adjoint j α T hj hval
    (local_scalar_evaluation α hα)

private theorem checkedExpected :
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
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j →
    let c := fun p : P => extChartAt (𝓡 4) p;
    let L : ∀ (p : P) (w : Model 4), Model 4 →L[ℝ] Tan ((c p).symm w) :=
      fun p w => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target w;
    (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
      (α ((c p).symm w)).comp (L p w)) (c p).target) →
    ∃ T : ASDAdjoint.CovariantTensor E 1, SmoothTensor ad T ∧
      (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) := one_chart_smooth_scalar_correction_gives_its_actual_smooth_adjoint_tensor.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneChartSmoothScalarCorrectionGivesItsActualSmoothAdjointTensor
