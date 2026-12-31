import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCorrectionsCommuteWithTheActualCover
universe u

private def OriginalCovariantSlotChangeContract : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let g := S.metricData.metric;
  let DE := S.nativeEnd;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let P := fun p : ℕ => EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r);
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    let pc := ASDAdjoint.coverPoint ν C.chart;
    let tc := ASDAdjoint.coverTangent ν C.chart;
    let read := fun (z : U₀) (T : Y (pc z)) =>
      let f := C.unitaryFrame z;
      ofOp (f.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber (pc z)) T).comp
          f.symm.toContinuousLinearEquiv.toContinuousLinearMap));
    ∀ (gc : SmoothMetric (n := 4) Z),
      (∀ (z : U₀) (u v : Z), gc.tensor z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          g.tensor (pc z) (tc z u) (tc z v)) →
    ∀ B : Z → Z →L[ℝ] X →L[ℝ] X,
      (∀ v : Z, ContDiffOn ℝ ∞
        (fun z => (B z v : ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel)) U) →
      (∀ T : ASDWeightedGauge.EndSection E, ASDWeightedGauge.SmoothEndSection E H T →
        let f : Z → X := fun z => if hz : z ∈ U₀ then read ⟨z,hz⟩ (T (pc ⟨z,hz⟩)) else 0;
        ContDiffOn ℝ ∞ f U₀ ∧
        ∀ (z : U₀) (v : Z), fderiv ℝ f z.val v + B z.val v (f z.val) =
          read z (DE.val T (pc z) (tc z v))) →
    ∀ (q : M) (e : OpenPartialHomeomorph Z Z) (hs : e.source ⊆ U₀),
      e.target ⊆ CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q →
      ContDiffOn ℝ ∞ (fun z : Z => e z) e.source →
      ContDiffOn ℝ ∞ (fun y : Z => e.symm y) e.target →
      (∀ (z : Z) (hz : z ∈ e.source), e z = extChartAt (𝓡 4) q (pc ⟨z,hs hz⟩)) →
      (∀ (z : Z) (hz : z ∈ e.source) (v : Z),
        ∃ hbase : (extChartAt (𝓡 4) q).symm (e z) = pc ⟨z,hs hz⟩,
          tc ⟨z,hs hz⟩ v = Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) hbase)
            (mfderiv 𝓘(ℝ, Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm
                (fderiv ℝ (fun x : Z => e x) z v)))) →
    let pack := fun (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Y) p) (y : Z) =>
      (WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient X b T q γ.1 γ.2 y) : P p);
    let slot := fun (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
      (w : Fin p → Fin 4) (z : U₀) =>
        read z (T (pc z) (fun l => tc z (d (w l))));
    ∀ (p : ℕ) (w : Fin p → Fin 4) (A : Z → P p →L[ℝ] X),
      ContDiffOn ℝ ∞ A e.source →
      (∀ (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
        (z : Z) (hz : z ∈ e.source), A z (pack p T (e z)) = slot p T w ⟨z,hs hz⟩) →
    ∀ (a : CovariantSobolev.Tensor (n := 4) (V := Y) p)
      (da : CovariantSobolev.Tensor (n := 4) (V := Y) (p+1))
      (z : Z) (hz : z ∈ e.source) (i : Fin 4),
      let x : U₀ := ⟨z,hs hz⟩;
      let Γ := OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc;
      let partials : Fin 4 → P p := fun j => WithLp.toLp 2 fun γ =>
        CovariantWeakSobolev.weakPartialCoefficient X g DE.val b a da q j γ.1 γ.2 (e z);
      fderiv ℝ A z (d i) (pack p a (e z)) +
        A z (∑ j : Fin 4, (fderiv ℝ (fun y : Z => e y) z (d i)).ofLp j • partials j) =
      slot (p+1) da (Fin.cons i w) x - B z (d i) (slot p a w x) +
        ∑ l : Fin p, ∑ j : Fin 4, (Γ z (d i) (d (w l))).ofLp j •
          slot p a (Function.update w l j) x

open CovariantSobolev OriginalASDDataToCoulombQuotient

private abbrev Coord := Model 4
private abbrev EndX := ASDWeightedGauge.EndModel
private abbrev Axis := Fin 4
private abbrev dir (i : Axis) : Coord := EuclideanSpace.single i (1 : ℝ)
private abbrev BasisEnd := ASDWeightedGauge.endCoefficientBasis
private abbrev P (p : ℕ) :=
  EuclideanSpace ℝ ((Fin p → Axis) × Fin ASDWeightedGauge.endCoefficientDimension)

private theorem coordinate_expansion (v : Coord) : ∑ j : Axis, v.ofLp j • dir j = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun Axis ℝ).sum_repr v

private theorem multilinear_update_sum {ι X Y : Type*} [DecidableEq ι]
    [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    (T : ContinuousMultilinearMap ℝ (fun _ : ι => X) Y) (a : ι → X) (i : ι)
    (v : Axis → X) (c : Axis → ℝ) :
    T (Function.update a i (∑ j, c j • v j)) =
      ∑ j, c j • T (Function.update a i (v j)) := by
  let L := T.toMultilinearMap.toLinearMap a i
  change L (∑ j, c j • v j) = ∑ j, c j • L (v j)
  simp only [map_sum, map_smul]

private theorem cons_distributes {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y] (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => X) Y)
    (a : Fin p → X) (v : Axis → X) (c : Axis → ℝ) :
    T (Fin.cons (∑ j, c j • v j) a) = ∑ j, c j • T (Fin.cons (v j) a) := by
  let D := T.toMultilinearMap.toLinearMap (Fin.cons (0 : X) a) (0 : Fin (p+1))
  have hD (b : X) : T (Fin.cons b a) = D b := by
    apply congrArg T
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cons_zero, Function.update_self]
    · simp only [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero k)]
  simp only [hD, map_sum, map_smul]

section ModelMetricDual

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Coord M] [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
private theorem metric_coordinate_map_surjective (g : SmoothMetric (n := 4) M) (q : M) :
    Function.Surjective (fun v : Coord => WithLp.toLp 2 (fun j : Axis => g.tensor q v (dir j))) := by
  let L : Coord →ₗ[ℝ] Coord :=
    { toFun := fun v => WithLp.toLp 2 (fun j : Axis => g.tensor q v (dir j))
      map_add' := by
        intro x y
        apply PiLp.ext
        intro j
        simp only [map_add, add_apply, PiLp.add_apply]
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro j
        simp only [map_smul, smul_apply, PiLp.smul_apply,
          RingHom.id_apply] }
  apply LinearMap.surjective_of_injective (f := L)
  intro x y hxy
  have hz : L (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  have hAt (j : Axis) : g.tensor q (x-y) (dir j) = 0 :=
    congrArg (fun v : Coord => v.ofLp j) hz
  have hSelf : g.tensor q (x-y) (x-y) = 0 := by
    calc
      _ = g.tensor q (x-y) (∑ j, (x-y).ofLp j • dir j) :=
        congrArg (g.tensor q (x-y)) (coordinate_expansion (x-y)).symm
      _ = _ := by simp only [map_sum, map_smul, hAt, smul_zero, Finset.sum_const_zero]
  apply sub_eq_zero.mp
  by_contra h
  exact (ne_of_gt (g.positive q (x-y) h)) hSelf

private theorem metric_dual_global_fields [T2Space M] (g : SmoothMetric (n := 4) M) (q : M) :
    ∃ W : Axis → (∀ x : M, TangentSpace (𝓡 4) x),
      (∀ j, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,W j x⟩ : TangentBundle (𝓡 4) M))) ∧
      ∀ j (v : Coord), g.tensor q (W j q) v = v.ofLp j := by
  classical
  choose w hw using fun j => (metric_coordinate_map_surjective g q) (dir j)
  choose W hW hval using fun j => original_global_smooth_vector_field_with_value q (w j)
  refine ⟨W, hW, fun j v => ?_⟩
  have hf (l : Axis) : g.tensor q (W j q) (dir l) = (dir j).ofLp l := by
    rw [hval]
    exact congrArg (fun x : Coord => x.ofLp l) (hw j)
  calc
    _ = g.tensor q (W j q) (∑ l, v.ofLp l • dir l) :=
      congrArg (g.tensor q (W j q)) (coordinate_expansion v).symm
    _ = _ := by
      simp only [map_sum, map_smul, hf, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [dir]
      · intro l _ hl
        simp [dir, hl]
      · simp

end ModelMetricDual

section LocalCoverFields

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Coord M]
  [IsManifold (𝓡 4) ∞ M]

/-- Constant cover vectors push forward locally and have global smooth representatives of their germs. -/
private theorem pushed_constant_has_smooth_germ
    (f : Coord → M) (g : M → Coord) (U : Set Coord) (V : Set M)
    (hU : IsOpen U) (hV : IsOpen V) (hfg : ∀ y ∈ V, f (g y) = y)
    (hgU : MapsTo g V U)
    (hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U) (hg : ContMDiffOn (𝓡 4) (𝓡 4) ∞ g V)
    (q : M) (hq : q ∈ V) (v : Coord) :
    ∃ Y : ∀ y : M, TangentSpace (𝓡 4) y,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y,Y y⟩ : TangentBundle (𝓡 4) M)) ∧
      ∀ᶠ y in 𝓝 q, @Eq Coord (Y y)
        (mfderiv (𝓡 4) (𝓡 4) f (g y) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y)).symm v)) := by
  let Y₀ (y : M) : TangentSpace (𝓡 4) y :=
    show Coord from mfderiv (𝓡 4) (𝓡 4) f (g y)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y)).symm v)
  let k (y : M) : TangentBundle (𝓡 4) Coord :=
    ⟨g y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y)).symm v⟩
  have hk₀ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun t : Coord => (⟨t,(NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm v⟩ :
        TangentBundle (𝓡 4) Coord)) := by
    apply contMDiffOn_univ.mp
    apply contMDiffOn_vectorSpace_iff_contDiffOn.mpr
    change ContDiffOn ℝ ∞ (fun _ : Coord => v) Set.univ
    exact contDiffOn_const
  have hk : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ k V :=
    hk₀.comp_contMDiffOn hg
  have htan := hf.contMDiffOn_tangentMapWithin (m := (∞ : ℕ∞ω)) (by simp) hU.uniqueMDiffOn
  have hcomp := htan.comp hk (fun y hy => hgU hy)
  have hY : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,Y₀ y⟩ : TangentBundle (𝓡 4) M)) V := by
    apply hcomp.congr
    intro y hy
    change (⟨y, Y₀ y⟩ : TangentBundle (𝓡 4) M) =
      ⟨f (g y), mfderivWithin (𝓡 4) (𝓡 4) f U (g y)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y)).symm v)⟩
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds (hgU hy)),
      show @Eq Coord (Y₀ y) (mfderiv (𝓡 4) (𝓡 4) f (g y)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y)).symm v)) from rfl]
    exact congrArg (fun x : M => (⟨x, Y₀ y⟩ : TangentBundle (𝓡 4) M)) (hfg y hy).symm
  exact original_local_smooth_section_has_global_germ V hV q hq Y₀ hY

end LocalCoverFields

section NativeTensorValues

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)

set_option linter.style.haveILetI false in
private theorem smooth_tensor_with_prescribed_value :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (p : ℕ)
      (a : Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (x : ASDGeometry.Complement G),
      ∃ T : Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p, SmoothTensor EndX T ∧ T x = a x := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g p a x
  let M := ASDGeometry.Complement G
  let Y := ASDWeightedGauge.EndFiber E
  obtain ⟨W,hW,hWval⟩ := metric_dual_global_fields g x
  have hExt (α : Fin p → Axis) : ∃ s : ∀ q : M, Y q,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,EndX)) ∞
        (fun q => (⟨q,s q⟩ : TotalSpace EndX Y)) ∧
      s x = a x (fun i => dir (α i)) := by
    let v : Y x := a x (fun i => dir (α i))
    obtain ⟨U,hU,hSmooth⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) EndX v (k := ∞)
    obtain ⟨s,hs,he⟩ := original_local_smooth_section_has_global_germ
      (interior U) isOpen_interior x (mem_interior_iff_mem_nhds.mpr hU)
      (FiberBundle.extend EndX v) (hSmooth.mono interior_subset)
    have hx : x ∈ {q : M | s q = FiberBundle.extend EndX v q} := mem_of_mem_nhds he
    exact ⟨s,hs,hx.trans (FiberBundle.extend_apply_self _ _)⟩
  choose s hs hsval using hExt
  let T : Tensor (n := 4) (V := Y) p := fun q =>
    ∑ α : Fin p → Axis,
      (((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
        (fun i => g.tensor q (W (α i) q))).smulRight (s α q))
  have hT (q : M) (v : Fin p → TangentSpace (𝓡 4) q) :
      T q v = ∑ α : Fin p → Axis, (∏ i : Fin p, g.tensor q (W (α i) q) (v i)) • s α q := by
    simp only [T, sum_apply, ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply]
  refine ⟨T, ?_, ?_⟩
  · apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H T).mpr
    intro U hU A hA
    have hTerm (α : Fin p → Axis) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,EndX)) ∞
        (fun q => (⟨q,(∏ i : Fin p, g.tensor q (W (α i) q) (A i q)) • s α q⟩ :
          TotalSpace EndX Y)) U := by
      have hProd : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
          (fun q => ∏ i : Fin p, g.tensor q (W (α i) q) (A i q)) U :=
        contMDiffOn_finsetProd (t := Finset.univ) fun i _ =>
          LeviCivitaSmooth.metric_pairing_contMDiffOn g U hU (W (α i)) (A i)
            (hW (α i)).contMDiffOn (hA i)
      exact hProd.smul_section (hs α).contMDiffOn
    apply (ContMDiffOn.sum_section (s := Finset.univ) (fun α _ => hTerm α)).congr
    intro q hq
    exact congrArg (fun v : Y q => (⟨q,v⟩ : TotalSpace EndX Y)) (hT q (fun j => A j q))
  · apply ContinuousMultilinearMap.ext
    intro v
    rw [hT]
    have hExpand := (a x).map_sum
      (fun (i : Fin p) (j : Axis) => (show Coord from v i).ofLp j • dir j)
    have hArgs : (fun i : Fin p => ∑ j : Axis, (show Coord from v i).ofLp j • dir j) =
        (fun i : Fin p => (show Coord from v i)) := funext (fun i => coordinate_expansion (v i))
    rw [hArgs] at hExpand
    refine Eq.trans ?_ hExpand.symm
    apply Finset.sum_congr rfl
    intro α _
    rw [hsval, ← (a x).map_smul_univ]
    congr 1
    funext i
    rw [hWval]

set_option linter.style.haveILetI false in
private theorem chart_array_derivative_is_weak_partial :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ}
      (T : Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : SmoothTensor EndX T)
      (q : ASDGeometry.Complement G) (y : Coord),
      y ∈ CovariantWeakSobolev.chartDomain (n := 4) EndX (V := ASDWeightedGauge.EndFiber E) q →
      ∀ j : Axis,
        fderiv ℝ (EndTensorChartWeakGreen.tensorCoefficientArray E H BasisEnd T q) y (dir j) =
          (WithLp.toLp 2 (fun γ =>
            CovariantWeakSobolev.weakPartialCoefficient EndX g D.val BasisEnd T
              (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) q j γ.1 γ.2 y) : P p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT q y hy j
  apply PiLp.ext
  intro γ
  rw [EndTensorChartWeakGreen.tensorCoefficientArray_fderiv_component E H BasisEnd T hT q y hy]
  change _ = CovariantWeakSobolev.weakPartialCoefficient EndX g D.val BasisEnd T
    (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) q j γ.1 γ.2 y
  unfold CovariantWeakSobolev.weakPartialCoefficient
  have hCons {i : Axis} {w : Fin p → Axis} : (fun k => Fin.cases i w k) = Fin.cons i w := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  rw [hCons, EndTensorChartWeakGreen.endFirstTensor_coefficient_eq_operator E H g A D BasisEnd T hT
    q y hy j γ.1 γ.2]
  unfold EndTensorChartWeakGreen.coefficientOperator
  rw [EuclideanSpace.basisFun_apply]
  ring

end NativeTensorValues

section ChartPair

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Coord M] [IsManifold (𝓡 4) ∞ M]

private abbrev nativeMap (q : M) (e : OpenPartialHomeomorph Coord Coord) : Coord → M :=
  (extChartAt (𝓡 4) q).symm ∘ e

private abbrev coverMap (q : M) (e : OpenPartialHomeomorph Coord Coord) : M → Coord :=
  e.symm ∘ extChartAt (𝓡 4) q

private abbrev nativeOpen (q : M) (e : OpenPartialHomeomorph Coord Coord) : Set M :=
  (extChartAt (𝓡 4) q).source ∩ (extChartAt (𝓡 4) q) ⁻¹' e.target

private theorem local_chart_pair (q : M) (e : OpenPartialHomeomorph Coord Coord)
    (ht : e.target ⊆ (extChartAt (𝓡 4) q).target)
    (he : ContDiffOn ℝ ∞ (fun z : Coord => e z) e.source)
    (heInv : ContDiffOn ℝ ∞ (fun y : Coord => e.symm y) e.target) :
    IsOpen (nativeOpen q e) ∧ MapsTo (nativeMap q e) e.source (nativeOpen q e) ∧
      MapsTo (coverMap q e) (nativeOpen q e) e.source ∧
      (∀ z ∈ e.source, coverMap q e (nativeMap q e z) = z) ∧
      (∀ y ∈ nativeOpen q e, nativeMap q e (coverMap q e y) = y) ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (nativeMap q e) e.source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (coverMap q e) (nativeOpen q e) := by
  let c := extChartAt (𝓡 4) q
  have hOpen : IsOpen (nativeOpen q e) :=
    (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓡 4) q) e.open_target
  have hNative : MapsTo (nativeMap q e) e.source (nativeOpen q e) := by
    intro z hz
    have ht₀ := e.map_source hz
    refine ⟨c.map_target (ht ht₀), ?_⟩
    change c (c.symm (e z)) ∈ e.target
    rwa [c.right_inv (ht ht₀)]
  have hCover : MapsTo (coverMap q e) (nativeOpen q e) e.source :=
    fun y hy => e.map_target hy.2
  have hCN (z : Coord) (hz : z ∈ e.source) : coverMap q e (nativeMap q e z) = z := by
    change e.symm (c (c.symm (e z))) = z
    rw [c.right_inv (ht (e.map_source hz)), e.left_inv hz]
  have hNC (y : M) (hy : y ∈ nativeOpen q e) : nativeMap q e (coverMap q e y) = y := by
    change c.symm (e (e.symm (c y))) = y
    rw [e.right_inv hy.2, c.left_inv hy.1]
  refine ⟨hOpen,hNative,hCover,hCN,hNC,?_,?_⟩
  · exact (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q).comp
      he.contMDiffOn (fun z hz => ht (e.map_source hz))
  · exact heInv.contMDiffOn.comp
      ((contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := q)).mono (fun _ hy => (extChartAt_source (𝓡 4) q) ▸ hy.1))
      (fun y hy => hy.2)

end ChartPair

private def unitary_read_linear {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (f : W ≃ₗᵢ[ℂ] SU2Model) :
    ASDAdjoint.FrobeniusEnd W →ₗ[ℝ] EndX :=
  (((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toLinearEquiv.toLinearMap.comp
      f.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.toLinearMap).comp
      (ASDAdjoint.FrobeniusEnd.operatorEquiv W).toLinearEquiv.toLinearMap).restrictScalars ℝ

private theorem unitary_read_linear_value {W : Type u} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
    (f : W ≃ₗᵢ[ℂ] SU2Model) (t : ASDAdjoint.FrobeniusEnd W) :
    unitary_read_linear f t =
      (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
        (f.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd W t).comp f.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  change (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
    (f.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd W t)) = _
  exact congrArg (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm (f.conjStarAlgEquiv_apply _)

private theorem chart_apply_derivative {p : ℕ} (A : Coord → P p →L[ℝ] EndX)
    (f : Coord → P p) (e : Coord → Coord) (z v : Coord)
    (hA : DifferentiableAt ℝ A z) (hf : DifferentiableAt ℝ f (e z))
    (he : DifferentiableAt ℝ e z) :
    fderiv ℝ (fun y => A y (f (e y))) z v =
      fderiv ℝ A z v (f (e z)) +
        A z (∑ j : Axis, (fderiv ℝ e z v).ofLp j • fderiv ℝ f (e z) (dir j)) := by
  have h := (hA.hasFDerivAt.clm_apply (hf.hasFDerivAt.comp z he.hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => A y ((f ∘ e) y)) z v = _
  rw [h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
  have heq : fderiv ℝ f (e z) (fderiv ℝ e z v) =
      ∑ j : Axis, (fderiv ℝ e z v).ofLp j • fderiv ℝ f (e z) (dir j) := by
    calc
      _ = fderiv ℝ f (e z) (∑ j : Axis, (fderiv ℝ e z v).ofLp j • dir j) :=
        congrArg (fderiv ℝ f (e z)) (coordinate_expansion _).symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [heq]
  abel


set_option linter.style.haveILetI false in
theorem the_same_native_weak_tensor_partial_has_the_exact_frobenius_cover_corrections :
    OriginalCovariantSlotChangeContract.{u} := by
  classical
  intro K disk ν omega S
  dsimp only
  intro s gc hMetric B hBs hB q e hs hTarget he heInv hChange hTangent p w A hAs hRead a da z hz i
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ x : M, NormedAddCommGroup (E.Fiber x) := FramedSU2Bundle.normedFiber E
  letI : ∀ x : M, InnerProductSpace ℂ (E.Fiber x) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ x : M, NormedSpace ℝ (E.Fiber x) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ x : M, IsScalarTower ℝ ℂ (E.Fiber x) := FramedSU2Bundle.scalarTower E
  letI : ∀ x : M, FiniteDimensional ℂ (E.Fiber x) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ x : M, CompleteSpace (E.Fiber x) := ASDAdjoint.fiberCompleteSpace E
  let Y := ASDWeightedGauge.EndFiber E
  let g := S.metricData.metric
  let C := S.atlas.charts s
  let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  letI : ∀ y : Coord, Decidable (y ∈ U₀) := fun _ => Classical.propDecidable _
  let pc := ASDAdjoint.coverPoint ν C.chart
  let tc := ASDAdjoint.coverTangent ν C.chart
  let x : U₀ := ⟨z,hs hz⟩
  let y := e z
  let Γ := originalCoverChristoffelLinear gc
  let read (ξ : U₀) (v : Y (pc ξ)) : EndX :=
    let f := C.unitaryFrame ξ
    (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
      (f.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber (pc ξ)) v).comp
          f.symm.toContinuousLinearEquiv.toContinuousLinearMap))
  have hReadLin (ξ : U₀) (v : Y (pc ξ)) :
      read ξ v = unitary_read_linear (C.unitaryFrame ξ) v :=
    (unitary_read_linear_value (C.unitaryFrame ξ) v).symm
  let pack {d : ℕ} (T : Tensor (n := 4) (V := Y) d) : Coord → P d :=
    EndTensorChartWeakGreen.tensorCoefficientArray E H BasisEnd T q
  let slot {d : ℕ} (T : Tensor (n := 4) (V := Y) d) (β : Fin d → Axis) (ξ : U₀) : EndX :=
    read ξ (T (pc ξ) (fun j => tc ξ (dir (β j))))
  let part (T : Tensor (n := 4) (V := Y) p) (DT : Tensor (n := 4) (V := Y) (p+1))
      (j : Axis) : P p :=
    WithLp.toLp 2 (fun γ =>
      CovariantWeakSobolev.weakPartialCoefficient EndX g S.nativeEnd.val BasisEnd T DT q j γ.1 γ.2 y)
  let v := fderiv ℝ (fun t : Coord => e t) z (dir i)
  let φ := nativeMap q e
  let ψ := coverMap q e
  have hNativeTarget (t : Coord) (ht : t ∈ e.source) :
      e t ∈ CovariantWeakSobolev.chartDomain (n := 4) EndX (V := Y) q :=
    hTarget (e.map_source ht)
  have hy := hNativeTarget z hz
  obtain ⟨hOpen, hToNative, hToCover, hCN, hNC, hPhi, hPsi⟩ := local_chart_pair q e
    (fun t ht => (hTarget ht).1) he heInv
  have hPoint (t : Coord) (ht : t ∈ e.source) : φ t = pc ⟨t,hs ht⟩ := by
    obtain ⟨hb,_⟩ := hTangent t ht (0 : Coord)
    exact hb
  have hGerm (t : Coord) (ht : t ∈ e.source) :
      (Subtype.val ∘ φ : Coord → Completion.Ambient disk) =ᶠ[𝓝 t]
        ASDGeometry.uniformizingMap G ν C.chart := by
    filter_upwards [e.open_source.mem_nhds ht] with t' ht'
    exact congrArg Subtype.val (hPoint t' ht')
  have hPhiAt (t : Coord) (ht : t ∈ e.source) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ t :=
    (hPhi t ht).contMDiffAt (e.open_source.mem_nhds ht)
  have hDerivative (t : Coord) (ht : t ∈ e.source) (b : Coord) :
      @Eq Coord (mfderiv (𝓡 4) (𝓡 4) φ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm b))
        (tc ⟨t,hs ht⟩ b) :=
    original_complement_cover_mfderiv_eq_native_coverTangent G ν C.chart ⟨t,hs ht⟩ φ
      (hPhiAt t ht) (hGerm t ht) b
  have hPullMetric (t : Coord) (ht : t ∈ e.source) (u v : TangentSpace (𝓡 4) t) :
      gc.tensor t u v = g.tensor (φ t)
        (mfderiv (𝓡 4) (𝓡 4) φ t u) (mfderiv (𝓡 4) (𝓡 4) φ t v) :=
    original_complement_cover_actual_metric_pullback G ν C.chart g gc
      (fun ξ u v => (hMetric ξ u v).symm) ⟨t,hs ht⟩ φ (hPhiAt t ht) (hGerm t ht) u v
  have hInv (t : Coord) (ht : t ∈ e.source) :
      (mfderiv (𝓡 4) (𝓡 4) φ t).IsInvertible :=
    original_native_metric_isometry_invertible gc g t (φ t) _ (hPullMetric t ht)
  have hFields (j : Axis) := pushed_constant_has_smooth_germ φ ψ e.source (nativeOpen q e)
    e.open_source hOpen hNC hToCover hPhi hPsi (φ z) (hToNative hz) (dir j)
  choose X hXs hXgerm using hFields
  have hField (j : Axis) : (fun t => (show Coord from X j (φ t))) =ᶠ[𝓝 z]
      (fun t => (show Coord from mfderiv (𝓡 4) (𝓡 4) φ t
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (dir j)))) := by
    filter_upwards [(hPhiAt z hz).continuousAt.eventually (hXgerm j), e.open_source.mem_nhds hz] with t hyt hts
    have hct : ψ (φ t) = t := hCN t hts
    rwa [hct] at hyt
  have hValueX (j : Axis) : @Eq Coord (X j (pc x)) (tc x (dir j)) := by
    have h := (hField j).eq_of_nhds.trans (hDerivative z hz (dir j))
    exact (congrArg (fun t : M => (show Coord from X j t)) (hPoint z hz).symm).trans h
  let pull (j : Axis) := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) φ (X j)
  have hPull (j : Axis) : (fun t => NormedSpace.fromTangentSpace (𝕜 := ℝ) t (pull j t))
      =ᶠ[𝓝 z] fun _ => dir j := by
    filter_upwards [hField j, e.open_source.mem_nhds hz] with t ht htU
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) t
      ((mfderiv (𝓡 4) (𝓡 4) φ t).inverse (X j (φ t))) = dir j
    rw [(hInv t htU).inverse_apply_eq.mpr ht]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).apply_symm_apply _
  have hLC (l : Fin p) : @Eq Coord (leviCivitaFormula g (X (w l)) (X i) (pc x))
      (tc x (Γ z (dir i) (dir (w l)))) := by
    have hL := original_native_levi_civita_pullback gc g φ e.source e.open_source z hz
      (hPhiAt z hz) hInv hPullMetric (X i) (X (w l))
      ((hXs i).contMDiffAt.mdifferentiableAt (by simp))
      ((hXs (w l)).contMDiffAt.mdifferentiableAt (by simp))
    have hΓ := original_model_levi_civita_derivative_add_christoffel gc (pull (w l)) (pull i) z
    rw [(hPull (w l)).fderiv_eq, fderiv_const_apply, zero_apply, zero_add] at hΓ
    have hXi : NormedSpace.fromTangentSpace (𝕜 := ℝ) z (pull i z) = dir i := (hPull i).eq_of_nhds
    have hXw : NormedSpace.fromTangentSpace (𝕜 := ℝ) z (pull (w l) z) = dir (w l) :=
      (hPull (w l)).eq_of_nhds
    rw [hXi, hXw] at hΓ
    have hBack :
        (mfderiv (𝓡 4) (𝓡 4) φ z).inverse (leviCivitaFormula g (X (w l)) (X i) (φ z)) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (Γ z (dir i) (dir (w l))) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective
      rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply]
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) z
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) φ (leviCivitaFormula g (X (w l)) (X i)) z) = _
      rw [← hL, original_cover_christoffel_linear_value]
      exact hΓ
    have h := ((hInv z hz).inverse_apply_eq.mp hBack).trans (hDerivative z hz _)
    exact (congrArg (fun t : M => (show Coord from leviCivitaFormula g (X (w l)) (X i) t))
      (hPoint z hz).symm).trans h
  have hConsArgs (d : ℕ) (j : Axis) (β : Fin d → Axis) :
      (fun l : Fin (d+1) => tc x (dir ((Fin.cons j β : Fin (d+1) → Axis) l))) =
        Fin.cons (tc x (dir j)) (fun l => tc x (dir (β l))) := by
    funext l
    exact Fin.cases rfl (fun _ => rfl) l
  have hSmooth (T : Tensor (n := 4) (V := Y) p) (hT : SmoothTensor EndX T) :
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T hT;
      fderiv ℝ A z (dir i) (pack T y) +
        A z (∑ j : Axis, v.ofLp j • part T DT j) =
      slot DT (Fin.cons i w) x - B z (dir i) (slot T w x) +
        ∑ l : Fin p, ∑ j : Axis, (Γ z (dir i) (dir (w l))).ofLp j •
          slot T (Function.update w l j) x := by
    dsimp only
    let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T hT
    let σ : ASDWeightedGauge.EndSection E := fun q' => T q' (fun l => X (w l) q')
    have hσ : ASDWeightedGauge.SmoothEndSection E H σ := by
      exact contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H T hT
        Set.univ isOpen_univ (fun l => X (w l)) (fun l => (hXs (w l)).contMDiffOn))
    let fEnd : Coord → EndX := fun t => if ht : t ∈ U₀ then read ⟨t,ht⟩ (σ (pc ⟨t,ht⟩)) else 0
    have hBValue : fderiv ℝ fEnd z (dir i) + B z (dir i) (fEnd z) =
        read x (S.nativeEnd.val σ (pc x) (tc x (dir i))) :=
      (hB σ hσ).2 x (dir i)
    have hFd : fEnd =ᶠ[𝓝 z] fun t => A t (pack T (e t)) := by
      have hAll : ∀ᶠ t in 𝓝 z, ∀ j : Axis, @Eq Coord (X j (φ t))
          (mfderiv (𝓡 4) (𝓡 4) φ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (dir j))) :=
        Filter.eventually_all.mpr hField
      filter_upwards [hAll, e.open_source.mem_nhds hz] with t ht htU
      have hArgs (l : Fin p) : @Eq Coord (X (w l) (pc ⟨t,hs htU⟩))
          (tc ⟨t,hs htU⟩ (dir (w l))) := by
        exact (congrArg (fun q' : M => (show Coord from X (w l) q')) (hPoint t htU).symm).trans
          ((ht (w l)).trans (hDerivative t htU (dir (w l))))
      have hArgs' : (fun l : Fin p => X (w l) (pc ⟨t,hs htU⟩)) =
          fun l => tc ⟨t,hs htU⟩ (dir (w l)) := funext hArgs
      rw [show fEnd t = read ⟨t,hs htU⟩ (T (pc ⟨t,hs htU⟩)
        (fun l => X (w l) (pc ⟨t,hs htU⟩))) from dite_eq_left (hs htU), hArgs']
      exact (hRead T t htU).symm
    have hVal : fEnd z = slot T w x := hFd.eq_of_nhds.trans (hRead T z hz)
    have hPackSmooth : DifferentiableAt ℝ (pack T) y :=
      ((EndTensorChartWeakGreen.tensorCoefficientArray_contDiffOn E H BasisEnd T hT q y hy).contDiffAt
        ((EndTensorChartWeakGreen.chartDomain_isOpen E H q).mem_nhds hy)).differentiableAt (by simp)
    have hDA := chart_apply_derivative A (pack T) e z (dir i)
      (((hAs z hz).contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp))
      hPackSmooth (((he z hz).contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp))
    have hDPart (j : Axis) : fderiv ℝ (pack T) (e z) (dir j) = part T DT j :=
      chart_array_derivative_is_weak_partial E H g S.reference.val.val S.nativeEnd T hT q y hy j
    rw [hFd.fderiv_eq, hDA, hVal] at hBValue
    simp only [hDPart] at hBValue
    let fields : Fin (p+1) → VectorField (n := 4) (M := M) := Fin.cons (X i) (fun l => X (w l))
    have hFields' (l : Fin (p+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q' => (⟨q',fields l q'⟩ : TangentBundle (𝓡 4) M)) (pc x) := by
      refine Fin.cases ?_ (fun j => ?_) l
      · exact (hXs i).contMDiffAt.mdifferentiableAt (by simp)
      · exact (hXs (w j)).contMDiffAt.mdifferentiableAt (by simp)
    have hStep := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g S.nativeEnd.val T hT
      (pc x) fields hFields'
    have hStepArgs : (fun l => fields l (pc x)) = (fun l => tc x (dir (((Fin.cons i w : Fin (p+1) → Axis) l)))) := by
      funext l
      exact Fin.cases (hValueX i) (fun j => hValueX (w j)) l
    rw [hStepArgs] at hStep
    let Re := unitary_read_linear (C.unitaryFrame x)
    have hStepRead := congrArg Re hStep
    change Re (S.nativeEnd.val σ (pc x) (X i (pc x)) -
        ∑ l : Fin p, T (pc x) (fun j => Function.update (fun l => X (w l)) l
          (leviCivitaFormula g (X (w l)) (X i)) j (pc x))) = Re (DT (pc x)
            (fun l => tc x (dir (((Fin.cons i w : Fin (p+1) → Axis) l))))) at hStepRead
    have hRe (val : Y (pc x)) : Re val = read x val := (hReadLin x val).symm
    rw [map_sub Re, map_sum Re] at hStepRead
    simp only [hValueX, hRe] at hStepRead
    have hSlot (l : Fin p) : read x (T (pc x) (fun j => Function.update (fun l => X (w l)) l
          (leviCivitaFormula g (X (w l)) (X i)) j (pc x))) =
        ∑ j : Axis, (Γ z (dir i) (dir (w l))).ofLp j • slot T (Function.update w l j) x := by
      let b := Γ z (dir i) (dir (w l))
      have hUpdate : (fun j => Function.update (fun l => X (w l)) l
          (leviCivitaFormula g (X (w l)) (X i)) j (pc x)) =
          Function.update (fun j => tc x (dir (w j))) l (tc x b) := by
        funext j
        by_cases heq : j = l
        · subst j
          simpa only [Function.update_self, b] using hLC l
        · simp only [Function.update_of_ne heq, hValueX]
      have hb : tc x b = ∑ j : Axis, b.ofLp j • tc x (dir j) := by
        calc
          _ = tc x (∑ j : Axis, b.ofLp j • dir j) := congrArg (tc x) (coordinate_expansion b).symm
          _ = _ := by simp only [map_sum, map_smul]
      have hMulti := multilinear_update_sum (X := TangentSpace (𝓡 4) (pc x)) (Y := Y (pc x)) (T (pc x))
        (fun j => tc x (dir (w j))) l (fun j => tc x (dir j)) (fun j => b.ofLp j)
      rw [hUpdate, hb, hMulti, hReadLin x, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, ← hReadLin x]
      congr 1
      apply congrArg (read x)
      apply congrArg (T (pc x))
      funext k
      by_cases hkl : k = l
      · subst k
        simp [Function.update_self]
      · simp [Function.update_of_ne hkl]
    simp only [hSlot] at hStepRead
    change _ = slot DT (Fin.cons i w) x at hStepRead
    rw [← hStepRead, ← hBValue]
    abel


  let slice (DT : Tensor (n := 4) (V := Y) (p+1)) (j : Axis) : Tensor (n := 4) (V := Y) p :=
    fun q' =>
      { toMultilinearMap := (DT q').toMultilinearMap.curryLeft
          (show TangentSpace (𝓡 4) q' from chartFrame q y j)
        cont := by
          change Continuous (fun a' : Fin p → TangentSpace (𝓡 4) q' =>
            DT q' (Fin.cons (show TangentSpace (𝓡 4) q' from chartFrame q y j) a'))
          refine (DT q').cont.comp ?_
          apply continuous_pi
          intro l
          exact Fin.cases continuous_const (fun k => continuous_apply k) l }
  have hSlice (DT : Tensor (n := 4) (V := Y) (p+1)) (j : Axis)
      (γ : (Fin p → Axis) × Fin ASDWeightedGauge.endCoefficientDimension) :
      (pack (slice DT j) y).ofLp γ =
        CovariantWeakSobolev.tensorCoefficient EndX BasisEnd DT q
          (fun l => Fin.cases j γ.1 l) γ.2 y := by
    change CovariantWeakSobolev.tensorCoefficient EndX BasisEnd (slice DT j) q γ.1 γ.2 y = _
    unfold CovariantWeakSobolev.tensorCoefficient
    have heq : (fun l => chartFrame q y (Fin.cases j γ.1 l)) =
        Fin.cons (chartFrame q y j) (fun l => chartFrame q y (γ.1 l)) := by
      funext l
      exact Fin.cases rfl (fun _ => rfl) l
    rw [heq]
    rfl
  have hHead : (∑ j : Axis, v.ofLp j • (show Coord from chartFrame q y j)) = tc x (dir i) := by
    obtain ⟨hb,hbT⟩ := hTangent z hz (dir i)
    have hTransport {q₁ q₂ : M} (hh : q₁ = q₂) (v₀ : TangentSpace (𝓡 4) q₁) :
        @Eq Coord (Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) hh) v₀) v₀ := by
      subst q₂
      rfl
    let L : Coord →L[ℝ] Coord :=
      (mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) q).symm y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    have hV : tc x (dir i) = L v := hbT.trans (hTransport hb _)
    have hDir (j : Axis) : L (dir j) = chartFrame q y j := by
      simp only [L, chartFrame, EuclideanSpace.basisFun_apply]
      rfl
    calc
      _ = ∑ j : Axis, v.ofLp j • L (dir j) := by simp only [hDir]
      _ = L (∑ j : Axis, v.ofLp j • dir j) := by simp only [map_sum, map_smul]
      _ = _ := (congrArg L (coordinate_expansion v)).trans hV.symm
  have hPrincipal (DT : Tensor (n := 4) (V := Y) (p+1)) :
      A z (∑ j : Axis, v.ofLp j • pack (slice DT j) y) = slot DT (Fin.cons i w) x := by
    have hC (j : Axis) : slot (slice DT j) w x =
        read x (DT (pc x) (Fin.cons (show Coord from chartFrame q y j)
          (fun l => tc x (dir (w l))))) := by
      rfl
    calc
      _ = ∑ j : Axis, v.ofLp j • slot (slice DT j) w x := by
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        exact congrArg (fun b : EndX => v.ofLp j • b) (hRead (slice DT j) z hz)
      _ = read x (∑ j : Axis, v.ofLp j • DT (pc x)
          (Fin.cons (show Coord from chartFrame q y j) (fun l => tc x (dir (w l))))) := by
        simp only [hC, hReadLin x, map_sum, map_smul]
      _ = _ := by
        rw [← cons_distributes, hHead]
        change _ = read x (DT (pc x) (fun l => tc x (dir (((Fin.cons i w : Fin (p+1) → Axis) l)))))
        rw [hConsArgs]
  let low (T : Tensor (n := 4) (V := Y) p) (j : Axis) : P p :=
    WithLp.toLp 2 (fun γ =>
      -(∑ input : Fin ASDWeightedGauge.endCoefficientDimension,
        CovariantWeakSobolev.connectionCoefficient EndX S.nativeEnd.val BasisEnd q j γ.2 input y *
        CovariantWeakSobolev.tensorCoefficient EndX BasisEnd T q γ.1 input y) +
      ∑ l : Fin p, ∑ k : Axis, christoffel g q y k j (γ.1 l) *
        CovariantWeakSobolev.tensorCoefficient EndX BasisEnd T q (Function.update γ.1 l k) γ.2 y)
  have hSplit (T : Tensor (n := 4) (V := Y) p) (DT : Tensor (n := 4) (V := Y) (p+1)) (j : Axis) :
      part T DT j = pack (slice DT j) y + low T j := by
    apply PiLp.ext
    intro γ
    simp only [part, low, PiLp.add_apply, hSlice]
    unfold CovariantWeakSobolev.weakPartialCoefficient
    ring
  have hAssemble (T : Tensor (n := 4) (V := Y) p) (DT : Tensor (n := 4) (V := Y) (p+1)) :
      A z (∑ j : Axis, v.ofLp j • part T DT j) =
        slot DT (Fin.cons i w) x + A z (∑ j : Axis, v.ofLp j • low T j) := by
    simp only [hSplit, smul_add, Finset.sum_add_distrib, map_add, hPrincipal]
  obtain ⟨T,hT,hTa⟩ := smooth_tensor_with_prescribed_value E H g p a (pc x)
  let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T hT
  have hTa' : T (φ z) = a (φ z) := by rw [hPoint z hz]; exact hTa
  have hCoeff (β : Fin p → Axis) (j : Fin ASDWeightedGauge.endCoefficientDimension) :
      CovariantWeakSobolev.tensorCoefficient EndX BasisEnd T q β j y =
        CovariantWeakSobolev.tensorCoefficient EndX BasisEnd a q β j y := by
    unfold CovariantWeakSobolev.tensorCoefficient
    rw [show (extChartAt (𝓡 4) q).symm y = φ z from rfl, hTa']
  have hPack : pack T y = pack a y := by
    apply PiLp.ext
    intro γ
    exact hCoeff γ.1 γ.2
  have hLow : low T = low a := by
    funext j
    simp only [low, hCoeff]
  have hSlotAt (β : Fin p → Axis) : slot T β x = slot a β x := by
    simp only [slot, hTa]
  have hSmooth' : fderiv ℝ A z (dir i) (pack T y) + A z (∑ j : Axis, v.ofLp j • part T DT j) =
      slot DT (Fin.cons i w) x - B z (dir i) (slot T w x) +
        ∑ l : Fin p, ∑ j : Axis, (Γ z (dir i) (dir (w l))).ofLp j •
          slot T (Function.update w l j) x := hSmooth T hT
  rw [hAssemble T DT, hPack, hLow] at hSmooth'
  simp only [hSlotAt] at hSmooth'
  let lhs := fderiv ℝ A z (dir i) (pack a y) + A z (∑ j : Axis, v.ofLp j • low a j)
  let rhs := -(B z (dir i) (slot a w x)) +
    ∑ l : Fin p, ∑ j : Axis, (Γ z (dir i) (dir (w l))).ofLp j • slot a (Function.update w l j) x
  have hLower : lhs = rhs := by
    apply add_left_cancel (a := slot DT (Fin.cons i w) x)
    calc
      _ = fderiv ℝ A z (dir i) (pack a y) +
          (slot DT (Fin.cons i w) x + A z (∑ j : Axis, v.ofLp j • low a j)) := by dsimp only [lhs]; abel
      _ = slot DT (Fin.cons i w) x - B z (dir i) (slot a w x) +
          ∑ l : Fin p, ∑ j : Axis, (Γ z (dir i) (dir (w l))).ofLp j •
            slot a (Function.update w l j) x := hSmooth'
      _ = _ := by dsimp only [rhs]; abel
  change fderiv ℝ A z (dir i) (pack a y) + A z (∑ j : Axis, v.ofLp j • part a da j) =
    slot da (Fin.cons i w) x - B z (dir i) (slot a w x) +
      ∑ l : Fin p, ∑ j : Axis, (Γ z (dir i) (dir (w l))).ofLp j • slot a (Function.update w l j) x
  rw [hAssemble a da]
  calc
    _ = slot da (Fin.cons i w) x + lhs := by dsimp only [lhs]; abel
    _ = slot da (Fin.cons i w) x + rhs := congrArg (fun t : EndX => slot da (Fin.cons i w) x + t) hLower
    _ = _ := by dsimp only [rhs]; abel

end KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCorrectionsCommuteWithTheActualCover
