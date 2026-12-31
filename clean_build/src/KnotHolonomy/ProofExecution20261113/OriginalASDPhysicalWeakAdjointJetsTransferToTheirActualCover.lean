import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantAxisSlotsHaveOneSmoothDeckCore
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedAxisSlotsTransferTheirActualTestsAndAssembleInL2

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 300000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
universe u

private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev AxisCoeff (rank : ℕ) := EuclideanSpace ℝ (Fin rank)

private abbrev flat (B : Set Coord) := (volume : Measure Coord).restrict B
private abbrev weighted (B : Set Coord) (ρ : Coord → ℝ) :=
  (flat B).withDensity (fun x => ENNReal.ofReal (ρ x))
private abbrev dir (i : Fin 4) : Coord := EuclideanSpace.single i (1 : ℝ)

private abbrev AxisTensor (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin p => Coord) A

private abbrev AxisIndex (rank p : ℕ) := TensorHSReadout.Index 4 rank p

private abbrev axisBasis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axisCoord_surjective {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank p : ℕ} (b : OrthonormalBasis (Fin rank) ℝ A) :
    Function.Surjective (TensorHSReadout.coord (p := p) axisBasis b) := by
  classical
  intro z
  let value (a : Fin p → Fin 4) := b.repr.symm (WithLp.toLp 2 (fun j => z (a, j)))
  let coord (i : Fin 4) : Coord →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (axisBasis.toBasis.coord i)
  let T : AxisTensor A p :=
    ∑ a : Fin p → Fin 4, (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (value a)).compContinuousLinearMap (fun j => coord (a j))
  have hcoord (i j : Fin 4) : coord i (axisBasis j) = if j = i then 1 else 0 := by
    simp [coord, Module.Basis.coord_apply, eq_comm]
  have hT (a : Fin p → Fin 4) : T (fun j => axisBasis (a j)) = value a := by
    simp only [T, sum_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, hcoord]
    calc
      _ = (∏ j : Fin p, if a j = a j then (1 : ℝ) else 0) • value a := by
        apply Finset.sum_eq_single a
        · intro c _ hca
          have hn : ∃ j, a j ≠ c j := by
            by_contra hn
            apply hca
            funext j
            exact (not_ne_iff.mp (fun hj => hn ⟨j, hj⟩)).symm
          obtain ⟨j, hj⟩ := hn
          have hz : (∏ j : Fin p, if a j = c j then (1 : ℝ) else 0) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ j)
            simp [hj]
          rw [hz, zero_smul]
        · simp
      _ = _ := by simp
  refine ⟨T, ?_⟩
  apply PiLp.ext
  rintro ⟨a, i⟩
  rw [TensorHSReadout.coord_apply, hT, real_inner_comm, ← b.repr_apply_apply]
  simp [value]

private def axisCoordEquiv {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank : ℕ} (p : ℕ) (b : OrthonormalBasis (Fin rank) ℝ A) :
    AxisTensor A p ≃ₗ[ℝ] EuclideanSpace ℝ (AxisIndex rank p) :=
  LinearEquiv.ofBijective (TensorHSReadout.coord (p := p) axisBasis b)
    ⟨TensorHSReadout.coord_injective axisBasis b, axisCoord_surjective b⟩

private def packedAxisCoord {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank : ℕ} (p : ℕ) (b : OrthonormalBasis (Fin rank) ℝ A) :
    AxisTensor A p ≃ₗ[ℝ] AxisCoeff (Fintype.card (AxisIndex rank p)) :=
  (axisCoordEquiv p b).trans
    (((EuclideanSpace.basisFun (AxisIndex rank p) ℝ).reindex (Fintype.equivFin _)).repr.toLinearEquiv)


open private originalAxisTensorLift originalAxisTensorLift_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas

section NativeAdjointChart

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_complement_uniformizing_map_smooth_local_inverse
    original_complement_cover_mfderiv_eq_native_coverTangent
    original_actual_off_axis_cover_point_is_smooth
    original_actual_cover_adjoint_coefficient_of_smooth_native_section)

open private actual_cover_chart_smooth assemble_ordinary_chart tangent_transport_model
  transportLinear transportLinear_section transported_tensor_value chart_direction_expansion from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding

private abbrev Coefficients (p r : ℕ) := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r)

private def chartCoefficientProjection {p r : ℕ} (γ : (Fin p → Fin 4) × Fin r) : Coefficients p r →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : (Fin p → Fin 4) × Fin r => ℝ) γ

private def adjointTensorRecode {p r : ℕ} (e : Coord → Coord) (word : Fin p → Fin 4)
    (R : Fin r → Coord → ASDAdjoint.AdjointModel) (z : Coord) : Coefficients p r →L[ℝ] ASDAdjoint.AdjointModel :=
  ∑ γ : (Fin p → Fin 4) × Fin r, (chartCoefficientProjection γ).smulRight
    ((∏ j : Fin p, fderiv ℝ e z (EuclideanSpace.single (word j) (1 : ℝ)) (γ.1 j)) • R γ.2 z)

private theorem adjointTensorRecode_smooth {p r : ℕ} {W : Set Coord} (hW : IsOpen W)
    {e : Coord → Coord} (hE : ContDiffOn ℝ ∞ e W) (word : Fin p → Fin 4)
    (R : Fin r → Coord → ASDAdjoint.AdjointModel) (hR : ∀ l, ContDiffOn ℝ ∞ (R l) W) :
    ContDiffOn ℝ ∞ (adjointTensorRecode e word R) W := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) W := by
    intro z hz
    exact ((hE.contDiffAt (hW.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  unfold adjointTensorRecode
  apply ContDiffOn.sum
  intro γ _
  apply (((ContinuousLinearMap.smulRightL ℝ (Coefficients p r) ASDAdjoint.AdjointModel) (chartCoefficientProjection γ)).contDiff).comp_contDiffOn
  have hc : ContDiffOn ℝ ∞ (fun x : Coord => ∏ j : Fin p, fderiv ℝ e x
      (EuclideanSpace.single (word j) (1 : ℝ)) (γ.1 j)) W := by
    apply contDiffOn_prod
    intro j _
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (γ.1 j)).contDiff.comp_contDiffOn
      (hd.clm_apply contDiffOn_const)
  exact hc.smul (hR γ.2)

private theorem adjointTensorRecode_apply {p r : ℕ} (e : Coord → Coord) (word : Fin p → Fin 4)
    (R : Fin r → Coord → ASDAdjoint.AdjointModel) (z : Coord) (c : (Fin p → Fin 4) × Fin r → ℝ) :
    adjointTensorRecode e word R z (WithLp.toLp 2 c) =
      ∑ β : Fin p → Fin 4, (∏ j : Fin p, fderiv ℝ e z
        (EuclideanSpace.single (word j) (1 : ℝ)) (β j)) • (∑ l : Fin r, c (β,l) • R l z) := by
  classical
  simp only [adjointTensorRecode, sum_apply, ContinuousLinearMap.smulRight_apply,
    Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro l _
  have hmul (k : ℝ) : (c (β,l) * k) • R l z = (k * c (β,l)) • R l z := by rw [mul_comm]
  exact hmul _


private theorem actual_adjoint_cover_chart :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let J := S.adjoint;
  let X := ASDAdjoint.AdjointModel;
  let Y := ASDAdjoint.Fiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let Z := Model 4;
  let r := Module.finrank ℝ ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  ν ≠ 0 →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    ∀ z₀ : U,
      let q := ASDAdjoint.coverPoint ν C.chart z₀;
      let dom := CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q;
      ∃ (e : OpenPartialHomeomorph Z Z) (hs : e.source ⊆ U),
        z₀.val ∈ e.source ∧ e.target ⊆ dom ∧
        ContDiffOn ℝ ∞ (fun z : Z => e z) e.source ∧
        ContDiffOn ℝ ∞ (fun y : Z => e.symm y) e.target ∧
        (∀ (z : Z) (hz : z ∈ e.source),
          e z = extChartAt (𝓡 4) q (ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩)) ∧
        (∀ (z : Z) (hz : z ∈ e.source) (v : Z),
          ∃ hbase : (extChartAt (𝓡 4) q).symm (e z) = ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩,
            ASDAdjoint.coverTangent ν C.chart ⟨z,hs hz⟩ v =
              Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) hbase)
                (mfderiv 𝓘(ℝ, Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm
                    (fderiv ℝ (fun x : Z => e x) z v)))) ∧
        ∀ (p : ℕ) (word : Fin p → Fin 4),
          let P := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r);
          ∃ A : Z → P →L[ℝ] X,
            ContDiffOn ℝ ∞ A e.source ∧
            ∀ (a : CovariantSobolev.Tensor (n := 4) (V := Y) p)
              (z : Z) (hz : z ∈ e.source),
              let y : U := ⟨z,hs hz⟩;
              let Q := ASDAdjoint.coverPoint ν C.chart y;
              let T := a Q (fun j => ASDAdjoint.coverTangent ν C.chart y
                (EuclideanSpace.single (word j) (1 : ℝ)));
              A z (WithLp.toLp 2 (fun γ =>
                CovariantWeakSobolev.tensorCoefficient X b a q γ.1 γ.2 (e z))) =
                C.fiberIsometry y T := by
  classical
  intro K disk ν omega S G M E J X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro Z r b hν s C U z₀ q dom
  let t := trivializationAt X Y q
  obtain ⟨f,hf₀,hfVal,_,_⟩ := original_complement_uniformizing_map_smooth_local_inverse G hν C.chart z₀
  have hfSmooth := actual_cover_chart_smooth G hν C.chart U C.offAxis_open rfl f hfVal
  obtain ⟨e,he₀,hsF,hdom,hE,hEi,heForm⟩ :=
    assemble_ordinary_chart U C.offAxis_open z₀.val z₀.property f hf₀ q (hfVal z₀ hf₀)
      t.baseSet t.open_baseSet (mem_baseSet_trivializationAt X Y q) hfSmooth
  have hs : e.source ⊆ U := fun z hz => (hsF hz).2
  have hEq (z : Z) (hz : z ∈ e.source) :
      e z = extChartAt (𝓡 4) q (ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩) := by
    rw [(heForm z hz).2,hfVal ⟨z,hs hz⟩ (hsF hz).1]
  have hbase (z : Z) (hz : z ∈ e.source) :
      (extChartAt (𝓡 4) q).symm (e z) = ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩ := by
    rw [(heForm z hz).2,(extChartAt (𝓡 4) q).left_inv (heForm z hz).1]
    exact hfVal ⟨z,hs hz⟩ (hsF hz).1
  have hTan (z : Z) (hz : z ∈ e.source) (v : Z) :
      ASDAdjoint.coverTangent ν C.chart ⟨z,hs hz⟩ v =
        Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) (hbase z hz))
          (mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm (fderiv ℝ (fun x : Z => e x) z v))) := by
    let fcoord := (extChartAt (𝓡 4) q).symm ∘ (e : Z → Z)
    have hEc := hE.contDiffAt (e.open_source.mem_nhds hz)
    have hC : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ (extChartAt (𝓡 4) q).symm (e z) :=
      (contMDiffOn_extChartAt_symm q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (hdom (e.map_source hz)).1)
    have hF : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ fcoord z := hC.comp z hEc.contMDiffAt
    have hGerm : (Subtype.val ∘ fcoord : Z → Completion.Ambient disk) =ᶠ[𝓝 z]
        ASDGeometry.uniformizingMap G ν C.chart := by
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact congrArg Subtype.val (hbase w hw)
    have ht := original_complement_cover_mfderiv_eq_native_coverTangent
      G ν C.chart ⟨z,hs hz⟩ fcoord hF hGerm v
    have hcomp := mfderiv_comp z (hC.mdifferentiableAt (by simp))
      (hEc.contMDiffAt.mdifferentiableAt (by simp))
    have hcompv := congrArg
      (fun op => op ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hcomp
    rw [← ht]
    let w := mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm (fderiv ℝ (fun x : Z => e x) z v))
    have hw : (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) fcoord z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = (show Z from w) := by
      have hd :
          mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,Z) (e : Z → Z) z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm
            (fderiv ℝ (e : Z → Z) z v) := by
        rw [mfderiv_eq_fderiv]
        simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
        rfl
      calc
        _ = (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
            (mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,Z) (e : Z → Z) z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) := hcompv
        _ = _ := congrArg (fun u => (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4)
          (extChartAt (𝓡 4) q).symm (e z) u)) hd
    exact hw.trans (tangent_transport_model (hbase z hz) w).symm
  refine ⟨e,hs,he₀,hdom,hE,hEi,hEq,fun z hz v => ⟨hbase z hz,hTan z hz v⟩,?_⟩
  let τ (l : Fin r) (x : M) : Y x := t.symmL ℝ x (b l)
  let R (l : Fin r) (z : Z) : X :=
    if hz : z ∈ U then (C.fiberIsometry ⟨z,hz⟩)
      (τ l (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)) else 0
  have hτ (l : Fin r) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,X)) ∞
      (fun x => (⟨x,τ l x⟩ : TotalSpace X Y)) t.baseSet := by
    apply t.contMDiffOn_section_baseSet_iff.mpr
    apply contMDiffOn_const.congr
    intro x hx
    change (t ⟨x,t.symmL ℝ x (b l)⟩).2 = b l
    rw [t.symmL_apply hx]
    exact congrArg Prod.snd (t.apply_mk_symm hx (b l))
  have hR (l : Fin r) : ContDiffOn ℝ ∞ (R l) e.source := by
    intro z hz
    let Uo : TopologicalSpace.Opens Z := ⟨U,C.offAxis_open⟩
    let y : Uo := ⟨z,hs hz⟩
    let Q : Uo → M := fun w => ASDAdjoint.coverPoint ν C.chart w
    have hQ : ContMDiff 𝓘(ℝ,Z) (𝓡 4) ∞ Q :=
      original_actual_off_axis_cover_point_is_smooth G ν C.chart
    have hB : Q y ∈ t.baseSet := by
      change ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩ ∈ t.baseSet
      rw [← hbase z hz]
      exact (hdom (e.map_source hz)).2
    obtain ⟨T,hT,hTgerm⟩ :=
      KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_local_smooth_section_has_global_germ
        (F := X) (V := Y) t.baseSet t.open_baseSet (Q y) hB (τ l) (hτ l)
    have hRAt : ContMDiffAt 𝓘(ℝ,Z) 𝓘(ℝ,X) ∞ (fun w : Uo => R l w.val) y := by
      apply (original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C T hT).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hQ.continuous.continuousAt.tendsto.eventually hTgerm] with w hw
      have hwU : w.val ∈ U := w.property
      rw [show R l w.val = (C.fiberIsometry w) (τ l (Q w)) by
        unfold R
        rw [dite_eq_left hwU]
        rfl]
      exact congrArg ((C.fiberIsometry w)) hw.symm
    exact ((contMDiffAt_subtype_iff (x := y)).mp hRAt).contDiffAt.contDiffWithinAt
  intro p word
  refine ⟨adjointTensorRecode e word R,adjointTensorRecode_smooth e.open_source hE word R hR,?_⟩
  intro a z hz
  dsimp only
  let y : U := ⟨z,hs hz⟩
  let Q := ASDAdjoint.coverPoint ν C.chart y
  let P := (extChartAt (𝓡 4) q).symm (e z)
  let D (j : Fin p) : Z := fderiv ℝ (fun x : Z => e x) z (EuclideanSpace.single (word j) (1 : ℝ))
  let w (j : Fin p) : TangentSpace (𝓡 4) P :=
    mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm (D j))
  let F : Y P →ₗ[ℝ] X :=
    ((C.fiberIsometry y).toLinearEquiv.toLinearMap).comp (transportLinear Y (hbase z hz))
  have hraw (j : Fin p) : ASDAdjoint.coverTangent ν C.chart y (EuclideanSpace.single (word j) (1 : ℝ)) =
      Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) (hbase z hz)) (w j) :=
    hTan z hz _
  change adjointTensorRecode e word R z
      (WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient X b a q γ.1 γ.2 (e z))) =
    (C.fiberIsometry y)
      (a Q (fun j => ASDAdjoint.coverTangent ν C.chart y (EuclideanSpace.single (word j) (1 : ℝ))))
  rw [funext hraw, transported_tensor_value a (hbase z hz) w, adjointTensorRecode_apply]
  change _ = F (a P w)
  have hw (j : Fin p) : w j = ∑ i : Fin 4, D j i • chartFrame q (e z) i :=
    chart_direction_expansion q (e z) (D j)
  have hP : P ∈ t.baseSet := (hdom (e.map_source hz)).2
  have hframe (l : Fin r) : F (τ l P) = R l z := by
    change (C.fiberIsometry y) (transportLinear Y (hbase z hz) (τ l P)) = R l z
    rw [transportLinear_section]
    unfold R
    rw [dite_eq_left (hs hz)]
  have hcoeff (β : Fin p → Fin 4) :
      F (a P (fun j => chartFrame q (e z) (β j))) =
        ∑ l : Fin r, CovariantWeakSobolev.tensorCoefficient X b a q β l (e z) • R l z := by
    let T := a P (fun j => chartFrame q (e z) (β j))
    let c := t.continuousLinearMapAt ℝ P T
    have hc : c = (t ⟨P,T⟩).2 :=
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hP T
    have hTc : T = t.symmL ℝ P c := (t.symmL_continuousLinearMapAt hP T).symm
    change F T = _
    rw [hTc,← b.sum_repr c, map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul,map_smul]
    change b.repr c l • F (τ l P) = _
    rw [hframe l,hc]
    rfl
  rw [funext hw]
  change _ = F ((a P).toMultilinearMap (fun j => ∑ i : Fin 4, D j i • chartFrame q (e z) i))
  rw [MultilinearMap.map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [(a P).toMultilinearMap.map_smul_univ,map_smul]
  exact congrArg ((∏ j : Fin p, D j (β j)) • ·) (hcoeff β).symm

end NativeAdjointChart

namespace NativeAdjointRawCoordinates

open CovariantSobolev KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

private abbrev CoefficientIndex (r p : ℕ) := (Fin p → Fin 4) × Fin r

private theorem chartDomain_isOpen :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ q : ASDGeometry.Complement G,
      IsOpen (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) q) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro q
  unfold CovariantWeakSobolev.chartDomain
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) q)
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).open_baseSet

private theorem tensorCoefficient_contDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (q : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin r),
      ContDiffOn ℝ ∞ (CovariantWeakSobolev.tensorCoefficient
        ASDAdjoint.AdjointModel b T q β l)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
          (V := ASDAdjoint.Fiber E) q) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r p b T hT q β l
  let _ : FiniteDimensional ℝ ASDAdjoint.AdjointModel := b.finiteDimensional_of_finite
  have h := (b.coord l).toContinuousLinearMap.contDiff.comp_contDiffOn (hT q β)
  change ContDiffOn ℝ ∞ (fun z => b.repr ((trivializationAt ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber E) q ⟨(extChartAt (𝓡 4) q).symm z,
    T ((extChartAt (𝓡 4) q).symm z) (fun j => chartFrame q z (β j))⟩).2) l) _
  simpa only [CovariantWeakSobolev.chartDomain, Function.comp_def,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] using h

private theorem adjointFrame_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, (trivializationAt ASDAdjoint.AdjointModel
          (ASDAdjoint.Fiber E) q).localFrame b l x⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r q b l
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).contMDiffOn_localFrame_baseSet ∞ b l

private theorem frameSection_eq_localFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r)
      (x : ASDGeometry.Complement G),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet →
      CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q l x =
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).localFrame b l x := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r q b l x hx
  simp only [CovariantWeakSobolev.frameSection,
    Trivialization.localFrame_apply_of_mem_baseSet _ _ hx,
    Trivialization.basisAt, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply]

private theorem frameSection_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q l x⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r q b l
  apply (adjointFrame_contMDiffOn E J q b l).congr
  intro x hx
  rw [frameSection_eq_localFrame E J q b l x hx]

private theorem nativeConnection_localFrameCoefficient_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (U : Set (ASDGeometry.Complement G)), IsOpen U →
      U ⊆ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet →
      ∀ (X : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U →
      ∀ (i j : Fin r), ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞
        (fun x => (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).localFrameCoeff
          (𝓡 4) b i x (D.val (CovariantWeakSobolev.frameSection
            ASDAdjoint.AdjointModel b q j) x (X x))) U := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro A D r q b U hU hsub X hX i j
  have hframe := (frameSection_contMDiffOn E J q b j).mono hsub
  have hD := AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J A D U hU
  have hcov := hD.contMDiff (σ := CovariantWeakSobolev.frameSection
    ASDAdjoint.AdjointModel b q j) (by simpa using hframe)
  have happ := hcov.clm_bundle_apply hX
  exact contMDiffOn_localFrameCoeff b hU hsub happ i

private theorem nativeConnection_localFrame_formula :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r : ℕ} (a x : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      ∀ (σ : (x : ASDGeometry.Complement G) → ASDAdjoint.Fiber E x),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        (fun x => (⟨x, σ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x →
      ∀ (v : TangentSpace (𝓡 4) x) (i : Fin r),
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
          (𝓡 4) b i x (D.val σ x v) =
        mvfderiv (𝓡 4) (fun y => (trivializationAt ASDAdjoint.AdjointModel
          (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) b i y (σ y)) x v +
        ∑ j : Fin r,
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
            (𝓡 4) b i x (D.val ((trivializationAt ASDAdjoint.AdjointModel
              (ASDAdjoint.Fiber E) a).localFrame b j) x v) *
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
            (𝓡 4) b j x (σ x) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro A D r a x b hx σ hσ v i
  classical
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let f : Fin r → ASDGeometry.Complement G → ℝ := fun j y => e.localFrameCoeff (𝓡 4) b j y (σ y)
  let s : Fin r → (y : ASDGeometry.Complement G) → ASDAdjoint.Fiber E y := e.localFrame b
  have hf (j : Fin r) : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f j) x :=
    mdifferentiableAt_localFrameCoeff b hx hσ j
  have hs (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, s j y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
    exact (((adjointFrame_contMDiffOn E J a b j).contMDiffAt (e.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  have hterm (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, (f j • s j) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
    (hf j).smul_section (hs j)
  have hsum (t : Finset (Fin r)) :
      D.val (∑ j ∈ t, f j • s j) x = ∑ j ∈ t, D.val (f j • s j) x := by
    induction t using Finset.induction_on with
    | empty => simp [D.val.isCovariantDerivativeOnUniv.zero]
    | @insert j t hj ih =>
      have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y => (⟨y, (∑ k ∈ t, f k • s k) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
        simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := t) (fun k hk => hterm k))
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        D.val.isCovariantDerivativeOnUniv.add (hterm j) ht, ih]
  have hsumdiff : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, (∑ j : Fin r, f j • s j) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun j hj => hterm j))
  have heq : D.val σ x = D.val (∑ j : Fin r, f j • s j) x := by
    apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsumdiff Filter.univ_mem
    simpa [e, f, s] using (e.eventually_eq_localFrame_sum_coeff_smul (I := 𝓡 4) b (s := σ) hx)
  have hdelta (j : Fin r) : e.localFrameCoeff (𝓡 4) b i x (s j x) = if i = j then 1 else 0 := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hx (s j) i]
    simp [s, e, hx, Finsupp.single_apply, eq_comm]
  have hDsum := hsum Finset.univ
  have hleib (j : Fin r) := D.val.isCovariantDerivativeOnUniv.leibniz (hs j) (hf j)
  change e.localFrameCoeff (𝓡 4) b i x (D.val σ x v) =
    mvfderiv (𝓡 4) (f i) x v + ∑ j : Fin r,
      e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) * f j x
  calc
    _ = ∑ j : Fin r, (f j x * e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) +
        mvfderiv (𝓡 4) (f j) x v * (if i = j then 1 else 0)) := by
      rw [heq, hDsum]
      simp only [sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hleib j]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
      change f j x * e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) +
        mvfderiv (𝓡 4) (f j) x v * e.localFrameCoeff (𝓡 4) b i x (s j x) = _
      rw [hdelta j]
    _ = _ := by
      have hd : (∑ j : Fin r, mvfderiv (𝓡 4) (f j) x v * (if i = j then 1 else 0)) =
          mvfderiv (𝓡 4) (f i) x v := by
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, mul_one]
        · intro j hj hji
          simp only [Ne.symm hji, ite_false, mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [Finset.sum_add_distrib, hd, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _

private theorem tensorCoordinateSection_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, T x (fun j => nativeChartCoordinateField (𝓡 4) a
          (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
        (extChartAt (𝓡 4) a).source := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro p T hT a β
  apply AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT _
    (isOpen_extChartAt_source (I := 𝓡 4) a)
  intro j x hx
  exact (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).contMDiffWithinAt

private def tensorCoordinateSection (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4),
      (x : ASDGeometry.Complement G) → ASDAdjoint.Fiber E x := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro p T a β x
  exact T x (fun j => nativeChartCoordinateField (𝓡 4) a
    (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)

private theorem tensorCoordinateSection_localFrameCoeff :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin r)
      (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a →
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
        (𝓡 4) b l ((extChartAt (𝓡 4) a).symm z)
        (tensorCoordinateSection E J T a β ((extChartAt (𝓡 4) a).symm z)) =
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l z := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r p b T a β l z hz
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  have h := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
    (s := tensorCoordinateSection E J T a β) hz.2 (i := l)
  simpa only [tensorCoordinateSection, CovariantWeakSobolev.tensorCoefficient, e, t,
    nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1, chartFrame] using h

private theorem tensorCoordinateSection_component_deriv :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin r)
      (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a → ∀ i : Fin 4,
      mvfderiv (𝓡 4) (fun x => (trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) b l x
          (tensorCoordinateSection E J T a β x)) ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
          ((extChartAt (𝓡 4) a).symm z)) =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r p b T hT a β l z hz i
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let σ := tensorCoordinateSection E J T a β
  let f : ASDGeometry.Complement G → ℝ := fun x => t.localFrameCoeff (𝓡 4) b l x (σ x)
  have hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, σ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (e.symm z) := by
    have hs := tensorCoordinateSection_contMDiffOn E J T hT a β
    exact ((hs (e.symm z) (e.map_target hz.1)).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds (e.map_target hz.1))).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (e.symm z) :=
    mdifferentiableAt_localFrameCoeff b hz.2 hσ l
  have hc := KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen.scalarCoordinate_chain a f z hz.1 hf (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have he : (f ∘ e.symm) =ᶠ[nhds z]
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l := by
    filter_upwards [(chartDomain_isOpen E J a).mem_nhds hz] with y hy
    exact tensorCoordinateSection_localFrameCoeff E J b T a β l y hy
  rw [he.fderiv_eq] at hc
  exact hc

private theorem nativeConnection_frameSection_eq_localFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r : ℕ} (a x : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (j : Fin r),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a j) x =
      D.val ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrame b j) x := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro A D r a x b j hx
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  have hs : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a j y⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
    (((frameSection_contMDiffOn E J a b j).contMDiffAt (t.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, t.localFrame b j y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
    (((adjointFrame_contMDiffOn E J a b j).contMDiffAt (t.open_baseSet.mem_nhds hx))).mdifferentiableAt (by simp)
  apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs ht Filter.univ_mem
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  exact frameSection_eq_localFrame E J a b j y hy

private theorem tensorCoordinateSection_connection :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin r)
      (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a → ∀ i : Fin 4,
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
        (𝓡 4) b l ((extChartAt (𝓡 4) a).symm z)
        (D.val (tensorCoordinateSection E J T a β) ((extChartAt (𝓡 4) a).symm z)
          (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
            ((extChartAt (𝓡 4) a).symm z))) =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      ∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel
        D.val b a i l c z * CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β c z := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro A D r p b T hT a β l z hz i
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let σ := tensorCoordinateSection E J T a β
  let x := e.symm z
  let v := nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i) x
  have hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, σ y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
    have hs := tensorCoordinateSection_contMDiffOn E J T hT a β
    exact ((hs x (e.map_target hz.1)).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds (e.map_target hz.1))).mdifferentiableAt (by simp)
  have h := nativeConnection_localFrame_formula E J A D a x b hz.2 σ hσ v l
  have hd := tensorCoordinateSection_component_deriv E J b T hT a β l z hz i
  have hframe (c : Fin r) : D.val (t.localFrame b c) x v =
      D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a c) x v := by
    rw [nativeConnection_frameSection_eq_localFrame E J A D a x b c hz.2]
  have hc (c : Fin r) : t.localFrameCoeff (𝓡 4) b l x
      (D.val (t.localFrame b c) x v) =
      CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel D.val b a i l c z := by
    rw [hframe c]
    have hcoeff := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
      (s := fun y => D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a c) y
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i) y)) hz.2 (i := l)
    simpa only [CovariantWeakSobolev.connectionCoefficient, chartFrame, x, e, t, v,
      nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1] using hcoeff
  have hr (c : Fin r) : t.localFrameCoeff (𝓡 4) b c x (σ x) =
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β c z :=
    tensorCoordinateSection_localFrameCoeff E J b T a β c z hz
  calc
    _ = mvfderiv (𝓡 4) (fun y => t.localFrameCoeff (𝓡 4) b l y (σ y)) x v +
        ∑ c : Fin r, t.localFrameCoeff (𝓡 4) b l x (D.val (t.localFrame b c) x v) *
          t.localFrameCoeff (𝓡 4) b c x (σ x) := h
    _ = _ := by
      rw [hd]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      rw [hc c, hr c]

private theorem adjointFirstTensor_coordinateFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ (extChartAt (𝓡 4) a).target → ∀ (i : Fin 4) (β : Fin p → Fin 4),
      AdjointFirstCovariantTensor.firstTensor E J g D T hT ((extChartAt (𝓡 4) a).symm z)
        (Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j))) =
      D (tensorCoordinateSection E J T a β) ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i) -
        ∑ j : Fin p, ∑ l : Fin 4, christoffel g a z l i (β j) •
          tensorCoordinateSection E J T a (Function.update β j l) ((extChartAt (𝓡 4) a).symm z) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro g D p T hT a z hz i β
  classical
  let q := (extChartAt (𝓡 4) a).symm z
  let Y : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun j => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j)
  let X : Fin (p + 1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    Fin.cons (Y i) (fun j => Y (β j))
  have hq : q ∈ (extChartAt (𝓡 4) a).source := (extChartAt (𝓡 4) a).map_target hz
  have hY (k : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    (LeviCivitaSmooth.coordinateField_smoothAt a _ hq).mdifferentiableAt (by simp)
  have hX (k : Fin (p + 1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, X k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hY i
    · exact hY (β j)
  have hs := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D T hT q X hX
  have hc (j : Fin p) :
      T q (fun k => Function.update (fun t => Y (β t)) j
        (leviCivitaFormula g (Y (β j)) (Y i)) k q) =
      ∑ l : Fin 4, christoffel g a z l i (β j) •
        tensorCoordinateSection E J T a (Function.update β j l) q := by
    let v := fun k => Y (β k) q
    let w := leviCivitaFormula g (Y (β j)) (Y i) q
    have hu : (fun k => Function.update (fun t => Y (β t)) j
        (leviCivitaFormula g (Y (β j)) (Y i)) k q) = Function.update v j w := by
      funext k
      by_cases hk : k = j <;> simp [hk, v, w]
    have hw : w = ∑ l : Fin 4, christoffel g a z l i (β j) • Y l q := by
      change leviCivitaFormula g
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ (β j)))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
        ((extChartAt (𝓡 4) a).symm z) = _
      rw [KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen.chartCoordinate_leviCivita g a z hz i (β j)]
      apply Finset.sum_congr rfl
      intro l hl
      change christoffel g a z l i (β j) • chartFrame a z l =
        christoffel g a z l i (β j) •
          nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
            ((extChartAt (𝓡 4) a).symm z)
      rw [nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz]
      rfl
    rw [hu, hw]
    change (T q).toMultilinearMap (Function.update v j (∑ l : Fin 4,
      christoffel g a z l i (β j) • Y l q)) = _
    rw [MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [MultilinearMap.map_update_smul]
    congr 1
    apply congrArg (T q)
    funext k
    by_cases hk : k = j <;> simp [hk, v, Y]
  have htuple : (fun k => X k q) = Fin.cons (chartFrame a z i)
      (fun j => chartFrame a z (β j)) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;>
      exact nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz
  rw [htuple] at hs
  simp only [CovariantSobolev.covariantStep, X, Fin.cons_zero, Fin.cons_succ] at hs
  simp_rw [hc] at hs
  dsimp only [q] at hs
  unfold tensorCoordinateSection
  simpa only [tensorCoordinateSection, Y, chartFrame,
    nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz] using hs.symm

private def coefficientOperator :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (q : ASDGeometry.Complement G),
      ((Fin p → Fin 4) → Fin r → Model 4 → ℝ) →
      Fin 4 → (Fin p → Fin 4) → Fin r → Model 4 → ℝ := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r p g D b q f i β l z
  exact fderiv ℝ (f β l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
    (∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient
      ASDAdjoint.AdjointModel D b q i l c z * f β c z) -
    ∑ t : Fin p, ∑ j : Fin 4,
      CovariantSobolev.christoffel g q z j i (β t) * f (Function.update β t j) l z

private theorem adjointFirstTensor_coefficient_eq_operator :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a → ∀ (i : Fin 4) (β : Fin p → Fin 4) (l : Fin r),
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b
        (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) a (Fin.cons i β) l z =
      coefficientOperator E J g D.val b a
        (fun α c => CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a α c) i β l z := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro g A D r p b T hT a z hz i β l
  let q := (extChartAt (𝓡 4) a).symm z
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  have hcoe := tensorCoordinateSection_localFrameCoeff E J b
    (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) a (Fin.cons i β) l z hz
  have htuple : (fun j : Fin (p + 1) => nativeChartCoordinateField (𝓡 4) a
      (EuclideanSpace.basisFun (Fin 4) ℝ ((Fin.cons i β : Fin (p + 1) → Fin 4) j)) q) =
      Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;>
      exact nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
  change t.localFrameCoeff (𝓡 4) b l q
    (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q
      (fun j : Fin (p + 1) => nativeChartCoordinateField (𝓡 4) a
        (EuclideanSpace.basisFun (Fin 4) ℝ ((Fin.cons i β : Fin (p + 1) → Fin 4) j)) q)) = _ at hcoe
  rw [htuple] at hcoe
  rw [← hcoe]
  change t.localFrameCoeff (𝓡 4) b l q
    (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q
      (Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)))) = _
  rw [adjointFirstTensor_coordinateFrame E J g D.val T hT a z hz.1 i β]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have hc := tensorCoordinateSection_connection E J A D b T hT a β l z hz i
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1] at hc
  have hs : (∑ j : Fin p, ∑ k : Fin 4, christoffel g a z k i (β j) *
      t.localFrameCoeff (𝓡 4) b l q (tensorCoordinateSection E J T a (Function.update β j k) q)) =
      ∑ j : Fin p, ∑ k : Fin 4, christoffel g a z k i (β j) *
        CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a (Function.update β j k) l z := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun x : ℝ => christoffel g a z k i (β j) * x)
      (tensorCoordinateSection_localFrameCoeff E J b T a (Function.update β j k) l z hz)
  exact congrArg₂ (fun x y : ℝ => x - y) hc hs

private theorem nativeConnection_chartCoefficient_contDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (i : Fin 4) (out input : Fin r),
      ContDiffOn ℝ ∞ (CovariantWeakSobolev.connectionCoefficient
        ASDAdjoint.AdjointModel D.val b q i out input)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
          (V := ASDAdjoint.Fiber E) q) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro A D r q b i out input
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let U : Set (ASDGeometry.Complement G) := e.source ∩ t.baseSet
  let X := nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓡 4) q).inter t.open_baseSet
  have hsub : U ⊆ t.baseSet := fun _ hx => hx.2
  have hX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := by
    intro x hx
    exact (LeviCivitaSmooth.coordinateField_smoothAt q _ hx.1).contMDiffWithinAt
  have hc := nativeConnection_localFrameCoefficient_contMDiffOn E J A D q b U hU hsub X hX out input
  have hinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm
      (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) q) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q).mono (fun _ hz => hz.1)
  have hmap : MapsTo e.symm
      (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) q) U := by
    intro z hz
    exact ⟨e.map_target hz.1, hz.2⟩
  have hcomp := hc.comp hinv hmap
  have hchart := hcomp.contDiffOn
  apply hchart.congr
  intro z hz
  have hbase : e.symm z ∈ t.baseSet := hz.2
  have hfield : X (e.symm z) = chartFrame q z i :=
    nativeChartCoordinateField_inverseChart (𝓡 4) q _ hz.1
  let σ : (x : ASDGeometry.Complement G) → ASDAdjoint.Fiber E x :=
    fun x => D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q input) x (X x)
  have hcoeff := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := σ) hbase (i := out)
  simpa only [CovariantWeakSobolev.connectionCoefficient, Function.comp_def, e, t, σ, hfield] using hcoeff.symm

private def tensorCoefficientArray :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : ASDGeometry.Complement G), Model 4 → EuclideanSpace ℝ (CoefficientIndex r p) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r p b T a z
  exact WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient
    ASDAdjoint.AdjointModel b T a γ.1 γ.2 z)

private theorem tensorCoefficientArray_contDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ a : ASDGeometry.Complement G,
      ContDiffOn ℝ ∞ (tensorCoefficientArray E J b T a)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
          (V := ASDAdjoint.Fiber E) a) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r p b T hT a
  apply contDiffOn_piLp' 2
  intro γ
  exact tensorCoefficient_contDiffOn E J b T hT a γ.1 γ.2

private theorem tensorCoefficientArray_fderiv_component :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a → ∀ (γ : CoefficientIndex r p) (v : Model 4),
      (fderiv ℝ (tensorCoefficientArray E J b T a) z v) γ =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a γ.1 γ.2) z v := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r p b T hT a z hz γ v
  let F := tensorCoefficientArray E J b T a
  have hF : DifferentiableAt ℝ F z :=
    (((tensorCoefficientArray_contDiffOn E J b T hT a) z hz).contDiffAt
      ((chartDomain_isOpen E J a).mem_nhds hz)).differentiableAt (by simp)
  have hp := congrArg (fun L => L v)
    (((EuclideanSpace.proj (𝕜 := ℝ) γ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv)
  change fderiv ℝ (fun x => F x γ) z v = (fderiv ℝ F z v) γ at hp
  exact hp.symm

end NativeAdjointRawCoordinates

section NativeAdjointWeakTest

open private dcoord from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets
open private memLp_mul_of_continuousOn_compact euclidean_memLp_coordinatewise
  vector_test_of_native_coordinates bounded_density physical_tests_of_unweighted from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests

private abbrev NativeChartTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set Coord) (v : Coord → F) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private theorem adjoint_weak_density_chart_test :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let J := S.adjoint;
  let X := ASDAdjoint.AdjointModel;
  let Y := ASDAdjoint.Fiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let Z := Model 4;
  let b := ASDDomains.coefficientBasis;
  let r := Module.finrank ℝ ASDAdjoint.AdjointModel;
  let g := S.metricData.metric;
  let DE := S.nativeAdjoint;
  ∀ (p : ℕ) (q : M)
    (a : CovariantSobolev.Tensor (n := 4) (V := Y) p)
    (da : CovariantSobolev.Tensor (n := 4) (V := Y) (p + 1)),
    CovariantWeakSobolev.WeakCovariantDerivative X g DE.val b a da →
    let P := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r);
    let domain := CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q;
    let u : Z → P := fun y => WithLp.toLp 2 fun γ =>
      CovariantWeakSobolev.tensorCoefficient X b a q γ.1 γ.2 y;
    let du : Fin 4 → Z → P := fun i y => WithLp.toLp 2 fun γ =>
      CovariantWeakSobolev.weakPartialCoefficient X g DE.val b a da q i γ.1 γ.2 y;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ (e : OpenPartialHomeomorph Z Z) (W : Set Z), IsOpen W → IsCompact (closure W) →
      closure W ⊆ e.source → (e : Z → Z) '' closure W ⊆ domain →
      ContDiffOn ℝ ∞ (fun z : Z => e z) e.source →
      ContDiffOn ℝ ∞ (fun y : Z => e.symm y) e.target →
      ∀ A : Z → P →L[ℝ] X, ContDiffOn ℝ ∞ A e.source →
      ∀ ρ : Z → ℝ, ContDiffOn ℝ ∞ ρ e.source → (∀ z ∈ e.source, 0 < ρ z) →
      let V₀ := (e : Z → Z) '' W;
      let dx := (volume : Measure Z).restrict W;
      let dy := (volume : Measure Z).restrict V₀;
      let μ := dx.withDensity (fun z => ENNReal.ofReal (ρ z));
      let aW := fun z : Z => A z (u (e z));
      let daW := fun (i : Fin 4) (z : Z) =>
        fderiv ℝ A z (dir i) (u (e z)) +
          A z (∑ j : Fin 4, (fderiv ℝ (fun x : Z => e x) z (dir i)).ofLp j • du j (e z));
      MemLp u 2 dy ∧ (∀ i, MemLp (du i) 2 dy) ∧
      (∀ i (v : Z → P), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V₀ →
        (∫ y : Z, inner ℝ (du i y) (v y) ∂dy) =
          -(∫ y : Z, inner ℝ (u y) (fderiv ℝ v y (dir i)) ∂dy)) ∧
      MemLp aW 2 dx ∧ (∀ i, MemLp (daW i) 2 dx) ∧
      MemLp aW 2 μ ∧ (∀ i, MemLp (daW i) 2 μ) ∧
      ∀ i (v : Z → X), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
        let Dρ := fun z => fderiv ℝ v z (dir i) + (fderiv ℝ ρ z (dir i) / ρ z) • v z;
        Integrable (fun z => inner ℝ (daW i z) (v z)) μ ∧
        Integrable (fun z => inner ℝ (aW z) (Dρ z)) μ ∧
        (∫ z : Z, inner ℝ (daW i z) (v z) ∂μ) =
          -(∫ z : Z, inner ℝ (aW z) (Dρ z) ∂μ) := by
  classical
  intro K disk ν omega S G M E J X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro Z b r g DE p q a da hWeak P domain u du d e W hW hCompact hClosure hImage
    hE hInv A hA ρ hρ hρPos V₀ dx dy μ aW daW
  obtain ⟨hTensor, hTensorDeriv, hNativeScalar⟩ := hWeak
  unfold CovariantWeakSobolev.LocallyL2 at hTensor hTensorDeriv
  let K₀ := (e : Z → Z) '' closure W
  have hK₀ : IsCompact K₀ :=
    hCompact.image_of_continuousOn (hE.continuousOn.mono hClosure)
  have hSV : V₀ ⊆ K₀ := Set.image_mono subset_closure
  have hVD : V₀ ⊆ domain := hSV.trans hImage
  have hV₀ : IsOpen V₀ := e.isOpen_image_of_subset_source hW (subset_closure.trans hClosure)
  have hdy : dy ≤ (volume : Measure Z).restrict K₀ :=
    Measure.restrict_mono hSV le_rfl

  let Index := (Fin p → Fin 4) × Fin r
  let f (γ : Index) : Z → ℝ :=
    CovariantWeakSobolev.tensorCoefficient (n := 4) (M := M) X (V := Y) b (p := p) a q γ.1 γ.2
  let next (β : Fin (p+1) → Fin 4) (l : Fin r) : Z → ℝ :=
    CovariantWeakSobolev.tensorCoefficient (n := 4) (M := M) X (V := Y)
      b (p := p+1) da q β l
  let df (i : Fin 4) (γ : Index) : Z → ℝ :=
    CovariantWeakSobolev.weakPartialCoefficient (n := 4) (M := M) X (V := Y)
      g DE.val b (p := p) a da q i γ.1 γ.2
  let conn (i : Fin 4) (l c : Fin r) : Z → ℝ :=
    CovariantWeakSobolev.connectionCoefficient (n := 4) (M := M) X (V := Y) DE.val b q i l c
  let christ (i j k : Fin 4) (z : Z) := CovariantSobolev.christoffel g q z j i k
  have hCoeff (γ : Index) : MemLp (f γ) 2 dy :=
    (hTensor q γ.1 γ.2 K₀ hK₀ hImage).mono_measure hdy
  have hConn (i : Fin 4) (l c : Fin r) : ContinuousOn (conn i l c) K₀ :=
    (NativeAdjointRawCoordinates.nativeConnection_chartCoefficient_contDiffOn
      E J S.reference.val.val DE q b i l c).continuousOn.mono hImage
  have hChrist (i j k : Fin 4) : ContinuousOn (christ i j k) K₀ :=
    (ChartLeviCivita.christoffel_smooth g q j i k).continuousOn.mono
      (fun z hz => (hImage hz).1)
  have hNext (β : Fin (p+1) → Fin 4) (l : Fin r) : MemLp (next β l) 2 dy := by
    exact MemLp.mono_measure hdy (hTensorDeriv q β l K₀ hK₀ hImage)
  have hCorrected (i : Fin 4) (γ : Index) : MemLp (df i γ) 2 dy := by
    let β : Fin (p+1) → Fin 4 := Fin.cases (motive := fun _ => Fin 4) i γ.1
    have hLeading := hNext β γ.2
    have hBundle : MemLp (fun z => ∑ c : Fin r, conn i γ.2 c z * f (γ.1, c) z) 2 dy :=
      memLp_finsetSum _ (fun c _ => memLp_mul_of_continuousOn_compact hK₀ hV₀ hSV
        (hConn i γ.2 c) (hCoeff (γ.1, c)))
    have hTangent : MemLp (fun z => ∑ t : Fin p, ∑ j : Fin 4,
        christ i j (γ.1 t) z * f (Function.update γ.1 t j, γ.2) z) 2 dy :=
      memLp_finsetSum _ (fun t _ => memLp_finsetSum _ (fun j _ =>
        memLp_mul_of_continuousOn_compact hK₀ hV₀ hSV
          (hChrist i j (γ.1 t)) (hCoeff (Function.update γ.1 t j, γ.2))))
    change MemLp (fun z => next β γ.2 z -
      (∑ c : Fin r, conn i γ.2 c z * f (γ.1, c) z) +
      ∑ t : Fin p, ∑ j : Fin 4, christ i j (γ.1 t) z *
        f (Function.update γ.1 t j, γ.2) z) 2 dy
    exact (hLeading.sub hBundle).add hTangent
  have hu : MemLp u 2 dy := euclidean_memLp_coordinatewise hCoeff
  have hdu (i : Fin 4) : MemLp (du i) 2 dy := euclidean_memLp_coordinatewise (hCorrected i)
  have hScalar (i : Fin 4) (γ : Index) (t : Z → ℝ) (ht : NativeChartTest domain t) :
      (∫ x, df i γ x * t x) = -(∫ x, f γ x * dcoord i t x) := by
    simpa only [EuclideanSpace.basisFun_apply] using
      hNativeScalar q i γ.1 γ.2 t ht.1 ht.2.1 ht.2.2
  have hVec (i : Fin 4) (v : Z → P) (hv : NativeChartTest V₀ v) :
      (∫ x, inner ℝ (du i x) (v x) ∂dy) =
        -(∫ x, inner ℝ (u x) (fderiv ℝ v x (d i)) ∂dy) :=
    vector_test_of_native_coordinates hV₀ hVD hCoeff hCorrected hScalar i v hv

  obtain ⟨_, _, _, _, _, _, _, hTransport⟩ :=
    OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets.the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets
      P X e W hW hCompact hClosure hE hInv A hA
  obtain ⟨haW, hdaW, _, hPlain⟩ := hTransport u du hu hdu hVec
  have hρW : ContDiffOn ℝ ∞ ρ W := hρ.mono (subset_closure.trans hClosure)
  have hPosW (z : Z) (hz : z ∈ W) : 0 < ρ z := hρPos z (hClosure (subset_closure hz))
  obtain ⟨C, hC, hBound⟩ := bounded_density W ρ hW hCompact (hρ.continuousOn.mono hClosure)
  have hLift {v : Z → X} (h : MemLp v 2 dx) : MemLp v 2 μ :=
    h.of_measure_le_smul hC hBound
  have haμ : MemLp aW 2 μ := hLift haW
  have hdaμ (i : Fin 4) : MemLp (daW i) 2 μ := hLift (hdaW i)
  refine ⟨hu, hdu, (fun i v hv hc hs => hVec i v ⟨hv, hc, hs⟩), haW, hdaW, haμ, hdaμ, ?_⟩
  intro i v hv hc hs Dρ
  exact physical_tests_of_unweighted hW hρW hPosW haμ (hdaμ i) hLift i
    (fun t ht => (hPlain i t ht).2.2) v ⟨hv, hc, hs⟩



end NativeAdjointWeakTest

namespace NativeAdjointCoverCorrection

open CovariantSobolev KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open private nativeMap coverMap nativeOpen local_chart_pair pushed_constant_has_smooth_germ
  metric_dual_global_fields coordinate_expansion multilinear_update_sum
  cons_distributes from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCorrectionsCommuteWithTheActualCover

private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev Axis := Fin 4
private abbrev BasisAdj := ASDDomains.coefficientBasis
private abbrev P (p : ℕ) := EuclideanSpace ℝ ((Fin p → Axis) × Fin (Module.finrank ℝ Adj))

section NativeTensorValues

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

private theorem smooth_tensor_with_prescribed_value :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (p : ℕ)
      (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (x : ASDGeometry.Complement G),
      ∃ T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p, SmoothTensor Adj T ∧ T x = a x := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro g p a x
  let M := ASDGeometry.Complement G
  let Y := ASDAdjoint.Fiber E
  obtain ⟨W,hW,hWval⟩ := metric_dual_global_fields g x
  have hExt (α : Fin p → Axis) : ∃ s : ∀ q : M, Y q,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Adj)) ∞
        (fun q => (⟨q,s q⟩ : TotalSpace Adj Y)) ∧
      s x = a x (fun i => dir (α i)) := by
    let v : Y x := a x (fun i => dir (α i))
    obtain ⟨U,hU,hSmooth⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) Adj v (k := ∞)
    obtain ⟨s,hs,he⟩ := original_local_smooth_section_has_global_germ
      (interior U) isOpen_interior x (mem_interior_iff_mem_nhds.mpr hU)
      (FiberBundle.extend Adj v) (hSmooth.mono interior_subset)
    have hx : x ∈ {q : M | s q = FiberBundle.extend Adj v q} := mem_of_mem_nhds he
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
  · apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mpr
    intro U hU A hA
    have hTerm (α : Fin p → Axis) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Adj)) ∞
        (fun q => (⟨q,(∏ i : Fin p, g.tensor q (W (α i) q) (A i q)) • s α q⟩ :
          TotalSpace Adj Y)) U := by
      have hProd : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
          (fun q => ∏ i : Fin p, g.tensor q (W (α i) q) (A i q)) U :=
        contMDiffOn_finsetProd (t := Finset.univ) fun i _ =>
          LeviCivitaSmooth.metric_pairing_contMDiffOn g U hU (W (α i)) (A i)
            (hW (α i)).contMDiffOn (hA i)
      exact hProd.smul_section (hs α).contMDiffOn
    apply (ContMDiffOn.sum_section (s := Finset.univ) (fun α _ => hTerm α)).congr
    intro q hq
    exact congrArg (fun v : Y q => (⟨q,v⟩ : TotalSpace Adj Y)) (hT q (fun j => A j q))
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

private theorem chart_array_derivative_is_weak_partial :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor Adj T)
      (q : ASDGeometry.Complement G) (y : Coord),
      y ∈ CovariantWeakSobolev.chartDomain (n := 4) Adj (V := ASDAdjoint.Fiber E) q →
      ∀ j : Axis,
        fderiv ℝ (NativeAdjointRawCoordinates.tensorCoefficientArray E J BasisAdj T q) y (dir j) =
          (WithLp.toLp 2 (fun γ =>
            CovariantWeakSobolev.weakPartialCoefficient Adj g D.val BasisAdj T
              (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) q j γ.1 γ.2 y) : P p) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro g A D p T hT q y hy j
  apply PiLp.ext
  intro γ
  rw [NativeAdjointRawCoordinates.tensorCoefficientArray_fderiv_component E J BasisAdj T hT q y hy]
  change _ = CovariantWeakSobolev.weakPartialCoefficient Adj g D.val BasisAdj T
    (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) q j γ.1 γ.2 y
  unfold CovariantWeakSobolev.weakPartialCoefficient
  have hCons {i : Axis} {w : Fin p → Axis} : (fun k => Fin.cases i w k) = Fin.cons i w := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  rw [hCons, NativeAdjointRawCoordinates.adjointFirstTensor_coefficient_eq_operator E J g A D BasisAdj T hT
    q y hy j γ.1 γ.2]
  unfold NativeAdjointRawCoordinates.coefficientOperator
  rw [EuclideanSpace.basisFun_apply]
  ring

end NativeTensorValues

private theorem adjoint_chart_apply_derivative {p : ℕ} (A : Coord → P p →L[ℝ] Adj)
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


private theorem adjoint_cover_corrected_partial :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let J := S.adjoint;
  let X := ASDAdjoint.AdjointModel;
  let Y := ASDAdjoint.Fiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let Z := Model 4;
  let r := (Module.finrank ℝ ASDAdjoint.AdjointModel);
  let b := ASDDomains.coefficientBasis;
  let g := S.metricData.metric;
  let DE := S.nativeAdjoint;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let P := fun p : ℕ => EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r);
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    let pc := ASDAdjoint.coverPoint ν C.chart;
    let tc := ASDAdjoint.coverTangent ν C.chart;
    let read := fun (z : U₀) (T : Y (pc z)) => C.fiberIsometry z T;
    ∀ (gc : SmoothMetric (n := 4) Z),
      (∀ (z : U₀) (u v : Z), gc.tensor z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          g.tensor (pc z) (tc z u) (tc z v)) →
    ∀ B : Z → Z →L[ℝ] X →L[ℝ] X,
      (∀ v : Z, ContDiffOn ℝ ∞
        (fun z => (B z v : ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)) U) →
      (∀ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T →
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
          slot p a (Function.update w l j) x := by
  classical
  intro K disk ν omega S
  dsimp only
  intro s gc hMetric B hBs hB q e hs hTarget he heInv hChange hTangent p w A hAs hRead a da z hz i
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let Y := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let C := S.atlas.charts s
  let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let _ : ∀ y : Coord, Decidable (y ∈ U₀) := fun _ => Classical.propDecidable _
  let pc := ASDAdjoint.coverPoint ν C.chart
  let tc := ASDAdjoint.coverTangent ν C.chart
  let x : U₀ := ⟨z,hs hz⟩
  let y := e z
  let Γ := originalCoverChristoffelLinear gc
  let read (ξ : U₀) (v : Y (pc ξ)) : Adj :=
    C.fiberIsometry ξ v
  let frame (ξ : U₀) : Y (pc ξ) →ₗ[ℝ] Adj :=
    (C.fiberIsometry ξ).toLinearEquiv.toLinearMap
  have hReadLin (ξ : U₀) (v : Y (pc ξ)) : read ξ v = frame ξ v := rfl
  let pack {d : ℕ} (T : Tensor (n := 4) (V := Y) d) : Coord → P d :=
    NativeAdjointRawCoordinates.tensorCoefficientArray E J BasisAdj T q
  let slot {d : ℕ} (T : Tensor (n := 4) (V := Y) d) (β : Fin d → Axis) (ξ : U₀) : Adj :=
    read ξ (T (pc ξ) (fun j => tc ξ (dir (β j))))
  let part (T : Tensor (n := 4) (V := Y) p) (DT : Tensor (n := 4) (V := Y) (p+1))
      (j : Axis) : P p :=
    WithLp.toLp 2 (fun γ =>
      CovariantWeakSobolev.weakPartialCoefficient Adj g S.nativeAdjoint.val BasisAdj T DT q j γ.1 γ.2 y)
  let v := fderiv ℝ (fun t : Coord => e t) z (dir i)
  let φ := nativeMap q e
  let ψ := coverMap q e
  have hNativeTarget (t : Coord) (ht : t ∈ e.source) :
      e t ∈ CovariantWeakSobolev.chartDomain (n := 4) Adj (V := Y) q :=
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
  have hSmooth (T : Tensor (n := 4) (V := Y) p) (hT : SmoothTensor Adj T) :
      let DT := AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val T hT;
      fderiv ℝ A z (dir i) (pack T y) +
        A z (∑ j : Axis, v.ofLp j • part T DT j) =
      slot DT (Fin.cons i w) x - B z (dir i) (slot T w x) +
        ∑ l : Fin p, ∑ j : Axis, (Γ z (dir i) (dir (w l))).ofLp j •
          slot T (Function.update w l j) x := by
    dsimp only
    let DT := AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val T hT
    let σ : ASDAdjoint.Section E := fun q' => T q' (fun l => X (w l) q')
    have hσ : ASDAdjoint.SmoothSection E J σ := by
      exact contMDiffOn_univ.mp (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT
        Set.univ isOpen_univ (fun l => X (w l)) (fun l => (hXs (w l)).contMDiffOn))
    let fEnd : Coord → Adj := fun t => if ht : t ∈ U₀ then read ⟨t,ht⟩ (σ (pc ⟨t,ht⟩)) else 0
    have hBValue : fderiv ℝ fEnd z (dir i) + B z (dir i) (fEnd z) =
        read x (S.nativeAdjoint.val σ (pc x) (tc x (dir i))) :=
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
      ((NativeAdjointRawCoordinates.tensorCoefficientArray_contDiffOn E J BasisAdj T hT q y hy).contDiffAt
        ((NativeAdjointRawCoordinates.chartDomain_isOpen E J q).mem_nhds hy)).differentiableAt (by simp)
    have hDA := adjoint_chart_apply_derivative A (pack T) e z (dir i)
      (((hAs z hz).contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp))
      hPackSmooth (((he z hz).contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp))
    have hDPart (j : Axis) : fderiv ℝ (pack T) (e z) (dir j) = part T DT j :=
      chart_array_derivative_is_weak_partial E J g S.reference.val.val S.nativeAdjoint T hT q y hy j
    rw [hFd.fderiv_eq, hDA, hVal] at hBValue
    simp only [hDPart] at hBValue
    let fields : Fin (p+1) → VectorField (n := 4) (M := M) := Fin.cons (X i) (fun l => X (w l))
    have hFields' (l : Fin (p+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q' => (⟨q',fields l q'⟩ : TangentBundle (𝓡 4) M)) (pc x) := by
      refine Fin.cases ?_ (fun j => ?_) l
      · exact (hXs i).contMDiffAt.mdifferentiableAt (by simp)
      · exact (hXs (w j)).contMDiffAt.mdifferentiableAt (by simp)
    have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g S.nativeAdjoint.val T hT
      (pc x) fields hFields'
    have hStepArgs : (fun l => fields l (pc x)) = (fun l => tc x (dir (((Fin.cons i w : Fin (p+1) → Axis) l)))) := by
      funext l
      exact Fin.cases (hValueX i) (fun j => hValueX (w j)) l
    rw [hStepArgs] at hStep
    let Re := frame x
    have hStepRead := congrArg Re hStep
    change Re (S.nativeAdjoint.val σ (pc x) (X i (pc x)) -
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
      (γ : (Fin p → Axis) × Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) :
      (pack (slice DT j) y).ofLp γ =
        CovariantWeakSobolev.tensorCoefficient Adj BasisAdj DT q
          (fun l => Fin.cases j γ.1 l) γ.2 y := by
    change CovariantWeakSobolev.tensorCoefficient Adj BasisAdj (slice DT j) q γ.1 γ.2 y = _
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
        exact congrArg (fun b : Adj => v.ofLp j • b) (hRead (slice DT j) z hz)
      _ = read x (∑ j : Axis, v.ofLp j • DT (pc x)
          (Fin.cons (show Coord from chartFrame q y j) (fun l => tc x (dir (w l))))) := by
        simp only [hC, hReadLin x, map_sum, map_smul]
      _ = _ := by
        rw [← cons_distributes, hHead]
        change _ = read x (DT (pc x) (fun l => tc x (dir (((Fin.cons i w : Fin (p+1) → Axis) l)))))
        rw [hConsArgs]
  let low (T : Tensor (n := 4) (V := Y) p) (j : Axis) : P p :=
    WithLp.toLp 2 (fun γ =>
      -(∑ input : Fin (Module.finrank ℝ ASDAdjoint.AdjointModel),
        CovariantWeakSobolev.connectionCoefficient Adj S.nativeAdjoint.val BasisAdj q j γ.2 input y *
        CovariantWeakSobolev.tensorCoefficient Adj BasisAdj T q γ.1 input y) +
      ∑ l : Fin p, ∑ k : Axis, christoffel g q y k j (γ.1 l) *
        CovariantWeakSobolev.tensorCoefficient Adj BasisAdj T q (Function.update γ.1 l k) γ.2 y)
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
  obtain ⟨T,hT,hTa⟩ := smooth_tensor_with_prescribed_value E J g p a (pc x)
  let DT := AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val T hT
  have hTa' : T (φ z) = a (φ z) := by rw [hPoint z hz]; exact hTa
  have hCoeff (β : Fin p → Axis) (j : Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) :
      CovariantWeakSobolev.tensorCoefficient Adj BasisAdj T q β j y =
        CovariantWeakSobolev.tensorCoefficient Adj BasisAdj a q β j y := by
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
    _ = slot da (Fin.cons i w) x + rhs := congrArg (fun t : Adj => slot da (Fin.cons i w) x + t) hLower
    _ = _ := by dsimp only [rhs]; abel

end NativeAdjointCoverCorrection

namespace NativeOrderedTensor

private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev adjRank := Module.finrank ℝ Adj
private abbrev adjBasis : OrthonormalBasis (Fin adjRank) ℝ Adj :=
  stdOrthonormalBasis ℝ Adj

private local instance axisTensorFiniteDimensional (p : ℕ) :
    FiniteDimensional ℝ (AxisTensor Adj p) :=
  FiniteDimensional.of_injective (axisCoordEquiv p adjBasis).toLinearMap
    (axisCoordEquiv p adjBasis).injective

private abbrev pack (p : ℕ) :
    AxisTensor Adj p ≃L[ℝ] AxisCoeff (Fintype.card (AxisIndex adjRank p)) :=
  (packedAxisCoord p adjBasis).toContinuousLinearEquiv

private def packIso (p : ℕ) :
    EuclideanSpace ℝ (AxisIndex adjRank p) ≃ₗᵢ[ℝ]
      AxisCoeff (Fintype.card (AxisIndex adjRank p)) :=
  ((EuclideanSpace.basisFun (AxisIndex adjRank p) ℝ).reindex (Fintype.equivFin _)).repr

private def baseSlotEmbed (p : ℕ) (a : Fin p → Fin 4) :
    Adj →L[ℝ] AxisCoeff (Fintype.card (AxisIndex adjRank p)) :=
  (packIso p).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (∑ l : Fin adjRank,
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin adjRank => ℝ) l).comp
        adjBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap).smulRight
          (EuclideanSpace.single (a,l) 1))

private theorem pack_eq_baseSlot_sum (p : ℕ) (T : AxisTensor Adj p) :
    pack p T = ∑ a : Fin p → Fin 4, baseSlotEmbed p a (T (axisBasis ∘ a)) := by
  have h₁ : pack p T = packIso p (TensorHSReadout.coord axisBasis adjBasis T) := rfl
  rw [h₁]
  classical
  apply (packIso p).symm.injective
  rw [(packIso p).symm_apply_apply, map_sum]
  have hEmb (a : Fin p → Fin 4) :
      (packIso p).symm (baseSlotEmbed p a (T (axisBasis ∘ a))) =
        ∑ l : Fin adjRank, ((adjBasis.repr (T (axisBasis ∘ a))).ofLp l) •
          (EuclideanSpace.single (a,l) 1 : EuclideanSpace ℝ (AxisIndex adjRank p)) := by
    change (packIso p).symm (packIso p _) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    change (∑ l : Fin adjRank,
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin adjRank => ℝ) l).comp
        adjBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap).smulRight
          (EuclideanSpace.single (a,l) 1)) (T (axisBasis ∘ a)) = _
    rw [_root_.sum_apply]; rfl
  simp_rw [hEmb]
  rw [← Fintype.sum_prod_type']
  let out := TensorHSReadout.coord axisBasis adjBasis T
  change out = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (AxisIndex adjRank p) ℝ).sum_repr out]
  apply Finset.sum_congr rfl
  intro δ _
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  change (TensorHSReadout.coord axisBasis adjBasis T δ) •
      (EuclideanSpace.single δ 1 : EuclideanSpace ℝ (AxisIndex adjRank p)) =
    ((adjBasis.repr (T (axisBasis ∘ δ.1))).ofLp δ.2) •
      (EuclideanSpace.single δ 1 : EuclideanSpace ℝ (AxisIndex adjRank p))
  rw [TensorHSReadout.coord_apply, adjBasis.repr_apply_apply, real_inner_comm]; rfl



end NativeOrderedTensor

private abbrev Adj := ASDAdjoint.AdjointModel

open private coordinate_expansion multilinear_update_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCorrectionsCommuteWithTheActualCover

private theorem tensorLower_on_basis {r : ℕ}
    (B : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj)
    (Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord)
    (x : Coord) (i : Fin 4) (w : Fin r → Fin 4) (T : AxisTensor Adj r) :
    originalCoverTensorLower r (B x) (Γ x) T (axisBasis i) (axisBasis ∘ w) =
      B x (axisBasis i) (T (axisBasis ∘ w)) -
        ∑ l : Fin r, ∑ j : Fin 4, (Γ x (axisBasis i) (axisBasis (w l))).ofLp j •
          T (axisBasis ∘ Function.update w l j) := by
  rw [original_cover_tensor_lower_value]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  let Γi := Γ x (axisBasis i) (axisBasis (w l))
  change T (Function.update (axisBasis ∘ w) l Γi) = _
  have hΓi : Γi = ∑ j : Fin 4, Γi.ofLp j • axisBasis j := by
    simpa only [EuclideanSpace.basisFun_apply] using (coordinate_expansion Γi).symm
  conv_lhs => rw [hΓi]
  rw [multilinear_update_sum]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply congrArg T
  funext a
  by_cases h : a = l <;> simp [h, Function.comp_apply]


namespace NativeAdjointWeakCover

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1900000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open private compact_open_at restrict_physical covariant_physical_test from
  KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores
open private glue_compact_tests memLp_bounded_operator translated_physical translated_ball
  toOriginalTest toOriginalTest_data translated_weightedDir pair_translate_isometry from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart
open private euclidean_memLp_coordinatewise from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests
open private weightedDir from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart

private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev Rank (p k : ℕ) := CovariantSobolev.tensorRank p k
private abbrev vec (i : Fin 4) : Coord := EuclideanSpace.single i (1 : ℝ)

private def nativeSlot
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ}
    (T : ASDAdjoint.CovariantTensor E p) (a : Fin p → Fin 4) (z : Coord) : Adj := by
  classical
  exact if hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
    originalAxisTensorLift E C T ⟨z,hz⟩ (fun j => vec (a j))
    else 0

private theorem native_slot_is_actual
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ}
    (T : ASDAdjoint.CovariantTensor E p) (w : Fin p → Fin 4) :
    nativeSlot E C T w = fun z => originalActualOffAxisCoverTensor E J C p T z
      (axisBasis ∘ w) := by
  classical
  funext z
  by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
  · rw [nativeSlot, dite_eq_left hz]
    have hArgs : (fun j => vec (w j)) = axisBasis ∘ w := by
      funext j
      exact (EuclideanSpace.basisFun_apply (Fin 4) ℝ (w j)).symm
    calc
      _ = originalAxisTensorLift E C T ⟨z,hz⟩ (axisBasis ∘ w) :=
        congrArg (fun a : Fin p → Coord => originalAxisTensorLift E C T ⟨z,hz⟩ a) hArgs
      _ = _ := (originalAxisTensorLift_value E C T ⟨z,hz⟩ (axisBasis ∘ w)).trans
        (original_actual_off_axis_cover_tensor_full_value E J C p T ⟨z,hz⟩
          (axisBasis ∘ w)).symm
  · rw [nativeSlot, dite_eq_right hz]
    unfold originalActualOffAxisCoverTensor
    rw [dite_eq_right hz, zero_apply]

private def nativeLowerSlot
    {r : ℕ} (C : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj)
    (Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord)
    (i : Fin 4) (w : Fin r → Fin 4) (J : (Fin r → Fin 4) → Coord → Adj) (z : Coord) : Adj :=
  C z (vec i) (J w z) -
    ∑ l : Fin r, ∑ j : Fin 4, (Γ z (vec i) (vec (w l))).ofLp j •
      J (Function.update w l j) z

private theorem native_adjoint_slot_cover_weak
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    ∀ (gc : SmoothMetric (n := 4) Coord),
    let g := S.metricData.metric;
    let Γ := originalCoverChristoffelLinear gc;
    (∀ (z : U₀) (v w : Coord),
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w)) →
    ∀ (D : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj),
    ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint D →
    ∀ (c : Coord) (radius : ℝ),
    let O := Metric.ball c radius;
    Metric.closedBall c radius ⊆ U →
    ∀ (ρ : Coord → ℝ), ContDiff ℝ ∞ ρ → (∀ z, 0 < ρ z) →
    let μ := ((volume : Measure Coord).restrict O).withDensity (fun z => ENNReal.ofReal (ρ z));
    ∀ (p m : ℕ) (T : ∀ k : ℕ, ASDAdjoint.CovariantTensor E (Rank p k)),
    (∀ k, k < m → CovariantWeakSobolev.WeakCovariantDerivative Adj g S.nativeAdjoint.val
      ASDDomains.coefficientBasis (T k) (T (k+1))) →
    (∀ k, k ≤ m → ∀ w, MemLp (nativeSlot E C (T k) w) 2 μ) →
    ∀ k, k < m → ∀ (i : Fin 4) (w : Fin (Rank p k) → Fin 4) (v : Coord → Adj),
    NativeChartTest (O ∩ U₀) v →
      (∫ z : Coord, inner ℝ (nativeSlot E C (T (k+1)) (Fin.cons i w) z) (v z) ∂μ) =
      -(∫ z : Coord, inner ℝ (nativeSlot E C (T k) w z) (weightedDir ρ i v z) ∂μ) +
        (∫ z : Coord, inner ℝ (nativeLowerSlot D Γ i w (nativeSlot E C (T k)) z) (v z) ∂μ) := by
  classical
  intro G M E J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro s C U U₀ gc g Γ hMetric D hD c radius O hClosed ρ hρ hρPos μ p m T hStep hLp
    k hk i w v hv
  have hO : IsOpen O := Metric.isOpen_ball
  have hO₀ : IsOpen (O ∩ U₀) := hO.inter C.offAxis_open
  have hOclosed : closure O ⊆ Metric.closedBall c radius :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hComp : IsCompact (closure O) :=
    (isCompact_closedBall c radius).of_isClosed_subset isClosed_closure hOclosed
  have hCover : closure O ⊆ U := hOclosed.trans hClosed
  let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ.continuous
  have hOnO : ∀ᵐ z ∂μ, z ∈ O := (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem hO.measurableSet)
  have hDS (a : Coord) : ContDiffOn ℝ ∞ (fun z => D z a) U :=
    hD.1.clm_apply contDiffOn_const
  have hBRead (τ : ASDAdjoint.Section E) (hτ : ASDAdjoint.SmoothSection E J τ) :
      ContDiffOn ℝ ∞ (ASDAdjoint.localLift E C τ) U₀ ∧
      ∀ (z : U₀) (a : Coord),
        fderiv ℝ (ASDAdjoint.localLift E C τ) z.val a +
          D z.val a (ASDAdjoint.localLift E C τ z.val) =
        C.fiberIsometry z (S.nativeAdjoint.val τ (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z a)) := by
    have hs := original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C τ hτ
    refine ⟨?_,?_⟩
    · intro z hz
      let Uo : TopologicalSpace.Opens Coord := ⟨U₀,C.offAxis_open⟩
      let w : Uo := ⟨z,hz⟩
      have hAt : ContMDiffAt 𝓘(ℝ,Coord) 𝓘(ℝ,Adj) ∞
          (fun x : Uo => ASDAdjoint.localLift E C τ x.val) w := by
        apply (hs w).congr_of_eventuallyEq
        exact Eventually.of_forall fun x => by
          have hx : (x : Coord) ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := x.property
          change ASDAdjoint.localLift E C τ (x : Coord) =
            C.fiberIsometry ⟨(x : Coord),hx⟩
              (τ (ASDAdjoint.coverPoint ν C.chart ⟨(x : Coord),hx⟩))
          unfold ASDAdjoint.localLift
          exact dite_eq_left hx
      exact ((contMDiffAt_subtype_iff (x := w)).mp hAt).contDiffAt.contDiffWithinAt
    · intro z a
      simpa only [fderivWithin_of_mem_nhds (C.offAxis_open.mem_nhds z.property)] using hD.2.2 τ hτ z a
  have hCorrMem : MemLp (nativeLowerSlot D Γ i w (nativeSlot E C (T k))) 2 μ := by
    have hB : MemLp (fun z => D z (vec i) (nativeSlot E C (T k) w z)) 2 μ :=
      memLp_bounded_operator hO hOnO hComp ((hDS (vec i)).continuousOn.mono hCover) (hLp k hk.le w)
    have hΓSmooth : ContDiff ℝ ∞ Γ := original_cover_christoffel_linear_smooth gc
    have hΓ (l : Fin (Rank p k)) (j : Fin 4) :
        MemLp (fun z => (Γ z (vec i) (vec (w l))).ofLp j •
          nativeSlot E C (T k) (Function.update w l j) z) 2 μ := by
      let A (z : Coord) : Adj →L[ℝ] Adj := (Γ z (vec i) (vec (w l))).ofLp j • ContinuousLinearMap.id ℝ Adj
      have hs : Continuous A := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j).continuous.comp
        ((hΓSmooth.clm_apply contDiff_const).clm_apply contDiff_const).continuous).smul continuous_const
      exact memLp_bounded_operator hO hOnO hComp hs.continuousOn (hLp k hk.le (Function.update w l j))
    exact hB.sub (memLp_finsetSum _ (fun l _ => memLp_finsetSum _ (fun j _ => hΓ l j)))
  refine glue_compact_tests hρ hρPos i (hLp k hk.le w) (hLp (k+1) hk (Fin.cons i w)) hCorrMem ?_ hv
  intro x hx
  let z₀ : U₀ := ⟨x,hx.2⟩
  let q := ASDAdjoint.coverPoint ν C.chart z₀
  obtain ⟨e,hSource,hxe,hTarget,he,heInv,heValue,heTangent,hRecoder⟩ :=
    actual_adjoint_cover_chart S hν.ne' s z₀
  obtain ⟨W,hOpen,hxW,hCompact,hSub⟩ :=
    compact_open_at (e.open_source.inter hO₀) (show x ∈ e.source ∩ (O ∩ U₀) from ⟨hxe,hx⟩)
  have hWe : closure W ⊆ e.source := hSub.trans inter_subset_left
  have hWO : W ⊆ O := subset_closure.trans (hSub.trans (inter_subset_right.trans inter_subset_left))
  have hWdom : (e : Coord → Coord) '' closure W ⊆
      CovariantWeakSobolev.chartDomain (n := 4) Adj (V := ASDAdjoint.Fiber E) q := by
    rintro _ ⟨z,hz,rfl⟩
    exact hTarget (e.map_source (hWe hz))
  obtain ⟨Rec,hRecSmooth,hRecValue⟩ := hRecoder (Rank p k) w
  let P := EuclideanSpace ℝ ((Fin (Rank p k) → Fin 4) × Fin (Module.finrank ℝ Adj))
  let u (y : Coord) : P := WithLp.toLp 2 fun a =>
    CovariantWeakSobolev.tensorCoefficient Adj ASDDomains.coefficientBasis (T k) q a.1 a.2 y
  let du (j : Fin 4) (y : Coord) : P := WithLp.toLp 2 fun a =>
    CovariantWeakSobolev.weakPartialCoefficient Adj g S.nativeAdjoint.val ASDDomains.coefficientBasis
      (T k) (T (k+1)) q j a.1 a.2 y
  let aW (z : Coord) := Rec z (u (e z))
  let daW (j : Fin 4) (z : Coord) :=
    fderiv ℝ Rec z (vec j) (u (e z)) +
      Rec z (∑ l : Fin 4, (fderiv ℝ (e : Coord → Coord) z (vec j)).ofLp l • du l (e z))
  let μW := ((volume : Measure Coord).restrict W).withDensity (fun z => ENNReal.ofReal (ρ z))
  have hμW : μ.restrict W = μW := restrict_physical hOpen hWO ρ
  have hWAe : ∀ᵐ z ∂μW, z ∈ W :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hOpen.measurableSet)
  let _ : IsLocallyFiniteMeasure μW := IsLocallyFiniteMeasure.withDensity_ofReal hρ.continuous
  have hExactCorrection :=
    NativeAdjointCoverCorrection.adjoint_cover_corrected_partial
      S s gc hMetric D hDS hBRead q e hSource hTarget he heInv heValue heTangent
  refine ⟨W,hOpen,hxW,?_⟩
  intro v hv
  have hTrans := adjoint_weak_density_chart_test S (Rank p k) q (T k) (T (k+1))
    (hStep k hk) e W hOpen hCompact hWe hWdom he heInv Rec hRecSmooth ρ hρ.contDiffOn (fun z _ => hρPos z)
  obtain ⟨_,_,_,_,_,_,_,hTransportTest⟩ := hTrans
  obtain ⟨hInt,_,hEq⟩ := hTransportTest i v hv.1 hv.2.1 hv.2.2
  have hAOn (z : Coord) (hz : z ∈ W) : aW z = nativeSlot E C (T k) w z := by
    have hez := hWe (subset_closure hz)
    rw [nativeSlot, dite_eq_left (hSource hez)]
    exact hRecValue (T k) z hez
  have hDAOn (z : Coord) (hz : z ∈ W) : daW i z =
      nativeSlot E C (T (k+1)) (Fin.cons i w) z -
        nativeLowerSlot D Γ i w (nativeSlot E C (T k)) z := by
    have hez := hWe (subset_closure hz)
    have heq := hExactCorrection (Rank p k) w Rec hRecSmooth hRecValue (T k) (T (k+1)) z hez i
    have hOffRead {d : ℕ} (P : ASDAdjoint.CovariantTensor E d) (a : Fin d → Fin 4) :
        nativeSlot E C P a z = originalAxisTensorLift E C P ⟨z,hSource hez⟩ (fun j => vec (a j)) := by
      unfold nativeSlot
      rw [dite_eq_left (hSource hez)]
    simp only [nativeLowerSlot,hOffRead]
    exact heq.trans (by abel)
  have hNextLp : MemLp (nativeSlot E C (T (k+1)) (Fin.cons i w)) 2 μW := by
    rw [← hμW]
    exact (hLp (k+1) hk _).mono_measure Measure.restrict_le_self
  rw [hμW]
  exact covariant_physical_test (aLocal := aW) (daLocal := daW i) (dtest := weightedDir ρ i v)
    hWAe hAOn hDAOn hNextLp hv.1 hv.2.1 hInt hEq


open private extend_off_axis_aestronglyMeasurable restrict_aestronglyMeasurable_of_local
  source_to_chart_ae det_of_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp

private theorem native_adj_slot_aestronglyMeasurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hS : S.GeometryConditions) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p),
    (∀ (q : M) (w : Fin p → Fin 4) (l : Fin (Module.finrank ℝ Adj)),
      CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) Adj
        (V := ASDAdjoint.Fiber E) q)
        (CovariantWeakSobolev.tensorCoefficient Adj ASDDomains.coefficientBasis T q w l)) →
    ∀ w, AEStronglyMeasurable (nativeSlot E C T w) (volume : Measure Coord) := by
  classical
  intro G M E J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro s C U₀ p T hNative w
  have hTangent := same_original_normal_cover_tangent_equiv G ν S.metricData hS.metric s
  rw [← hS.atlasReduction.1 s] at hTangent
  refine extend_off_axis_aestronglyMeasurable C.offAxis_open
    (restrict_aestronglyMeasurable_of_local U₀ (nativeSlot E C T w) ?_)
    (fun z hz => dite_eq_right hz)
  intro x hx
  let z₀ : U₀ := ⟨x,hx⟩
  let q := ASDAdjoint.coverPoint ν C.chart z₀
  obtain ⟨e,hs,hxe,hTarget,he,_,_,heTangent,hRecoder⟩ :=
    actual_adjoint_cover_chart S hν.ne' s z₀
  obtain ⟨W,hW,hxW,hKCe,hSub⟩ := compact_open_at e.open_source hxe
  have hWe : W ⊆ e.source := subset_closure.trans hSub
  let Q := (e : Coord → Coord) '' closure W
  have hQ : IsCompact Q := hKCe.image_of_continuousOn (he.continuousOn.mono hSub)
  have hQSub : Q ⊆ CovariantWeakSobolev.chartDomain (n := 4) Adj (V := ASDAdjoint.Fiber E) q := by
    rintro _ ⟨y,hy,rfl⟩
    exact hTarget (e.map_source (hSub hy))
  have hDet (z : Coord) (hz : z ∈ W) : (fderiv ℝ (e : Coord → Coord) z).det ≠ 0 := by
    apply det_of_injective
    intro u v huv
    let za : U₀ := ⟨z, hs (hWe hz)⟩
    obtain ⟨L,hL⟩ := hTangent za
    obtain ⟨hbu,htu⟩ := heTangent z (hWe hz) u
    obtain ⟨hbv,htv⟩ := heTangent z (hWe hz) v
    have hb : hbv = hbu := Subsingleton.elim _ _
    apply L.injective
    rw [hL, hL, htu, htv, hb, huv]
  obtain ⟨R,hRs,hR⟩ := hRecoder p w
  let P := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin (Module.finrank ℝ Adj))
  let u (y : Coord) : P := WithLp.toLp 2 (fun a =>
    CovariantWeakSobolev.tensorCoefficient Adj ASDDomains.coefficientBasis T q a.1 a.2 y)
  have hu : MemLp u 2 ((volume : Measure Coord).restrict Q) :=
    euclidean_memLp_coordinatewise (fun γ => hNative q γ.1 γ.2 Q hQ hQSub)
  have hPulled : AEStronglyMeasurable (fun z : Coord => u (e z)) ((volume : Measure Coord).restrict W) :=
    source_to_chart_ae W Q hW e ((he.mono hWe).of_le (by simp))
      (e.injOn.mono hWe) (fun x hx => ⟨x,subset_closure hx,rfl⟩) hDet hu.aestronglyMeasurable
  have hRmeas : AEStronglyMeasurable R ((volume : Measure Coord).restrict W) :=
    (hRs.continuousOn.mono hWe).aestronglyMeasurable hW.measurableSet
  refine ⟨W,hW,hxW,hWe.trans hs,?_⟩
  have happly : Continuous (fun a : (P →L[ℝ] Adj) × P => a.1 a.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (happly.comp_aestronglyMeasurable (hRmeas.prodMk hPulled)).congr ?_
  filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
  rw [nativeSlot, dite_eq_left (hs (hWe hz))]
  exact hR T z (hWe hz)



private theorem unshifted_cover_tensor_memLp
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hS : S.GeometryConditions) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    let Y := ASDAdjoint.Fiber E;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace M := borel M;
    ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    ∀ (gc : SmoothMetric (n := 4) Coord),
    let g := S.metricData.metric;
    (∀ (z : U₀) (v w : Coord),
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w)) →
    ∀ (Q : Set Coord), IsCompact Q →
    ∀ (Mcover : Measure Coord) (q : Coord → M) (Ω : Set M),
      Mcover ≪ (volume : Measure Coord) →
      AEMeasurable q Mcover → Measure.map q Mcover = S.measure.restrict Ω →
      (∀ᵐ z ∂Mcover, ∃ hz : z ∈ U₀, z ∈ Q ∧ q z = ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩) →
      ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p),
      (∀ (a : M) (w : Fin p → Fin 4) (l : Fin (Module.finrank ℝ Adj)),
        CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) Adj
          (V := Y) a) (CovariantWeakSobolev.tensorCoefficient Adj ASDDomains.coefficientBasis T a w l)) →
      MemLp (CovariantWeakSobolev.weightedTensor Adj g ASDDomains.coefficientBasis (fun _ => 1) T)
        2 S.measure →
      MemLp (originalActualOffAxisCoverTensor E J C p T) 2 Mcover := by
  classical
  intro G M E J Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro s C U₀ gc g hg Q hQ Mcover q Ω hAC hq hMap hCover p T hLocal hMem
  let F := originalActualOffAxisCoverTensor E J C p T
  let R := CovariantWeakSobolev.weightedTensor Adj g ASDDomains.coefficientBasis (fun _ => 1) T
  have hFD (z : U₀) (v : Fin p → Coord) := original_actual_off_axis_cover_tensor_full_value E J C p T z v
  have hA (w : Fin p → Fin 4) : AEStronglyMeasurable (fun z => F z (axisBasis ∘ w)) Mcover := by
    rw [← native_slot_is_actual E J C T w]
    exact (native_adj_slot_aestronglyMeasurable S hν hS s T hLocal w).mono_ac hAC
  have hM : AEStronglyMeasurable F Mcover := by
    have he : (fun z => NativeOrderedTensor.pack p (F z)) =
        fun z => ∑ w : Fin p → Fin 4, NativeOrderedTensor.baseSlotEmbed p w (F z (axisBasis ∘ w)) :=
      funext fun z => NativeOrderedTensor.pack_eq_baseSlot_sum p (F z)
    have hh : AEStronglyMeasurable (fun z => NativeOrderedTensor.pack p (F z)) Mcover := by
      rw [he]
      exact Finset.aestronglyMeasurable_fun_sum _ fun w _ =>
        (NativeOrderedTensor.baseSlotEmbed p w).continuous.comp_aestronglyMeasurable (hA w)
    have hp := (NativeOrderedTensor.pack p).symm.continuous.comp_aestronglyMeasurable hh
    exact hp.congr (Eventually.of_forall fun z =>
      (NativeOrderedTensor.pack p).symm_apply_apply (F z))
  obtain ⟨N,hN,hBound⟩ := original_cover_tensor_norm_le_original_CFC_on_compact E J C g gc hg p
    (Module.finrank ℝ Adj) ASDDomains.coefficientBasis Q hQ
  have hRef : MemLp R 2 (Measure.map q Mcover) := by
    rw [hMap]
    exact hMem.mono_measure Measure.restrict_le_self
  have hPull : MemLp (R ∘ q) 2 Mcover :=
    (memLp_map_measure_iff hRef.aestronglyMeasurable hq).mp hRef
  have hDom : ∀ᵐ z ∂Mcover, ‖F z‖ ≤ N * ‖(R ∘ q) z‖ := by
    filter_upwards [hCover] with z hz
    obtain ⟨ho,hzQ,hzq⟩ := hz
    have h := hBound T F hFD ⟨z,ho⟩ hzQ
    rw [← hzq] at h
    have he : R (q z) = CFCMetricReadout.originalTensorReadout Adj g (q z)
        ASDDomains.coefficientBasis (T (q z)) := by
      ext j
      simp [R,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value]
    rwa [← he] at h
  exact MemLp.of_le_mul (f := F) (g := R ∘ q) (c := N) hPull hM hDom



end NativeAdjointWeakCover

open private weightedDir from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart


private theorem memLp_axis_evaluation {r : ℕ} {μ : Measure Coord}
    {f : Coord → AxisTensor ASDAdjoint.AdjointModel r} (hf : MemLp f 2 μ)
    (v : Fin r → Coord) : MemLp (fun z => f z v) 2 μ := by
  let eval : AxisTensor ASDAdjoint.AdjointModel r →L[ℝ] ASDAdjoint.AdjointModel :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Coord) ASDAdjoint.AdjointModel v
  exact ContinuousLinearMap.comp_memLp' (σ := RingHom.id ℝ)
    (E := AxisTensor ASDAdjoint.AdjointModel r) (F := ASDAdjoint.AdjointModel)
    (p := 2) (μ := μ) eval hf

theorem the_same_physical_weak_adjoint_jets_have_their_actual_cover_tests_and_l2 :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hS : S.GeometryConditions),
  let Coord := EuclideanSpace ℝ (Fin 4);
  let Adj := ASDAdjoint.AdjointModel;
  let Rank := CovariantSobolev.tensorRank;
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace M := borel M;
    ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    ∀ (gc : SmoothMetric (n := 4) Coord),
    let g := S.metricData.metric;
    let Γ := originalCoverChristoffelLinear gc;
    (∀ (z : U₀) (v w : Coord),
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w)) →
    ∀ (D : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj),
    ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint D →
    ∀ (c : Coord) (radius : ℝ),
    let O := Metric.ball c radius;
    Metric.closedBall c radius ⊆ U →
    ∀ (ρ : Coord → ℝ), ContDiff ℝ ∞ ρ → (∀ z, 0 < ρ z) →
    let μ := ((volume : Measure Coord).restrict O).withDensity (fun z => ENNReal.ofReal (ρ z));
    ∀ (q : Coord → M) (Ω : Set M),
      AEMeasurable q μ → Measure.map q μ = S.measure.restrict Ω →
      (∀ᵐ z ∂μ, ∃ hz : z ∈ U₀, z ∈ Metric.closedBall c radius ∧
        q z = ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩) →
    ∀ (p m : ℕ) (T : ∀ k : ℕ, ASDAdjoint.CovariantTensor E (Rank p k)),
    (∀ k, k < m → CovariantWeakSobolev.WeakCovariantDerivative Adj g S.nativeAdjoint.val
      ASDDomains.coefficientBasis (T k) (T (k+1))) →
    (∀ k, k ≤ m → ∀ (a : M) (w : Fin (Rank p k) → Fin 4)
      (l : Fin (Module.finrank ℝ Adj)),
        CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) Adj
          (V := ASDAdjoint.Fiber E) a)
          (CovariantWeakSobolev.tensorCoefficient Adj ASDDomains.coefficientBasis (T k) a w l)) →
    (∀ k, k ≤ m → MemLp (CovariantWeakSobolev.weightedTensor Adj g
      ASDDomains.coefficientBasis (fun _ => 1) (T k)) 2 S.measure) →
    let F := fun k => originalActualOffAxisCoverTensor E J C (Rank p k) (T k);
    let basis := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∀ k, k ≤ m → MemLp (F k) 2 μ) ∧
    ∀ k, k < m → ∀ (i : Fin 4) (w : Fin (Rank p k) → Fin 4) (v : Coord → Adj),
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O ∩ U₀ →
      (∫ z : Coord, inner ℝ (F (k+1) z (basis ∘ Fin.cons i w)) (v z) ∂μ) =
      -(∫ z : Coord, inner ℝ (F k z (basis ∘ w))
        (fderiv ℝ v z (basis i) + (fderiv ℝ ρ z (basis i) / ρ z) • v z) ∂μ) +
        (∫ z : Coord, inner ℝ
          (originalCoverTensorLower (Rank p k) (D z) (Γ z) (F k z) (basis i) (basis ∘ w)) (v z) ∂μ)
:= by
  classical
  intro K disk ν omega S hν hS Coord' Adj' rank G M E J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro s C U U₀ gc g Γ hMetric D hD c radius O hClosed ρ hρ hρPos μ q Ω
    hq hMap hCover p m T hStep hLocal hNative F basis
  have hAC : μ ≪ (volume : Measure Coord') :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hLp (k : ℕ) (hk : k ≤ m) : MemLp (F k) 2 μ :=
    NativeAdjointWeakCover.unshifted_cover_tensor_memLp S hν hS s gc hMetric
      (Metric.closedBall c radius) (isCompact_closedBall c radius)
      μ q Ω hAC hq hMap hCover (T k) (hLocal k hk) (hNative k hk)
  refine ⟨hLp, ?_⟩
  have hSlot (k : ℕ) (w : Fin (rank p k) → Fin 4) :
      NativeAdjointWeakCover.nativeSlot E C (T k) w = fun z => F k z (basis ∘ w) :=
    NativeAdjointWeakCover.native_slot_is_actual E J C (T k) w
  have hSlotLp (k : ℕ) (hk : k ≤ m) (w : Fin (rank p k) → Fin 4) :
      MemLp (NativeAdjointWeakCover.nativeSlot E C (T k) w) 2 μ := by
    rw [hSlot]
    exact memLp_axis_evaluation (hLp k hk) (basis ∘ w)
  intro k hk i w v hv hCompact hSupport
  let pair (a b : Coord' → Adj') : ℝ := ∫ z, inner ℝ (a z) (b z) ∂μ
  have hWeak :
      pair (NativeAdjointWeakCover.nativeSlot E C (T (k+1)) (Fin.cons i w)) v =
        -pair (NativeAdjointWeakCover.nativeSlot E C (T k) w) (weightedDir ρ i v) +
        pair (fun z => NativeAdjointWeakCover.nativeLowerSlot D Γ i w
          (NativeAdjointWeakCover.nativeSlot E C (T k)) z) v :=
    NativeAdjointWeakCover.native_adjoint_slot_cover_weak S hν s
      gc hMetric D hD c radius hClosed ρ hρ hρPos p m T hStep hSlotLp
      k hk i w v ⟨hv,hCompact,hSupport⟩
  have hLower (z : Coord') :
      NativeAdjointWeakCover.nativeLowerSlot D Γ i w
          (NativeAdjointWeakCover.nativeSlot E C (T k)) z =
        originalCoverTensorLower (rank p k) (D z) (Γ z) (F k z) (basis i) (basis ∘ w) := by
    rw [show basis = axisBasis from rfl, tensorLower_on_basis]
    simp only [NativeAdjointWeakCover.nativeLowerSlot, NativeAdjointWeakCover.vec,
      hSlot, basis, EuclideanSpace.basisFun_apply]
  have hTestDir (z : Coord') : weightedDir ρ i v z =
      fderiv ℝ v z (basis i) + (fderiv ℝ ρ z (basis i) / ρ z) • v z := by
    rw [show basis i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (Fin 4) ℝ i]
  have hTest : weightedDir ρ i v = fun z => fderiv ℝ v z (basis i) +
      (fderiv ℝ ρ z (basis i) / ρ z) • v z := funext hTestDir
  have hLower' :
      (fun z => NativeAdjointWeakCover.nativeLowerSlot D Γ i w
        (NativeAdjointWeakCover.nativeSlot E C (T k)) z) =
      (fun z => originalCoverTensorLower (rank p k) (D z) (Γ z) (F k z) (basis i)
        (basis ∘ w)) := funext hLower
  rw [hLower', hSlot (k+1) (Fin.cons i w), hSlot k w, hTest] at hWeak
  exact hWeak

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
