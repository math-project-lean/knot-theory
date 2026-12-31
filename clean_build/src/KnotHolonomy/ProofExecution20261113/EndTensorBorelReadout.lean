import KnotHolonomy.ProofExecution20261113.EndGeometryConstruction
import KnotHolonomy.ProofExecution20261113.LocalTensorChartReadout
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.CountableChartCover
import KnotHolonomy.ProofExecution20261113.CountableBorelPatch
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Module MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
run_cmd do let err ← IO.getStderr; err.putStrLn "B95_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E)

private theorem trace_conjugation {q : ASDGeometry.Complement G}
    (U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : E.Fiber q →L[ℂ] E.Fiber q) :
    LinearMap.trace ℂ SU2Model
      (((U.conjStarAlgEquiv T).adjoint.comp (U.conjStarAlgEquiv T)).toLinearMap) =
    LinearMap.trace ℂ (E.Fiber q) ((T.adjoint.comp T).toLinearMap) := by
  have hstar : (U.conjStarAlgEquiv T).adjoint = U.conjStarAlgEquiv T.adjoint := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using (map_star U.conjStarAlgEquiv T).symm
  have hcomp : (U.conjStarAlgEquiv T).adjoint.comp (U.conjStarAlgEquiv T) =
      U.conjStarAlgEquiv (T.adjoint.comp T) := by
    rw [hstar]
    simpa only [ContinuousLinearMap.mul_def] using (map_mul U.conjStarAlgEquiv T.adjoint T).symm
  rw [hcomp]
  have hc : (U.conjStarAlgEquiv (T.adjoint.comp T)).toLinearMap =
      U.toLinearEquiv.conj ((T.adjoint.comp T).toLinearMap) := by
    ext x
    rfl
  rw [hc, LinearMap.trace_conj']


theorem trivialization_norm :
    letI := H.fiberBundle
    letI := H.vectorBundle
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet) (T : ASDWeightedGauge.EndFiber E q),
    ‖(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq T‖ = ‖T‖ := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro a q hq T
  let U := H.unitaryFrame a q hq
  have hv : FrobeniusEnd.toEnd SU2Model
      ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq T) =
      U.conjStarAlgEquiv (FrobeniusEnd.toEnd _ T) := by
    rw [H.frame_conjugation a q hq T]
    ext x
    rfl
  have hs : ‖(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq T‖ ^ 2 =
      ‖T‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      FrobeniusEnd.inner_eq_trace, FrobeniusEnd.inner_eq_trace, hv, trace_conjugation E U]
  nlinarith [norm_nonneg ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq T), norm_nonneg T]

def frameIsometry :
    letI := H.fiberBundle
    letI := H.vectorBundle
    ∀ (a q : ASDGeometry.Complement G),
      q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet → ASDWeightedGauge.EndFiber E q ≃ₗᵢ[ℝ] ASDWeightedGauge.EndModel := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro a q hq
  exact { toLinearEquiv := ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq).toLinearEquiv
          norm_map' := trivialization_norm E H a q hq }

theorem frameIsometry_full_value :
    letI := H.fiberBundle
    letI := H.vectorBundle
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet),
    (frameIsometry E H a q hq : ASDWeightedGauge.EndFiber E q → ASDWeightedGauge.EndModel) =
      ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq : ASDWeightedGauge.EndFiber E q → ASDWeightedGauge.EndModel) := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro a q hq
  rfl

theorem trivialization_inner :
    letI := H.fiberBundle
    letI := H.vectorBundle
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet) (T S : ASDWeightedGauge.EndFiber E q),
    inner ℝ ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq T)
      ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq S) = inner ℝ T S := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro a q hq T S
  exact (frameIsometry E H a q hq).inner_map_map T S


def chartDomain : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    ASDGeometry.Complement G → Set (Model 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  exact fun a => (extChartAt (𝓡 4) a).target ∩
    (extChartAt (𝓡 4) a).symm ⁻¹' (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet

theorem chartDomain_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    chartDomain E H = fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).target ∩
      (extChartAt (𝓡 4) a).symm ⁻¹' (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  rfl

def localReadout : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ}, ASDGeometry.Metric G → ASDGeometry.Complement G →
      OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel →
      CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p →ₗ[ℝ]
        (Model 4 → EuclideanSpace ℝ (Index 4 r p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g a bF
  exact {
    toFun := fun T z => WithLp.toLp 2 fun k =>
      ⟪(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ
        ((extChartAt (𝓡 4) a).symm z)
        (T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j))), bF k.2⟫_ℝ
    map_add' := by
      intro T S
      ext z k
      change ⟪(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ
        ((extChartAt (𝓡 4) a).symm z)
        (T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j)) +
         S ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j))), bF k.2⟫_ℝ = _
      rw [map_add, inner_add_left]
      rfl
    map_smul' := by
      intro c T
      ext z k
      change ⟪(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ
        ((extChartAt (𝓡 4) a).symm z)
        (c • T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j))), bF k.2⟫_ℝ = _
      rw [map_smul, real_inner_smul_left]
      rfl }

theorem localReadout_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel),
      ⇑(localReadout E H (p := p) g a bF) = fun T z => WithLp.toLp 2 fun k : Index 4 r p =>
        ⟪(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ
          ((extChartAt (𝓡 4) a).symm z)
          (T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j))), bF k.2⟫_ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g a bF
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B95_BOUNDARY:DATA:NOT_PASS"; err.flush

theorem localReadout_smooth : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
    ContDiffOn ℝ ∞ (localReadout E H g a bF T) (chartDomain E H a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g a bF T hT
  classical
  have hexp (z : Model 4) (alpha : Fin p → Fin 4) :
      T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (alpha j)) =
        ∑ beta : Fin p → Fin 4, (∏ j, frameCoeff g a z (alpha j) (beta j)) •
          T ((extChartAt (𝓡 4) a).symm z) (fun j => chartFrame a z (beta j)) := by
    let t := T ((extChartAt (𝓡 4) a).symm z)
    change t.toMultilinearMap (fun j => ∑ i, frameCoeff g a z (alpha j) i •
      chartFrame a z i) = _
    rw [t.toMultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro beta hb
    exact t.toMultilinearMap.map_smul_univ _ _
  apply (contDiffOn_piLp 2).2
  intro idx
  have hs : ContDiffOn ℝ ∞ (fun z : Model 4 =>
      ∑ beta : Fin p → Fin 4, (∏ j, frameCoeff g a z (idx.1 j) (beta j)) *
        ⟪(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
          ⟨(extChartAt (𝓡 4) a).symm z,
            T ((extChartAt (𝓡 4) a).symm z)
              (fun j => chartFrame a z (beta j))⟩).2, bF idx.2⟫_ℝ)
      (chartDomain E H a) := by
    apply ContDiffOn.sum
    intro beta hb
    apply ContDiffOn.mul
    · exact (contDiffOn_prod (t := Finset.univ)
        (f := fun j z => frameCoeff g a z (idx.1 j) (beta j))
        (fun j hj => frameCoeff_entry_smooth g a (idx.1 j) (beta j))).mono (fun _ hz => hz.1)
    · exact (hT a beta).inner ℝ contDiffOn_const
  apply hs.congr
  intro z hz
  symm
  change (∑ beta : Fin p → Fin 4, (∏ j, frameCoeff g a z (idx.1 j) (beta j)) *
      ⟪(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
        ⟨(extChartAt (𝓡 4) a).symm z,
          T ((extChartAt (𝓡 4) a).symm z)
            (fun j => chartFrame a z (beta j))⟩).2, bF idx.2⟫_ℝ) = _
  simp only [localReadout_full_value]
  rw [hexp]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro beta hb
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a) hz.2]

theorem localReadout_restrict_stronglyMeasurable : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
    StronglyMeasurable (fun z : chartDomain E H a => localReadout E H g a bF T z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g a bF T hT
  exact (localReadout_smooth E H g a bF T hT).continuousOn.domRestrict.measurable.stronglyMeasurable

theorem localReadout_norm_sq : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (z : Model 4), z ∈ chartDomain E H a →
    ‖localReadout E H g a bF T z‖ ^ 2 = ∑ alpha : Fin p → Fin 4,
      ‖T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (alpha j))‖ ^ 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g a bF T z hz
  classical
  rw [localReadout_full_value, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro alpha ha
  let q := (extChartAt (𝓡 4) a).symm z
  let x := T q (fun j => nativeFrame g a z (alpha j))
  have hp := bF.sum_sq_norm_inner_left
    ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ q x)
  have hn : ‖(trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ q x‖ = ‖x‖ := by
    rw [← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hz.2]
    exact trivialization_norm E H a q hz.2 x
  simpa only [Real.norm_eq_abs, sq_abs, hn] using hp

theorem localReadout_norm_oldCFC : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (z : Model 4), z ∈ chartDomain E H a →
    ‖localReadout E H g a bF T z‖ =
      ‖originalTensorReadout (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g ((extChartAt (𝓡 4) a).symm z) b
        (T ((extChartAt (𝓡 4) a).symm z))‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r s p g a bF b T z hz
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [localReadout_norm_sq E H g a bF T z hz]
  rw [originalTensorReadout_norm_sq ASDWeightedGauge.EndModel g ((extChartAt (𝓡 4) a).symm z) b
    (physicalONB g a z hz.1)]
  simp only [physicalONB_full_value, physicalFrame,
    PhysicalTangent.physicalTensor_apply, PhysicalTangent.toNative_symm_apply]

run_cmd do let err ← IO.getStderr; err.putStrLn "B95_BOUNDARY:NORMS:NOT_PASS"; err.flush


def U : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    ℕ → Set (ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  exact CountableChartCover.patches (H := Model 4) (F := ASDWeightedGauge.EndModel) (V := ASDWeightedGauge.EndFiber E)

theorem U_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    U E H = CountableChartCover.patches (H := Model 4) (F := ASDWeightedGauge.EndModel) (V := ASDWeightedGauge.EndFiber E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  rfl

theorem cover : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ q, ∃ i, q ∈ U E H i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro q
  exact CountableChartCover.patches_cover q

def localMap : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ}, ASDGeometry.Metric G → OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel →
      ℕ → CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p →ₗ[ℝ]
        (ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF i
  exact {
    toFun := fun T q => match CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel) (V := ASDWeightedGauge.EndFiber E) i with
      | none => 0
      | some a => localReadout E H g a bF T (extChartAt (𝓡 4) a q)
    map_add' := by
      intro T S
      funext q
      cases hc : CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel) (V := ASDWeightedGauge.EndFiber E) i with
      | none => simp
      | some a => exact congrFun ((localReadout E H g a bF).map_add T S) _
    map_smul' := by
      intro c T
      funext q
      cases hc : CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel) (V := ASDWeightedGauge.EndFiber E) i with
      | none => simp
      | some a => exact congrFun ((localReadout E H g a bF).map_smul c T) _ }

theorem localMap_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel),
    (fun i T q => localMap E H (p := p) g bF i T q) =
      fun i T q => match CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel) (V := ASDWeightedGauge.EndFiber E) i with
      | none => 0
      | some a => localReadout E H g a bF T (extChartAt (𝓡 4) a q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF
  rfl

def globalReadout : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ}, ASDGeometry.Metric G → OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel →
      CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p →ₗ[ℝ]
        (ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF
  exact CountableBorelPatch.linearPatch (U E H) (cover E H) (localMap E H g bF)

theorem globalReadout_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel),
    globalReadout E H (p := p) g bF =
      CountableBorelPatch.linearPatch (U E H) (cover E H) (localMap E H g bF) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B95_BOUNDARY:DATA:NOT_PASS"; err.flush

private theorem localMap_measurable : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T → ∀ i,
    CountableBorelPatch.LocalMeasurable (U E H i) (localMap E H g bF i T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r p g bF T hT i
  classical
  cases hc : CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel) (V := ASDWeightedGauge.EndFiber E) i with
  | none =>
    simp [CountableBorelPatch.LocalMeasurable, localMap, hc]
  | some a =>
    have hs : U E H i ⊆ (extChartAt (𝓡 4) a).source := by
      intro q hq
      obtain ⟨b, hb, hsource, _⟩ := CountableChartCover.patches_membership i q hq
      rw [hc] at hb
      cases hb
      simpa only [extChartAt_source] using hsource
    have hdom (q : U E H i) : extChartAt (𝓡 4) a q.1 ∈ chartDomain E H a := by
      obtain ⟨b, hb, hsource, hbase⟩ := CountableChartCover.patches_membership i q.1 q.2
      rw [hc] at hb
      cases hb
      have hsource' : q.1 ∈ (extChartAt (𝓡 4) a).source := by
        simpa only [extChartAt_source] using hsource
      exact ⟨(extChartAt (𝓡 4) a).map_source hsource', by
        simpa only [Set.mem_preimage, (extChartAt (𝓡 4) a).left_inv hsource'] using hbase⟩
    have hcont : Continuous (fun q : U E H i =>
        (⟨extChartAt (𝓡 4) a q.1, hdom q⟩ : chartDomain E H a)) := by
      apply Continuous.subtype_mk
      exact ((continuousOn_extChartAt a).mono hs).domRestrict
    have hm := (localReadout_restrict_stronglyMeasurable E H g a bF T hT).measurable
    simpa [CountableBorelPatch.LocalMeasurable, localMap, hc, Function.comp_def] using
      hm.comp hcont.measurable

theorem globalReadout_stronglyMeasurable : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T → StronglyMeasurable (globalReadout E H g bF T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r p g bF T hT
  change StronglyMeasurable (CountableBorelPatch.patch (U E H) (cover E H)
    (fun i => localMap E H g bF i T))
  apply CountableBorelPatch.patch_stronglyMeasurable
  · intro i
    exact CountableChartCover.patches_measurable i
  · intro i
    exact localMap_measurable E H g bF T hT i

theorem globalReadout_norm_oldCFC : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (q : ASDGeometry.Complement G),
    ‖globalReadout E H g bF T q‖ =
      ‖originalTensorReadout (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q b (T q)‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r s p g bF b T q
  let i := CountableBorelPatch.firstIndex (U E H) (cover E H) q
  have hcell : q ∈ CountableBorelPatch.cell (U E H) i :=
    CountableBorelPatch.firstIndex_mem (U E H) (cover E H) q
  have hp : q ∈ U E H i := CountableBorelPatch.cell_subset (U E H) i hcell
  obtain ⟨a, ha, hs, hb⟩ := CountableChartCover.patches_membership i q hp
  have hs' : q ∈ (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using hs
  have hz : extChartAt (𝓡 4) a q ∈ chartDomain E H a := by
    exact ⟨(extChartAt (𝓡 4) a).map_source hs', by
      simpa only [Set.mem_preimage, (extChartAt (𝓡 4) a).left_inv hs'] using hb⟩
  change ‖CountableBorelPatch.patch (U E H) (cover E H)
    (fun i => localMap E H g bF i T) q‖ = _
  rw [CountableBorelPatch.patch_on_cell (U E H) (cover E H) _ i q hcell]
  simp only [localMap, ha, LinearMap.coe_mk, AddHom.coe_mk]
  rw [localReadout_norm_oldCFC E H g a bF b T _ hz, (extChartAt (𝓡 4) a).left_inv hs']

theorem globalReadout_memLp_of_old : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (μ : Measure (ASDGeometry.Complement G))
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
    MemLp (fun q => originalTensorReadout (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q b (T q)) 2 μ →
    MemLp (globalReadout E H g bF T) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r s p g μ bF b T hT hold
  apply hold.congr_norm (globalReadout_stronglyMeasurable E H g bF T hT).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => (globalReadout_norm_oldCFC E H g bF b T q).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B95_BOUNDARY:PATCH:NOT_PASS"; err.flush

theorem globalReadout_distance_oldCFC : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (q : ASDGeometry.Complement G),
    dist (globalReadout E H g bF T q) (globalReadout E H g bF S q) =
      dist (originalTensorReadout (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q b (T q))
        (originalTensorReadout (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q b (S q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r s p g bF b T S q
  rw [dist_eq_norm, dist_eq_norm]
  have hglobal := congrFun ((globalReadout E H g bF).map_sub T S) q
  simp only [Pi.sub_apply] at hglobal
  rw [← hglobal, ← LinearMap.map_sub]
  exact globalReadout_norm_oldCFC E H g bF b (T - S) q

theorem weightedJet_zero_eq_original : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {s p : ℕ} (g : ASDGeometry.Metric G)
      (A : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g A b (fun _ => 1) T 0 =
      fun q => originalTensorReadout (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q b (T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro s p g A b T
  funext q
  have hjet : CovariantSobolev.jetAt ASDWeightedGauge.EndModel g A T 0 q = fun x => T q x := by
    funext x
    simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self]
  rw [LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDWeightedGauge.EndModel g A b (fun _ => 1) T 0 q (T q) hjet]
  simp only [one_smul, originalTensorReadout_full_value]
  rfl

theorem globalReadout_norm_weightedJet_zero : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G)
      (A : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (q : ASDGeometry.Complement G),
    ‖globalReadout E H g bF T q‖ =
      ‖CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g A b (fun _ => 1) T 0 q‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r s p g A bF b T q
  rw [weightedJet_zero_eq_original E H g A b T]
  exact globalReadout_norm_oldCFC E H g bF b T q

theorem globalReadout_memLp_of_weightedJet_zero : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (μ : Measure (ASDGeometry.Complement G))
      (A : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
    MemLp (CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g A b (fun _ => 1) T 0) 2 μ →
    MemLp (globalReadout E H g bF T) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r s p g μ A bF b T hT hw
  apply globalReadout_memLp_of_old E H g μ bF b T hT
  simpa only [weightedJet_zero_eq_original E H g A b T] using hw

run_cmd do let err ← IO.getStderr; err.putStrLn "B95_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
