import KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped BigOperators Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
namespace KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
universe u
run_cmd do let err ← IO.getStderr; err.putStrLn "B93_BOUNDARY:BEGIN:NOT_PASS"; err.flush

section Evaluation
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E)

include H in
/-- Finite expansion in the native coordinate fields of the actual bundle. -/
private theorem tensorEvaluation_eventually :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (q : ASDGeometry.Complement G)
      (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    ∀ᶠ x in nhds q, T x (fun j => Y j x) =
      (∑ β : Fin p → Fin 4,
        (∏ j : Fin p, (chartVector q (Y j) ((extChartAt (𝓡 4) q) x)) (β j)) •
          T x (fun j => nativeChartCoordinateField (𝓡 4) q
            (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x) : ASDWeightedGauge.EndFiber E x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T q Y
  classical
  have h : ∀ᶠ x in nhds q, ∀ j : Fin p,
      Y j x = ∑ i : Fin 4, (chartVector q (Y j) ((extChartAt (𝓡 4) q) x)) i •
        nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ i) x :=
    Filter.eventually_all.mpr (fun j => nativeFrame_eventually_reconstruct q (Y j))
  filter_upwards [h] with x hx
  have he : (fun j => Y j x) = (fun j => ∑ i : Fin 4,
      (chartVector q (Y j) ((extChartAt (𝓡 4) q) x)) i •
        nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ i) x) :=
    funext hx
  rw [he]
  change (T x).toMultilinearMap (fun j => ∑ i : Fin 4,
      (chartVector q (Y j) ((extChartAt (𝓡 4) q) x)) i •
        nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ i) x) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro β _
  exact (T x).toMultilinearMap.map_smul_univ _ _

/-- The original chart coefficient supplies the native-frame section at its center. -/
private theorem chartComponent_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
    ∀ (q : ASDGeometry.Complement G) (β : Fin p → Fin 4),
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, T x (fun j => nativeChartCoordinateField (𝓡 4) q
        (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)⟩ :
          TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T hT q β
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q
  have hq : q ∈ e.source := mem_extChartAt_source q
  have hz : e q ∈ e.target := e.map_source hq
  have hbase : q ∈ t.baseSet := mem_baseSet_trivializationAt _ _ q
  have heinv : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm (e q) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q (e q) hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz)
  have hbase' : e.symm (e q) ∈ t.baseSet := by simpa only [e.left_inv hq] using hbase
  have hdomain : e.target ∩ e.symm ⁻¹' t.baseSet ∈ nhds (e q) :=
    Filter.inter_mem ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz)
      (heinv.continuousAt (t.open_baseSet.mem_nhds hbase'))
  have hc := (hT q β (e q) ⟨hz, hbase'⟩).contDiffAt hdomain
  have he : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ e q :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 4) q)
  have hf := hc.contMDiffAt.comp q he
  have hlocal : (fun x => (t ⟨x, T x (fun j => nativeChartCoordinateField (𝓡 4) q
      (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)⟩).2) =ᶠ[nhds q]
      (fun x => (t ⟨e.symm (e x), T (e.symm (e x))
        (fun j => chartFrame q (e x) (β j))⟩).2) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hq] with x hx
    have hxe : e x ∈ e.target := e.map_source hx
    have hleft : e.symm (e x) = x := e.left_inv hx
    have hv : (fun j => nativeChartCoordinateField (𝓡 4) q
        (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) (e.symm (e x))) =
        (fun j => chartFrame q (e x) (β j)) := by
      funext j
      exact nativeChartCoordinateField_inverseChart (𝓡 4) q _ hxe
    conv_lhs => rw [← hleft]
    rw [hv]
  rw [Bundle.contMDiffAt_section (IB := 𝓡 4) (E := ASDWeightedGauge.EndFiber E) q]
  exact hf.congr_of_eventuallyEq hlocal
run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:EXPANSION:NOT_PASS"; err.flush

theorem tensorEvaluation_mdiffAt :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
    ∀ (q : ASDGeometry.Complement G)
      (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    (∀ j, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun x => (⟨x, T x (fun j => Y j x)⟩ :
        TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T hT q Y hY
  classical
  let c (β : Fin p → Fin 4) (x : ASDGeometry.Complement G) :=
    ∏ j : Fin p, (chartVector q (Y j) ((extChartAt (𝓡 4) q) x)) (β j)
  let s (β : Fin p → Fin 4) (x : ASDGeometry.Complement G) :=
    T x (fun j => nativeChartCoordinateField (𝓡 4) q
      (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)
  have hc (β : Fin p → Fin 4) : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (c β) q := by
    have heq : c β = ∏ j : Fin p, (fun x =>
        (chartVector q (Y j) ((extChartAt (𝓡 4) q) x)) (β j)) := by
      funext x
      simp only [c, Finset.prod_apply]
    rw [heq]
    exact MDifferentiableAt.prod (t := Finset.univ)
      (fun j _ => chartVector_coeff_mdifferentiableAt q (Y j) (hY j) (β j))
  have hs (β : Fin p → Fin 4) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
        (fun x => (⟨x, s β x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q :=
    (chartComponent_smoothAt E H T hT q β).mdifferentiableAt (by simp)
  have hsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun x => (⟨x, ∑ β : Fin p → Fin 4, c β x • s β x⟩ :
        TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q := by
    apply MDifferentiableAt.sum_section
    intro β _
    exact (hc β).smul_section (hs β)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually E H T q Y] with x hx
  exact congrArg (fun a : ASDWeightedGauge.EndFiber E x =>
    (⟨x, a⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) hx

run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:MDIFF:NOT_PASS"; err.flush

theorem tensorEvaluation_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T →
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
    ∀ (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, T x (fun j => Y j x)⟩ :
        TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T hT U hU Y hY q hq
  classical
  let e := extChartAt (𝓡 4) q
  let c (β : Fin p → Fin 4) (x : ASDGeometry.Complement G) :=
    ∏ j : Fin p, (chartVector q (Y j) (e x)) (β j)
  let s (β : Fin p → Fin 4) (x : ASDGeometry.Complement G) :=
    T x (fun j => nativeChartCoordinateField (𝓡 4) q
      (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)
  have he : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ e q :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 4) q)
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hqu : e.symm (e q) ∈ U := by simpa only [e, extChartAt_to_inv] using hq
  have hc (β : Fin p → Fin 4) : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (c β) q := by
    change ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞
      (fun x => ∏ j : Fin p, (chartVector q (Y j) (e x)) (β j)) q
    apply ContMDiffAt.prod
    intro j hj
    have hv := (EuclideanSpace.proj (𝕜 := ℝ) (β j)).contDiff.contDiffAt.comp _
      (chartVector_smoothAt q (Y j) U hU (hY j) hz hqu)
    exact hv.contMDiffAt.comp q he
  have hs (β : Fin p → Fin 4) :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
        (fun x => (⟨x, s β x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q :=
    chartComponent_smoothAt E H T hT q β
  have hsum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, ∑ β : Fin p → Fin 4, c β x • s β x⟩ :
        TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q := by
    apply ContMDiffAt.sum_section
    intro β _
    exact (hc β).smul_section (hs β)
  apply ContMDiffAt.contMDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually E H T q Y] with x hx
  exact congrArg (fun a : ASDWeightedGauge.EndFiber E x =>
    (⟨x, a⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) hx

run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:ON:NOT_PASS"; err.flush

theorem originalSmoothTensor_iff_local_evaluations :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T ↔
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
    ∀ (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, T x (fun j => Y j x)⟩ :
        TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T
  constructor
  · intro hT U hU Y hY
    exact tensorEvaluation_contMDiffOn E H T hT U hU Y hY
  · intro h a β z hz
    let e := extChartAt (𝓡 4) a
    let t := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
    let U := e.source ∩ t.baseSet
    let Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G) := fun j =>
      nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ (β j))
    have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓡 4) a).inter t.open_baseSet
    have hY : ∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := by
      intro j x hx
      exact (coordinateField_smoothAt a _ hx.1).contMDiffWithinAt
    have hs := h U hU Y hY
    have hcoord := (t.contMDiffOn_section_iff hU (fun x hx => hx.2)).mp hs
    have hx : e.symm z ∈ U := ⟨e.map_target hz.1, hz.2⟩
    have hat := (hcoord _ hx).contMDiffAt (hU.mem_nhds hx)
    have he := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz.1).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz.1)
    have hc := (hat.comp z he).contDiffAt
    apply (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz.1] with w hw
    symm
    change (t ⟨e.symm w, T (e.symm w) (fun j => Y j (e.symm w))⟩).2 =
      (t ⟨e.symm w, T (e.symm w) (fun j => chartFrame a w (β j))⟩).2
    have hv : (fun j => Y j (e.symm w)) = (fun j => chartFrame a w (β j)) := by
      funext j
      exact nativeChartCoordinateField_inverseChart (𝓡 4) a _ hw
    rw [hv]

run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:IFF:NOT_PASS"; err.flush


end Evaluation

section Actual
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E)

/-- Finite interpolation of the literal original first covariant step. -/
def endFirstTensor :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (q : ASDGeometry.Complement G),
      ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) => TangentSpace (𝓡 4) q)
        (ASDWeightedGauge.EndFiber E q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT q
  exact FiniteTensoriality.pointTensor q
    (fun X => CovariantSobolev.covariantStep ASDWeightedGauge.EndModel g D p
      (fun Y x => T x (fun j => Y j x)) X q)

theorem endFirstTensor_data_full_value :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (q : ASDGeometry.Complement G),
      endFirstTensor E H g D T hT q = FiniteTensoriality.pointTensor q
        (fun X => CovariantSobolev.covariantStep ASDWeightedGauge.EndModel g D p
          (fun Y x => T x (fun j => Y j x)) X q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT q
  rfl

theorem covariantStep_separately_tensorial :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (q : ASDGeometry.Complement G),
      FiniteTensoriality.SeparatelyTensorial q
        (fun X => CovariantSobolev.covariantStep ASDWeightedGauge.EndModel g D p
          (fun Y x => T x (fun j => Y j x)) X q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT q
  exact AdjointFirstCovariantTensor.generic_covariantStep_separately_tensorial ASDWeightedGauge.EndModel
    (tensorEvaluation_mdiffAt E H) g D T hT q

-- Conditional helpers; the actual tensoriality supplier is declared above.
theorem endFirstTensor_full_value_of_tensorial :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (q : ASDGeometry.Complement G),
      FiniteTensoriality.SeparatelyTensorial q
        (fun X => CovariantSobolev.covariantStep ASDWeightedGauge.EndModel g D p
          (fun Y x => T x (fun j => Y j x)) X q) →
      ⇑(endFirstTensor E H g D T hT q) =
        fun v => CovariantSobolev.jetAt ASDWeightedGauge.EndModel g D T 1 q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT q hSep
  exact FiniteTensoriality.pointTensor_full_value q _ hSep

theorem covariantStep_eq_endFirstTensor_of_tensorial :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (q : ASDGeometry.Complement G),
      FiniteTensoriality.SeparatelyTensorial q
        (fun X => CovariantSobolev.covariantStep ASDWeightedGauge.EndModel g D p
          (fun Y x => T x (fun j => Y j x)) X q) →
      ∀ (X : Fin (p + 1) → CovariantSobolev.VectorField
        (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
      CovariantSobolev.covariantStep ASDWeightedGauge.EndModel g D p
        (fun Y x => T x (fun j => Y j x)) X q =
        endFirstTensor E H g D T hT q (fun i => X i q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT q hSep X hX
  exact (FiniteTensoriality.pointTensor_apply q _ hSep X hX).symm

theorem endFirstTensor_full_value :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (q : ASDGeometry.Complement G),
      ⇑(endFirstTensor E H g D T hT q) =
        fun v => CovariantSobolev.jetAt ASDWeightedGauge.EndModel g D T 1 q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT q
  exact endFirstTensor_full_value_of_tensorial E H g D T hT q
    (covariantStep_separately_tensorial E H g D T hT q)

theorem covariantStep_eq_endFirstTensor :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (q : ASDGeometry.Complement G),
      ∀ (X : Fin (p + 1) → CovariantSobolev.VectorField
        (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
      CovariantSobolev.covariantStep ASDWeightedGauge.EndModel g D p
        (fun Y x => T x (fun j => Y j x)) X q =
        endFirstTensor E H g D T hT q (fun i => X i q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT q X hX
  exact covariantStep_eq_endFirstTensor_of_tensorial E H g D T hT q
    (covariantStep_separately_tensorial E H g D T hT q) X hX

end Actual

theorem covariantStep_contMDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U → ContMDiffCovariantDerivativeOn (F := ASDWeightedGauge.EndModel) ∞ D.toFun U → ∀ (X : Fin (p + 1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)), (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) → ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞ (fun x => (⟨x, CovariantSobolev.covariantStep ASDWeightedGauge.EndModel g D p (fun Y y => T y (fun j => Y j y)) X x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) U := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT U hU hD X hX
  classical
  let tail : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) := fun i => X i.succ
  let σ : (x : ASDGeometry.Complement G) → ASDWeightedGauge.EndFiber E x := fun x => T x (fun j => tail j x)
  have hσ := tensorEvaluation_contMDiffOn E H T hT U hU tail (fun j => hX j.succ)
  have hcov := hD.contMDiff (σ := σ) (by simpa using hσ)
  have happ := hcov.clm_bundle_apply (hX 0)
  have hcor (i : Fin p) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, T x (fun j => Function.update tail i
        (leviCivitaFormula g (tail i) (X 0)) j x)⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) U := by
    apply tensorEvaluation_contMDiffOn E H T hT U hU
    intro j
    by_cases hji : j = i
    · subst j
      simpa using leviCivitaFormula_contMDiffOn g U hU (X 0) (tail i) (hX 0) (hX i.succ)
    · simpa [Function.update, hji] using hX j.succ
  have hsum : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, ∑ i : Fin p, T x (fun j => Function.update tail i
        (leviCivitaFormula g (tail i) (X 0)) j x)⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) U := by
    apply ContMDiffOn.sum_section
    intro i hi
    exact hcor i
  simpa only [CovariantSobolev.covariantStep, tail, σ, Pi.sub_apply] using happ.sub_section hsum


theorem endFirstTensor_smooth :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), (∀ (U : Set (ASDGeometry.Complement G)), IsOpen U → ContMDiffCovariantDerivativeOn (F := ASDWeightedGauge.EndModel) ∞ D.toFun U) → CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (fun q => endFirstTensor E H g D T hT q) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g D p T hT hD
  apply (originalSmoothTensor_iff_local_evaluations E H
    (fun q => endFirstTensor E H g D T hT q)).2
  intro U hU X hX
  have hs := covariantStep_contMDiffOn E H g D T hT U hU (hD U hU) X hX
  apply hs.congr
  intro q hq
  have hXq : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    intro i
    exact ((hX i q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  exact congrArg (fun v : ASDWeightedGauge.EndFiber E q =>
    (⟨q, v⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)))
    (covariantStep_eq_endFirstTensor E H g D T hT q X hXq).symm


section LocalRegularity
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Global regularity of the same actual connection supplies its local predicate. -/
theorem covariantDerivative_contMDiffOn_of_global
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (D : CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := ASDWeightedGauge.EndModel) ∞ D.toFun U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro D hD U hU
  refine ⟨?_⟩
  intro σ hσ
  intro q hq
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ∀ x : ASDGeometry.Complement G, ASDWeightedGauge.EndFiber E x := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDWeightedGauge.EndModel)
        (E := ASDWeightedGauge.EndFiber E) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  have hτon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) (∞ + 1)
      (fun x => (⟨x, τ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) Set.univ := by
    simpa using hτ.contMDiffOn
  have hDτ := hD.contMDiff.contMDiff hτon
  have hDτq := (hDτ q (Set.mem_univ q)).contMDiffAt (Filter.univ_mem)
  obtain ⟨V, hVsub, hVo, hqV⟩ := mem_nhds_iff.mp χ.eventuallyEq_one
  have hVe : ∀ y ∈ V, χ y = 1 := by
    intro y hy
    exact hVsub hy
  have hVU : V ⊆ U := by
    intro y hy
    apply hχU
    apply subset_closure
    simp [Function.mem_support, hVe y hy]
  have heq : ∀ᶠ y in 𝓝 q, D σ y = D τ y := by
    filter_upwards [hVo.mem_nhds hqV] with y hy
    apply D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hσ y (hVU hy)).contMDiffAt (hU.mem_nhds (hVU hy))).mdifferentiableAt (by simp))
      (hτ.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem
    filter_upwards [hVo.mem_nhds hy] with z hz
    simp [τ, hVe z hz]
  apply ContMDiffAt.contMDiffWithinAt
  apply hDτq.congr_of_eventuallyEq
  filter_upwards [heq] with y hy
  simp only [hy]

run_cmd Lean.logInfo "ADJOINT_LOCAL:GLOBAL_TO_LOCAL_NOT_PASS"

/-- The actual adjoint connection provides the local predicate with its own value. -/
theorem nativeEndConnection_contMDiffOn
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A),
      ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := ASDWeightedGauge.EndModel) ∞ D.val.toFun U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro A D U hU
  exact covariantDerivative_contMDiffOn_of_global E H D.val D.property.1 U hU


end LocalRegularity

private def smoothJetData :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), ∀ k : ℕ,
      {S : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
        (CovariantSobolev.tensorRank p k) // CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel S} := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT k
  induction k with
  | zero => exact ⟨T, hT⟩
  | succ k prev =>
    exact ⟨fun q => endFirstTensor E H g D.val prev.1 prev.2 q,
      endFirstTensor_smooth E H g D.val prev.1 prev.2
        (nativeEndConnection_contMDiffOn E H A D)⟩

def smoothEndJetTensor :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), ∀ k : ℕ, CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
      (CovariantSobolev.tensorRank p k) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT k
  exact (smoothJetData E H g A D T hT k).1

theorem smoothEndJetTensor_data_full_function :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), (fun k : ℕ => smoothEndJetTensor E H g A D T hT k) =
      (fun k : ℕ => (smoothJetData E H g A D T hT k).1) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT
  rfl

theorem smoothEndJetTensor_zero :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), smoothEndJetTensor E H g A D T hT 0 = T := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:smoothEndJetTensor_zero:NOT_PASS"; err.flush

theorem smoothEndJetTensor_smooth :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), ∀ (k : ℕ), CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (smoothEndJetTensor E H g A D T hT k) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT k
  exact (smoothJetData E H g A D T hT k).2

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:smoothEndJetTensor_smooth:NOT_PASS"; err.flush

theorem smoothEndJetTensor_succ :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), ∀ (k : ℕ), smoothEndJetTensor E H g A D T hT (k + 1) = fun q => endFirstTensor E H g D.val (smoothEndJetTensor E H g A D T hT k) (smoothEndJetTensor_smooth E H g A D T hT k) q := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT k
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:smoothEndJetTensor_succ:NOT_PASS"; err.flush

theorem iteratedCovariantJet_eq_smoothEndJetTensor_on :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), ∀ (k : ℕ) (U : Set (ASDGeometry.Complement G)), IsOpen U → ∀ (X : Fin (CovariantSobolev.tensorRank p k) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)), (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) → ∀ (q : ASDGeometry.Complement G), q ∈ U → CovariantSobolev.iteratedCovariantJet ASDWeightedGauge.EndModel g D.val T k X q = smoothEndJetTensor E H g A D T hT k q (fun i => X i q) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT k U hU X hX q hq
  induction k generalizing U q with
  | zero => rfl
  | succ k ih =>
    change Fin (tensorRank p k + 1) → VectorField (n := 4) (M := ASDGeometry.Complement G) at X
    let Y : Fin (tensorRank p k) → VectorField (n := 4) (M := ASDGeometry.Complement G) := fun i => X i.succ
    let S := smoothEndJetTensor E H g A D T hT k
    have hY : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := fun i => hX i.succ
    have heval := tensorEvaluation_contMDiffOn E H S
      (smoothEndJetTensor_smooth E H g A D T hT k) U hU Y hY
    have heq : ∀ x ∈ U, iteratedCovariantJet ASDWeightedGauge.EndModel g D.val T k Y x = S x (fun i => Y i x) := by
      intro x hx
      exact ih U hU Y hY x hx
    have hsection : ∀ᶠ x in 𝓝 q, iteratedCovariantJet ASDWeightedGauge.EndModel g D.val T k Y x = S x (fun i => Y i x) := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact heq x hx
    have htotal : (fun x => (⟨x, iteratedCovariantJet ASDWeightedGauge.EndModel g D.val T k Y x⟩ :
        TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) =ᶠ[𝓝 q]
        (fun x => (⟨x, S x (fun i => Y i x)⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) := by
      filter_upwards [hsection] with x hx
      rw [hx]
    have hnew := (heval q hq).contMDiffAt (hU.mem_nhds hq)
    have hold := hnew.congr_of_eventuallyEq htotal
    have hcov := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hold.mdifferentiableAt (by simp)) (hnew.mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set (ASDGeometry.Complement G)) ∈ 𝓝 q) hsection
    have hupdate (i : Fin (tensorRank p k)) :
        ∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, Function.update Y i (leviCivitaFormula g (Y i) (X 0)) j x⟩ :
            TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := by
      intro j
      by_cases h : j = i
      · subst j
        simpa using leviCivitaFormula_contMDiffOn g U hU (X 0) (Y i) (hX (show Fin (tensorRank p k + 1) from 0)) (hY i)
      · simpa [Function.update, h] using hY j
    have hcorr (i : Fin (tensorRank p k)) :
        iteratedCovariantJet ASDWeightedGauge.EndModel g D.val T k (Function.update Y i (leviCivitaFormula g (Y i) (X 0))) q =
          S q (fun j => Function.update Y i (leviCivitaFormula g (Y i) (X 0)) j q) :=
      ih U hU _ (hupdate i) q hq
    have hstep : covariantStep ASDWeightedGauge.EndModel g D.val (tensorRank p k) (iteratedCovariantJet ASDWeightedGauge.EndModel g D.val T k) X q =
        covariantStep ASDWeightedGauge.EndModel g D.val (tensorRank p k) (fun Z x => S x (fun i => Z i x)) X q := by
      simp only [covariantStep]
      change D.val (iteratedCovariantJet ASDWeightedGauge.EndModel g D.val T k Y) q (X 0 q) - _ =
        D.val (fun x => S x (fun i => Y i x)) q (X 0 q) - _
      rw [hcov]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact hcorr i
    change covariantStep ASDWeightedGauge.EndModel g D.val (tensorRank p k) (iteratedCovariantJet ASDWeightedGauge.EndModel g D.val T k) X q = _
    rw [hstep, smoothEndJetTensor_succ]
    exact covariantStep_eq_endFirstTensor E H g D.val S
      (smoothEndJetTensor_smooth E H g A D T hT k) q X
      (fun i => ((hX i q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:iteratedCovariantJet_eq_smoothEndJetTensor_on:NOT_PASS"; err.flush

theorem smoothEndJetTensor_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T), ∀ (k : ℕ) (q : ASDGeometry.Complement G), ⇑(smoothEndJetTensor E H g A D T hT k q) = fun v => CovariantSobolev.jetAt ASDWeightedGauge.EndModel g D.val T k q v := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT k q
  funext v
  have hex (i : Fin (tensorRank p k)) :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) (Model 4) (v i)
  choose s hs hsmooth using hex
  have hsall : (⋂ i, s i) ∈ 𝓝 q := Filter.iInter_mem.mpr hs
  obtain ⟨U, hUsub, hU, hq⟩ := mem_nhds_iff.mp hsall
  have hX : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, FiberBundle.extend (Model 4) (v i) x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := by
    intro i
    exact (hsmooth i).mono (fun x hx => (Set.mem_iInter.mp (hUsub hx)) i)
  have h := iteratedCovariantJet_eq_smoothEndJetTensor_on E H g A D T hT k U hU
    (fun i => FiberBundle.extend (Model 4) (v i)) hX q hq
  simpa [jetAt, FiberBundle.extend_apply_self] using h.symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:smoothEndJetTensor_full_value:NOT_PASS"; err.flush


run_cmd do let err ← IO.getStderr; err.putStrLn "B93_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
