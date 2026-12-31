import KnotHolonomy.FullContracts20261013.ASDDomains
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped BigOperators Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth

run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

include J in
/-- Finite expansion in the native coordinate fields of the actual bundle. -/
private theorem tensorEvaluation_eventually :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (q : ASDGeometry.Complement G)
      (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    ∀ᶠ x in nhds q, T x (fun j => Y j x) =
      (∑ β : Fin p → Fin 4,
        (∏ j : Fin p, (chartVector q (Y j) ((extChartAt (𝓡 4) q) x)) (β j)) •
          T x (fun j => nativeChartCoordinateField (𝓡 4) q
            (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x) : ASDAdjoint.Fiber E x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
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
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (q : ASDGeometry.Complement G) (β : Fin p → Fin 4),
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, T x (fun j => nativeChartCoordinateField (𝓡 4) q
        (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T hT q β
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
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
  rw [Bundle.contMDiffAt_section (IB := 𝓡 4) (E := ASDAdjoint.Fiber E) q]
  exact hf.congr_of_eventuallyEq hlocal
run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:EXPANSION:NOT_PASS"; err.flush

theorem tensorEvaluation_mdiffAt :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (q : ASDGeometry.Complement G)
      (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    (∀ j, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, T x (fun j => Y j x)⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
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
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        (fun x => (⟨x, s β x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
    (chartComponent_smoothAt E J T hT q β).mdifferentiableAt (by simp)
  have hsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, ∑ β : Fin p → Fin 4, c β x • s β x⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
    apply MDifferentiableAt.sum_section
    intro β _
    exact (hc β).smul_section (hs β)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually E J T q Y] with x hx
  exact congrArg (fun a : ASDAdjoint.Fiber E x =>
    (⟨x, a⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) hx

run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:MDIFF:NOT_PASS"; err.flush

theorem tensorEvaluation_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
    ∀ (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, T x (fun j => Y j x)⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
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
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, s β x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
    chartComponent_smoothAt E J T hT q β
  have hsum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, ∑ β : Fin p → Fin 4, c β x • s β x⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
    apply ContMDiffAt.sum_section
    intro β _
    exact (hc β).smul_section (hs β)
  apply ContMDiffAt.contMDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually E J T q Y] with x hx
  exact congrArg (fun a : ASDAdjoint.Fiber E x =>
    (⟨x, a⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) hx

run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:ON:NOT_PASS"; err.flush

theorem originalSmoothTensor_iff_local_evaluations :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ↔
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
    ∀ (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, T x (fun j => Y j x)⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T
  constructor
  · intro hT U hU Y hY
    exact tensorEvaluation_contMDiffOn E J T hT U hU Y hY
  · intro h a β z hz
    let e := extChartAt (𝓡 4) a
    let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B30_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation

