import KnotHolonomy.ProofExecution20261113.LocalMetricFrame
import KnotHolonomy.ProofExecution20261113.AdjointConnectionCoordinates
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Matrix InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113
run_cmd do let err ← IO.getStderr; err.putStrLn "B42:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointTensorLocalOperator
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def tensorComponent (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) {p : ℕ},
      CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p →
        (Fin p → Fin 4) → ASDAdjoint.Section E := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact fun g a p T β q => T q (fun j => LocalMetricFrame.frameField g a (β j) q)

def principalMatrix (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ASDGeometry.Metric G → ASDGeometry.Complement G → (r p : ℕ) →
      Fin 4 → Model 4 → Matrix (TensorHSReadout.Index 4 r (p + 1)) (TensorHSReadout.Index 4 r p) ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a r p j z γ δ
  classical
  exact if δ = (Fin.tail γ.1, γ.2) then ChartSmoothMetricFrame.frameCoeff g a z (γ.1 0) j else 0

def zeroOrderMatrix (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ}, ASDGeometry.Metric G → (A : E.NativeConnection) →
      ASDAdjoint.NativeAdjointConnection E J A → ASDGeometry.Complement G →
      OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel → (p : ℕ) →
      Model 4 → Matrix (TensorHSReadout.Index 4 r (p + 1)) (TensorHSReadout.Index 4 r p) ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p z γ δ
  classical
  exact (∑ c : Fin r, AdjointConnectionCoordinates.connectionCoefficient E J A D a bF γ.2 c
    ((extChartAt (𝓡 4) a).symm z)
    (LocalMetricFrame.frameField g a (γ.1 0) ((extChartAt (𝓡 4) a).symm z)) *
    (if δ = (Fin.tail γ.1, c) then (1 : ℝ) else 0)) -
    ∑ j : Fin p, ∑ l : Fin 4, LocalMetricFrame.correctionCoefficient g a (γ.1 0)
      ((Fin.tail γ.1) j) l ((extChartAt (𝓡 4) a).symm z) *
      (if δ = (Function.update (Fin.tail γ.1) j l, γ.2) then (1 : ℝ) else 0)

def tensorOperator (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ}, ASDGeometry.Metric G → (A : E.NativeConnection) →
      ASDAdjoint.NativeAdjointConnection E J A → ASDGeometry.Complement G →
      OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel → (p : ℕ) →
      (Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) →
      Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p + 1)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p f z
  exact (∑ j : Fin 4, WithLp.toLp 2 ((principalMatrix G g a r p j z).mulVec
    (WithLp.ofLp (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ j))))) +
    WithLp.toLp 2 ((zeroOrderMatrix E J g A D a bF p z).mulVec (WithLp.ofLp (f z)))
run_cmd do let err ← IO.getStderr; err.putStrLn "B42:COMPONENT:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B42:MATRICES:NOT_PASS"; err.flush

-- Scalar chart chain: the hypotheses are supplied by the actual smooth
-- tensor component on the open intersection, not assumed by the public result.
private theorem scalarCoordinate_chain :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (f : ASDGeometry.Complement G → ℝ)
    (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ) f ((extChartAt (𝓡 4) a).symm z) →
    ∀ (v : Model 4),
    mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) a).symm z)
      (nativeChartCoordinateField (𝓡 4) a v ((extChartAt (𝓡 4) a).symm z)) =
      fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a f z hz hf v
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) a v hz]
  have hinv : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm z := by
    exact ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hf hinv
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at h
  have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply v
  simp only [ContinuousLinearMap.comp_apply] at h
  change fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = _ at h
  rw [hv] at h
  exact h.symm

theorem chartDomain_isOpen :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (a : ASDGeometry.Complement G), IsOpen (AdjointTensorChartReadout.chartDomain E J a) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro a
  rw [AdjointTensorChartReadout.chartDomain_full_value]
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) a)
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet
run_cmd do let err ← IO.getStderr; err.putStrLn "B42:DOMAIN:NOT_PASS"; err.flush

theorem tensorComponent_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p), tensorComponent E J g a T = (fun (β : Fin p → Fin 4) (q : ASDGeometry.Complement G) => T q (fun j => LocalMetricFrame.frameField g a (β j) q)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g a p T
  rfl

theorem tensorComponent_contMDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → ∀ (β : Fin p → Fin 4), ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞ (fun q => (⟨q, tensorComponent E J g a T β q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (extChartAt (𝓡 4) a).source := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g a p T hT β
  exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT _
    (isOpen_extChartAt_source (I := 𝓡 4) a)
    (fun j => LocalMetricFrame.frameField g a (β j))
    (fun j => LocalMetricFrame.frameField_contMDiffOn g a (β j))

theorem principalMatrix_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (r p : ℕ), principalMatrix G g a r p = (fun (j : Fin 4) (z : Model 4) (γ : TensorHSReadout.Index 4 r (p + 1)) (δ : TensorHSReadout.Index 4 r p) => if δ = ((Fin.tail γ.1), γ.2) then ChartSmoothMetricFrame.frameCoeff g a z (γ.1 0) j else 0) := by
  intro K d G
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a r p
  rfl

theorem zeroOrderMatrix_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), zeroOrderMatrix E J g A D a bF p = (fun (z : Model 4) (γ : TensorHSReadout.Index 4 r (p + 1)) (δ : TensorHSReadout.Index 4 r p) => (∑ c : Fin r, AdjointConnectionCoordinates.connectionCoefficient E J A D a bF γ.2 c ((extChartAt (𝓡 4) a).symm z) (LocalMetricFrame.frameField g a (γ.1 0) ((extChartAt (𝓡 4) a).symm z)) * (if δ = ((Fin.tail γ.1), c) then (1 : ℝ) else 0)) - ∑ j : Fin p, ∑ l : Fin 4, LocalMetricFrame.correctionCoefficient g a (γ.1 0) ((Fin.tail γ.1) j) l ((extChartAt (𝓡 4) a).symm z) * (if δ = (Function.update (Fin.tail γ.1) j l, γ.2) then (1 : ℝ) else 0)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p
  rfl

theorem tensorOperator_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), tensorOperator E J g A D a bF p = (fun (f : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) (z : Model 4) => (∑ j : Fin 4, WithLp.toLp 2 ((principalMatrix G g a r p j z).mulVec (WithLp.ofLp (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ j))))) + WithLp.toLp 2 ((zeroOrderMatrix E J g A D a bF p z).mulVec (WithLp.ofLp (f z)))) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p
  rfl

theorem principalMatrix_contDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (r p : ℕ) (j : Fin 4) (γ : TensorHSReadout.Index 4 r (p + 1)) (δ : TensorHSReadout.Index 4 r p), ContDiffOn ℝ ∞ (fun z => principalMatrix G g a r p j z γ δ) (AdjointTensorChartReadout.chartDomain E J a) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g a r p j γ δ
  classical
  by_cases h : δ = (Fin.tail γ.1, γ.2)
  · simpa only [principalMatrix_full_value, h, if_true] using
      (ChartSmoothMetricFrame.frameCoeff_entry_smooth g a (γ.1 0) j).mono
        (fun z hz => hz.1)
  · simpa only [principalMatrix_full_value, h, if_false] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model 4 => (0 : ℝ))
        (AdjointTensorChartReadout.chartDomain E J a))

theorem localReadout_eq_sectionComponent :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (z : Model 4), z ∈ (AdjointTensorChartReadout.chartDomain E J a) → ∀ (β : Fin p → Fin 4) (b : Fin r), AdjointTensorChartReadout.localReadout E J g a bF T z (β, b) = AdjointConnectionCoordinates.sectionComponent E J a bF (tensorComponent E J g a T β) b ((extChartAt (𝓡 4) a).symm z) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r p g a bF T z hz β b
  have hz' : z ∈ (extChartAt (𝓡 4) a).target := hz.1
  rw [AdjointConnectionCoordinates.sectionComponent_eq_inner E J a bF _ hz.2]
  simp only [AdjointTensorChartReadout.localReadout_full_value, tensorComponent_full_value]
  congr 2
  apply congrArg (T ((extChartAt (𝓡 4) a).symm z))
  funext j
  exact (LocalMetricFrame.frameField_inverseChart g a z hz' (β j)).symm

theorem zeroOrderMatrix_contDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), ∀ (γ : TensorHSReadout.Index 4 r (p + 1)) (δ : TensorHSReadout.Index 4 r p), ContDiffOn ℝ ∞ (fun z => zeroOrderMatrix E J g A D a bF p z γ δ) (AdjointTensorChartReadout.chartDomain E J a) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p γ δ
  classical
  let U := (extChartAt (𝓡 4) a).source ∩
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓡 4) a).inter
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet
  have hfield : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q, LocalMetricFrame.frameField g a (γ.1 0) q⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U :=
    (LocalMetricFrame.frameField_contMDiffOn g a (γ.1 0)).mono inter_subset_left
  have hcoeff (c : Fin r) : ContDiffOn ℝ ∞
      (fun z : Model 4 => AdjointConnectionCoordinates.connectionCoefficient E J A D a bF γ.2 c
        ((extChartAt (𝓡 4) a).symm z)
        (LocalMetricFrame.frameField g a (γ.1 0) ((extChartAt (𝓡 4) a).symm z)))
      (AdjointTensorChartReadout.chartDomain E J a) := by
    apply ContMDiffOn.contDiffOn
    exact (AdjointConnectionCoordinates.connectionCoefficient_contMDiffOn E J a bF A D U hU
      inter_subset_right (LocalMetricFrame.frameField g a (γ.1 0)) hfield γ.2 c).comp
      ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).mono (fun z hz => hz.1))
      (fun z hz => ⟨(extChartAt (𝓡 4) a).map_target hz.1, hz.2⟩)
  simp only [zeroOrderMatrix_full_value]
  apply ContDiffOn.sub
  · apply ContDiffOn.sum
    intro c hc
    exact (hcoeff c).mul contDiffOn_const
  · apply ContDiffOn.sum
    intro j hj
    apply ContDiffOn.sum
    intro l hl
    exact ((LocalMetricFrame.correctionCoefficient_chart_contDiffOn g a (γ.1 0)
      ((Fin.tail γ.1) j) l).mono (fun z hz => hz.1)).mul contDiffOn_const

private theorem actual_component_directional :
    ∀ (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain E J a →
    ∀ (β : Fin p → Fin 4) (b : Fin r) (v : Model 4),
    mvfderiv (𝓡 4) (AdjointConnectionCoordinates.sectionComponent E J a bF
      (tensorComponent E J g a T β) b) ((extChartAt (𝓡 4) a).symm z)
      (nativeChartCoordinateField (𝓡 4) a v ((extChartAt (𝓡 4) a).symm z)) =
    (fderiv ℝ (AdjointTensorChartReadout.localReadout E J g a bF T) z v) (β, b) := by
  intro E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r p g a bF T hT z hz β b v
  let q := (extChartAt (𝓡 4) a).symm z
  let σ := tensorComponent E J g a T β
  let f := AdjointConnectionCoordinates.sectionComponent E J a bF σ b
  let F := AdjointTensorChartReadout.localReadout E J g a bF T
  let U := (extChartAt (𝓡 4) a).source ∩
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓡 4) a).inter
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet
  have hq : q ∈ U := ⟨(extChartAt (𝓡 4) a).map_target hz.1, hz.2⟩
  have hσ := (tensorComponent_contMDiffOn E J g a T hT β).mono
    (show U ⊆ (extChartAt (𝓡 4) a).source from inter_subset_left)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f q := by
    exact ((AdjointConnectionCoordinates.sectionComponent_contMDiffOn E J a bF U hU
      inter_subset_right σ hσ b q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  have hopen := chartDomain_isOpen E J a
  have hF : DifferentiableAt ℝ F z := by
    exact ((AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT z hz).contDiffAt
      (hopen.mem_nhds hz)).differentiableAt (by simp)
  have heq : (fun x => f ((extChartAt (𝓡 4) a).symm x)) =ᶠ[𝓝 z]
      (fun x => F x (β, b)) := by
    filter_upwards [hopen.mem_nhds hz] with x hx
    exact (localReadout_eq_sectionComponent E J g a bF T x hx β b).symm
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) (β, b)).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  rw [scalarCoordinate_chain a f z hz.1 hf v]
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun x => f ((extChartAt (𝓡 4) a).symm x)) z v = _
  rw [hd]
  have hp := congrArg (fun L => L v) hproj
  change fderiv ℝ (fun x => F x (β, b)) z v = (fderiv ℝ F z v) (β, b) at hp
  exact hp



private theorem sparse_column {ι : Type*} [Fintype ι] [DecidableEq ι]
    (target : ι) (c : ℝ) (v : ι → ℝ) :
    (∑ δ : ι, (if δ = target then c else 0) * v δ) = c * v target := by
  rw [Finset.sum_eq_single target]
  · simp only [ite_true]
  · intro δ hδ hne
    simp only [hne, ite_false, zero_mul]
  · intro ht
    exact (ht (Finset.mem_univ target)).elim

private theorem sparse_column_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (target : ι) (c : ℝ) (v : ι → ℝ) :
    (∑ δ : ι, (c * (if δ = target then (1 : ℝ) else 0)) * v δ) = c * v target := by
  rw [Finset.sum_eq_single target]
  · simp only [ite_true, mul_one]
  · intro δ hδ hne
    simp only [hne, ite_false, mul_zero, zero_mul]
  · intro ht
    exact (ht (Finset.mem_univ target)).elim


private theorem frame_connection_coordinate :
    ∀ (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain E J a →
      ∀ (i : Fin 4) (β : Fin p → Fin 4) (b : Fin r),
      AdjointConnectionCoordinates.sectionComponent E J a bF
        (fun q => D.val (tensorComponent E J g a T β) q (LocalMetricFrame.frameField g a i q)) b
        ((extChartAt (𝓡 4) a).symm z) =
      (∑ j : Fin 4, ChartSmoothMetricFrame.frameCoeff g a z i j *
        (fderiv ℝ (AdjointTensorChartReadout.localReadout E J g a bF T) z
          (EuclideanSpace.basisFun (Fin 4) ℝ j)) (β, b)) +
      ∑ c : Fin r, AdjointConnectionCoordinates.connectionCoefficient E J A D a bF b c
        ((extChartAt (𝓡 4) a).symm z)
        (LocalMetricFrame.frameField g a i ((extChartAt (𝓡 4) a).symm z)) *
        AdjointTensorChartReadout.localReadout E J g a bF T z (β, c) := by
  intro E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r p g A D a bF T hT z hz i β b
  let q := (extChartAt (𝓡 4) a).symm z
  let σ := tensorComponent E J g a T β
  have hq : q ∈ (extChartAt (𝓡 4) a).source := (extChartAt (𝓡 4) a).map_target hz.1
  have hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, σ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
    ((tensorComponent_contMDiffOn E J g a T hT β q hq).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hc := AdjointConnectionCoordinates.connection_coordinate_formula E J a bF A D q hz.2 σ hσ
    (LocalMetricFrame.frameField g a i q) b
  change AdjointConnectionCoordinates.sectionComponent E J a bF
    (fun x => D.val σ x (LocalMetricFrame.frameField g a i x)) b q = _ at hc
  have hd : mvfderiv (𝓡 4) (AdjointConnectionCoordinates.sectionComponent E J a bF σ b) q
      (LocalMetricFrame.frameField g a i q) =
      ∑ j : Fin 4, ChartSmoothMetricFrame.frameCoeff g a z i j *
        (fderiv ℝ (AdjointTensorChartReadout.localReadout E J g a bF T) z
          (EuclideanSpace.basisFun (Fin 4) ℝ j)) (β, b) := by
    rw [LocalMetricFrame.frameField_full_value]
    simp only [q, (extChartAt (𝓡 4) a).right_inv hz.1, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [actual_component_directional E J g a bF T hT z hz β b
      (EuclideanSpace.basisFun (Fin 4) ℝ j)]
  rw [hd] at hc
  have hr (c : Fin r) : AdjointConnectionCoordinates.sectionComponent E J a bF σ c q =
      AdjointTensorChartReadout.localReadout E J g a bF T z (β, c) :=
    (localReadout_eq_sectionComponent E J g a bF T z hz β c).symm
  simp_rw [hr] at hc
  exact hc

private theorem firstTensor_frame_formula :
    ∀ (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G), q ∈ (extChartAt (𝓡 4) a).source →
      ∀ (i : Fin 4) (β : Fin p → Fin 4),
      AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q
        (Fin.cons (LocalMetricFrame.frameField g a i q)
          (fun j => LocalMetricFrame.frameField g a (β j) q)) =
      D.val (tensorComponent E J g a T β) q (LocalMetricFrame.frameField g a i q) -
      ∑ j : Fin p, ∑ l : Fin 4,
        LocalMetricFrame.correctionCoefficient g a i (β j) l q •
          tensorComponent E J g a T (Function.update β j l) q := by
  intro E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D a p T hT q hq i β
  classical
  let X : Fin (p + 1) → CovariantSobolev.VectorField (n := 4)
      (M := ASDGeometry.Complement G) :=
    Fin.cons (LocalMetricFrame.frameField g a i)
      (fun j => LocalMetricFrame.frameField g a (β j))
  have hX (k : Fin (p + 1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, X k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact ((LocalMetricFrame.frameField_contMDiffOn g a i q hq).contMDiffAt
        ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq)).mdifferentiableAt (by simp)
    · exact ((LocalMetricFrame.frameField_contMDiffOn g a (β j) q hq).contMDiffAt
        ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hs := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val T hT q X hX
  have hc (j : Fin p) :
      T q (fun k => Function.update (fun t => LocalMetricFrame.frameField g a (β t)) j
        (leviCivitaFormula g (LocalMetricFrame.frameField g a (β j))
          (LocalMetricFrame.frameField g a i)) k q) =
      ∑ l : Fin 4, LocalMetricFrame.correctionCoefficient g a i (β j) l q •
        tensorComponent E J g a T (Function.update β j l) q := by
    let v := fun k => LocalMetricFrame.frameField g a (β k) q
    let w := leviCivitaFormula g (LocalMetricFrame.frameField g a (β j))
      (LocalMetricFrame.frameField g a i) q
    have hu : (fun k => Function.update (fun t => LocalMetricFrame.frameField g a (β t)) j
        (leviCivitaFormula g (LocalMetricFrame.frameField g a (β j))
          (LocalMetricFrame.frameField g a i)) k q) = Function.update v j w := by
      funext k
      by_cases hk : k = j <;> simp [hk, v, w]
    rw [hu, LocalMetricFrame.frameField_expansion g a q hq w]
    change (T q).toMultilinearMap (Function.update v j (∑ l : Fin 4,
      LocalMetricFrame.correctionCoefficient g a i (β j) l q •
        LocalMetricFrame.frameField g a l q)) = _
    rw [MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [MultilinearMap.map_update_smul]
    congr 1
    apply congrArg (T q)
    funext k
    by_cases hk : k = j <;> simp [hk, v, tensorComponent]
  have htuple : (fun k => X k q) = Fin.cons (LocalMetricFrame.frameField g a i q)
      (fun j => LocalMetricFrame.frameField g a (β j) q) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl
  rw [htuple] at hs
  simp only [CovariantSobolev.covariantStep, X, Fin.cons_zero, Fin.cons_succ] at hs
  simp_rw [hc] at hs
  simpa only [tensorComponent_full_value] using hs.symm

theorem tensorOperator_eq_firstTensor_readout :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (z : Model 4), z ∈ (AdjointTensorChartReadout.chartDomain E J a) → tensorOperator E J g A D a bF p (AdjointTensorChartReadout.localReadout E J g a bF T) z = AdjointTensorChartReadout.localReadout E J g a bF (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) z := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p T hT z hz
  classical
  let F := AdjointTensorChartReadout.localReadout E J g a bF T
  let q := (extChartAt (𝓡 4) a).symm z
  have hq : q ∈ (extChartAt (𝓡 4) a).source := (extChartAt (𝓡 4) a).map_target hz.1
  ext γ
  have htup : (fun k => LocalMetricFrame.frameField g a (γ.1 k) q) =
      Fin.cons (LocalMetricFrame.frameField g a (γ.1 0) q)
        (fun j => LocalMetricFrame.frameField g a ((Fin.tail γ.1) j) q) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl
  have hfirst : AdjointTensorChartReadout.localReadout E J g a bF
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) z γ =
      (∑ j : Fin 4, ChartSmoothMetricFrame.frameCoeff g a z (γ.1 0) j *
        (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j)) (Fin.tail γ.1, γ.2)) +
      (∑ c : Fin r, AdjointConnectionCoordinates.connectionCoefficient E J A D a bF γ.2 c q
        (LocalMetricFrame.frameField g a (γ.1 0) q) * F z (Fin.tail γ.1, c)) -
      ∑ j : Fin p, ∑ l : Fin 4, LocalMetricFrame.correctionCoefficient g a (γ.1 0)
        ((Fin.tail γ.1) j) l q * F z (Function.update (Fin.tail γ.1) j l, γ.2) := by
    rw [localReadout_eq_sectionComponent E J g a bF _ z hz γ.1 γ.2]
    change (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
      (𝓡 4) bF.toBasis γ.2 q
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q
        (fun k => LocalMetricFrame.frameField g a (γ.1 k) q)) = _
    rw [htup, firstTensor_frame_formula E J g A D a T hT q hq (γ.1 0) (Fin.tail γ.1)]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
    change AdjointConnectionCoordinates.sectionComponent E J a bF
      (fun x => D.val (tensorComponent E J g a T (Fin.tail γ.1)) x
        (LocalMetricFrame.frameField g a (γ.1 0) x)) γ.2 q -
      (∑ j : Fin p, ∑ l : Fin 4, LocalMetricFrame.correctionCoefficient g a (γ.1 0)
        ((Fin.tail γ.1) j) l q * AdjointConnectionCoordinates.sectionComponent E J a bF
        (tensorComponent E J g a T (Function.update (Fin.tail γ.1) j l)) γ.2 q) = _
    rw [frame_connection_coordinate E J g A D a bF T hT z hz (γ.1 0) (Fin.tail γ.1) γ.2]
    have hr (α : Fin p → Fin 4) : AdjointConnectionCoordinates.sectionComponent E J a bF
        (tensorComponent E J g a T α) γ.2 q = F z (α, γ.2) :=
      (localReadout_eq_sectionComponent E J g a bF T z hz α γ.2).symm
    simp_rw [hr]
    rfl
  rw [add_sub_assoc] at hfirst
  rw [hfirst]
  simp only [tensorOperator_full_value, PiLp.add_apply]
  have hsum : (∑ j : Fin 4, WithLp.toLp 2 ((principalMatrix G g a r p j z).mulVec
      (WithLp.ofLp (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j))))) γ =
      ∑ j : Fin 4, (WithLp.toLp 2 ((principalMatrix G g a r p j z).mulVec
      (WithLp.ofLp (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j))))) γ := by
    change (EuclideanSpace.proj (𝕜 := ℝ) γ) (∑ j : Fin 4, WithLp.toLp 2
      ((principalMatrix G g a r p j z).mulVec
        (WithLp.ofLp (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j))))) = _
    rw [map_sum]
    rfl
  rw [hsum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    change (∑ δ : TensorHSReadout.Index 4 r p,
      (if δ = (Fin.tail γ.1, γ.2) then ChartSmoothMetricFrame.frameCoeff g a z (γ.1 0) j else 0) *
        (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j)) δ) = _
    exact sparse_column _ _ _
  · change (∑ δ : TensorHSReadout.Index 4 r p,
      ((∑ c : Fin r, AdjointConnectionCoordinates.connectionCoefficient E J A D a bF γ.2 c q
        (LocalMetricFrame.frameField g a (γ.1 0) q) *
        (if δ = (Fin.tail γ.1, c) then (1 : ℝ) else 0)) -
       ∑ j : Fin p, ∑ l : Fin 4, LocalMetricFrame.correctionCoefficient g a (γ.1 0)
        ((Fin.tail γ.1) j) l q * (if δ = (Function.update (Fin.tail γ.1) j l, γ.2) then (1 : ℝ) else 0)) * F z δ) = _
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro c hc
      exact sparse_column_right _ _ _
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      exact sparse_column_right _ _ _

run_cmd do let err ← IO.getStderr; err.putStrLn "B42:SMOOTH:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B42:CHAIN:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B42:OPERATOR:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B42:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointTensorLocalOperator
