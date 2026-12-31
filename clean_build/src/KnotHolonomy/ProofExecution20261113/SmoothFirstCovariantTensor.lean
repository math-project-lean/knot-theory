import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import KnotHolonomy.ProofExecution20261113.LocalNativeConnectionRegularity
import KnotHolonomy.ProofExecution20261113.SourceFirstJetReadout
import Mathlib.Geometry.Manifold.VectorBundle.Hom

noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "SMOOTH_FIRST_TENSOR:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
open KnotHolonomy.ProofExecution20261113.LocalNativeConnectionRegularity
open KnotHolonomy.ProofExecution20261113.SourceFirstJetReadout
open KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {p : ℕ}

theorem tensorEvaluation_contMDiffOn
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (U : Set M) (hU : IsOpen U) (Y : Fin p → VectorField (n := n) (M := M))
    (hY : ∀ j, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, T x (fun j => Y j x)⟩ : TotalSpace F (Bundle.Trivial M F))) U := by
  intro q hq
  let e := extChartAt (𝓡 n) q
  let c (β : Fin p → Fin n) (x : M) :=
    ∏ j : Fin p, (chartVector q (Y j) (e x)) (β j)
  let s (β : Fin p → Fin n) (x : M) :=
    T x (fun j => nativeChartCoordinateField (𝓡 n) q
      (EuclideanSpace.basisFun (Fin n) ℝ (β j)) x)
  have he : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ e q :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model n) q)
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hqu : e.symm (e q) ∈ U := by simpa only [e, extChartAt_to_inv] using hq
  have hc (β : Fin p → Fin n) : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (c β) q := by
    change ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞
      (fun x => ∏ j : Fin p, (chartVector q (Y j) (e x)) (β j)) q
    apply ContMDiffAt.prod
    intro j hj
    have hv := (EuclideanSpace.proj (𝕜 := ℝ) (β j)).contDiff.contDiffAt.comp _
      (chartVector_smoothAt q (Y j) U hU (hY j) hz hqu)
    exact hv.contMDiffAt.comp q he
  have hs (β : Fin p → Fin n) :
      ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, s β x⟩ : TotalSpace F (Bundle.Trivial M F))) q :=
    chartComponent_smoothAt F T hT q β
  have hsum : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, ∑ β : Fin p → Fin n, c β x • s β x⟩ :
        TotalSpace F (Bundle.Trivial M F))) q := by
    apply ContMDiffAt.sum_section
    intro β hβ
    exact (hc β).smul_section (hs β)
  apply ContMDiffAt.contMDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually F T q Y] with x hx
  exact congrArg (fun a : F => (⟨x, a⟩ : TotalSpace F (Bundle.Trivial M F))) hx

run_cmd Lean.logInfo "SMOOTH_FIRST_TENSOR:EVALUATION_DRAFT_NOT_PASS"

private theorem covariantStep_contMDiffOn (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (U : Set M) (hU : IsOpen U)
    (hA : ContMDiffCovariantDerivativeOn (F := F) ∞ A.toFun U)
    (X : Fin (p + 1) → VectorField (n := n) (M := M))
    (hX : ∀ j, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, covariantStep F g A p
        (fun Y x => T x (fun j => Y j x)) X x⟩ : TotalSpace F (Bundle.Trivial M F))) U := by
  let tail : Fin p → VectorField (n := n) (M := M) := fun i => X i.succ
  let σ : M → F := fun x => T x (fun j => tail j x)
  have hσ := tensorEvaluation_contMDiffOn F T hT U hU tail (fun j => hX j.succ)
  have hcov := hA.contMDiff (σ := σ) (by simpa using hσ)
  have happ := hcov.clm_bundle_apply (hX 0)
  have hcor (i : Fin p) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, T x (fun j => Function.update tail i
        (leviCivitaFormula g (tail i) (X 0)) j x)⟩ : TotalSpace F (Bundle.Trivial M F))) U := by
    apply tensorEvaluation_contMDiffOn F T hT U hU
    intro j
    by_cases hji : j = i
    · subst j
      simpa using leviCivitaFormula_contMDiffOn g U hU (X 0) (tail i) (hX 0) (hX i.succ)
    · simpa [Function.update, hji] using hX j.succ
  have hsum : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, ∑ i : Fin p, T x (fun j => Function.update tail i
        (leviCivitaFormula g (tail i) (X 0)) j x)⟩ : TotalSpace F (Bundle.Trivial M F))) U := by
    apply ContMDiffOn.sum_section
    intro i hi
    exact hcor i
  simpa only [covariantStep, tail, σ, Pi.sub_apply] using happ.sub_section hsum

run_cmd Lean.logInfo "SMOOTH_FIRST_TENSOR:LOCAL_STEP_DRAFT_NOT_PASS"

theorem firstTensor_smooth (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (hAlocal : ∀ (U : Set M), IsOpen U →
      ContMDiffCovariantDerivativeOn (F := F) ∞ A.toFun U) :
    SmoothTensor F (fun q => firstTensor F g A T hT q) := by
  apply (original_smooth_iff_chart F _).2
  intro a β z hz
  let e := extChartAt (𝓡 n) a
  let U := e.source
  let X : Fin (p + 1) → VectorField (n := n) (M := M) := fun j =>
    nativeChartCoordinateField (𝓡 n) a (EuclideanSpace.basisFun (Fin n) ℝ (β j))
  have hU : IsOpen U := isOpen_extChartAt_source (I := 𝓡 n) a
  have hX : ∀ j, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 n) M)) U := by
    intro j x hx
    exact (coordinateField_smoothAt a _ hx).contMDiffWithinAt
  have hs := covariantStep_contMDiffOn F g A T hT U hU (hAlocal U hU) X hX
  have hx : e.symm z ∈ U := e.map_target hz
  have hat := (hs _ hx).contMDiffAt (hU.mem_nhds hx)
  have hval := (contMDiffAt_trivial_section_iff (𝓡 n) F _ _).mp hat
  have he := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz)
  have hc := (hval.comp z he).contDiffAt
  apply (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz] with w hw
  have hxw : e.symm w ∈ U := e.map_target hw
  have hlocal : ∀ j, ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 n) M)) (e.symm w) :=
    fun j => (hX j _ hxw).contMDiffAt (hU.mem_nhds hxw)
  change firstTensor F g A T hT (e.symm w) (fun j => chartFrame a w (β j)) =
    covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X (e.symm w)
  rw [covariantStep_eq_firstTensor F g A T hT (e.symm w) X hlocal]
  congr 1
  funext j
  exact (nativeChartCoordinateField_inverseChart (𝓡 n) a _ hw).symm

run_cmd Lean.logInfo "SMOOTH_FIRST_TENSOR:FIRST_FIELD_DRAFT_NOT_PASS"

theorem source_scalarFirstTensor_smooth
    (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) : SmoothTensor HilbertSU2 (scalarFirstTensor K n hn A hA u) := by
  exact firstTensor_smooth HilbertSU2 _ _ _ (scalarTensor_smooth K u)
    (fun U hU => normConnection_contMDiffOn K A hA hreg U hU)

theorem source_oneFirstTensor_smooth
    (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) : SmoothTensor HilbertSU2 (oneFirstTensor K n hn A hA u) := by
  exact firstTensor_smooth HilbertSU2 _ _ _ (oneTensor_smooth K u)
    (fun U hU => normConnection_contMDiffOn K A hA hreg U hU)

run_cmd Lean.logInfo "SMOOTH_FIRST_TENSOR:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor
