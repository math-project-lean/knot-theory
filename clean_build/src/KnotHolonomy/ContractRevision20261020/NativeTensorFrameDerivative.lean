import KnotHolonomy.ContractRevision20261020.NativeCovariantTensorChart
import KnotHolonomy.ContractRevision20261020.NativeAdjointMetricCompatibility
import KnotHolonomy.ContractRevision20261020.NativeTensorScalarEnergy

/-!
Fixed-chart differentiation of the SAME original tensor. Its actual
covariant tensor, actual Levi-Civita correction, and actual fiber derivative
are retained in one identity. The scalar inner-product derivative uses the
derived metric compatibility of the original induced reference connection.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem nativeTensor_update_finite_sum {p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (q : M)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W)
    (v : Fin p → TangentSpace (𝓡 n) q) (slot : Fin p)
    (c : Fin n → ℝ) (w : Fin n → TangentSpace (𝓡 n) q) :
    T (Function.update v slot (∑ i : Fin n, c i • w i)) =
      ∑ i : Fin n, c i • T (Function.update v slot (w i)) := by
  classical
  let L := T.toMultilinearMap.toLinearMap v slot
  change L (∑ i : Fin n, c i • w i) = ∑ i : Fin n, c i • L (w i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul L (c i) (w i)

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- The original first tensor derivative in a fixed actual tangent frame.
The same original connection differentiates the same tensor contraction;
every subtracted slot is the actual original Levi-Civita correction. -/
theorem nativeCovariantTensor_fixedChart_vector {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (a : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (dir : Fin n) (index : Fin p → Fin n) :
    nativeCovariantTensor F g A T hT ((extChartAt (𝓡 n) a).symm z)
        (Fin.cons (chartFrame a z dir) (fun j => chartFrame a z (index j))) =
      A (fun y => T y (fun j => nativeFixedChartField a (index j) y))
        ((extChartAt (𝓡 n) a).symm z) (chartFrame a z dir) -
      ∑ slot : Fin p, ∑ out : Fin n, christoffel g a z out dir (index slot) •
        T ((extChartAt (𝓡 n) a).symm z)
          (fun j => chartFrame a z (Function.update index slot out j)) := by
  classical
  let x := (extChartAt (𝓡 n) a).symm z
  let Y : Fin p → VectorField (n := n) (M := M) :=
    fun j => nativeFixedChartField a (index j)
  let X : Fin (p+1) → VectorField (n := n) (M := M) :=
    Fin.cases (nativeFixedChartField a dir) Y
  have hx : x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet := by
    simpa only [x,TangentBundle.trivializationAt_baseSet,extChartAt_source] using
      (extChartAt (𝓡 n) a).map_target hz
  have hX (j : Fin (p+1)) :
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n))
        (fun y => (⟨y,X j y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) x := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (nativeFixedChartField_contMDiffAt a dir x hx).mdifferentiableAt (by simp)
    · exact (nativeFixedChartField_contMDiffAt a (index i) x hx).mdifferentiableAt (by simp)
  have hargs : (fun j => X j x) =
      Fin.cons (chartFrame a z dir) (fun j => chartFrame a z (index j)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact nativeFixedChartField_on_chart a z hz dir
    · exact nativeFixedChartField_on_chart a z hz (index i)
  have htail : (fun j : Fin p => Y j x) = (fun j => chartFrame a z (index j)) := by
    funext j
    exact nativeFixedChartField_on_chart a z hz (index j)
  have hc := nativeCovariantTensor_on_differentiable_fields F g A T hT X x hX
  rw [hargs,nativeCovariantStep_eq_action] at hc
  change nativeCovariantTensor F g A T hT x
      (Fin.cons (chartFrame a z dir) (fun j => chartFrame a z (index j))) =
    A (fun y => T y (fun j => Y j y)) x (nativeFixedChartField a dir x) -
      ∑ slot : Fin p, T x (Function.update (fun j => Y j x) slot
        (leviCivitaFormula g (Y slot) (nativeFixedChartField a dir) x)) at hc
  rw [nativeFixedChartField_on_chart a z hz dir,htail] at hc
  rw [hc]
  congr 1
  apply Finset.sum_congr rfl
  intro slot _
  change T x (Function.update (fun j => chartFrame a z (index j)) slot
      (leviCivitaFormula g (nativeFixedChartField a (index slot))
        (nativeFixedChartField a dir) ((extChartAt (𝓡 n) a).symm z))) = _
  rw [nativeLeviCivita_fixedChartFields g a z hz dir (index slot),
    nativeTensor_update_finite_sum]
  apply Finset.sum_congr rfl
  intro out _
  congr 2
  funext j
  by_cases hj : j = slot
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeAdjointChartIsometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The true fiber pairing of fixed-chart contractions is differentiable;
this statement contains no regularity premise for a preferred selector. -/
theorem nativeAdjointTensorInner_fixedChart_contDiffAt {p s : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (S : Tensor (n := 4) (V := ASDAdjoint.Fiber E) s) (hS : SmoothTensor ASDAdjoint.AdjointModel S)
      (a : ASDGeometry.Complement G) (z : Model 4)
      (hz : z ∈ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (i : Fin p → Fin 4) (k : Fin s → Fin 4),
      ContDiffAt ℝ ∞ (fun w =>
        ⟪T ((extChartAt (𝓡 4) a).symm w) (fun j => chartFrame a w (i j)),
          S ((extChartAt (𝓡 4) a).symm w) (fun j => chartFrame a w (k j))⟫_ℝ) z := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT S hS a z hz i k
  have hU := (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E) a).mem_nhds hz
  have ht := (nativeAdjointChartTensor_contDiffOn E J T hT a i).contDiffAt hU
  have hs := (nativeAdjointChartTensor_contDiffOn E J S hS a k).contDiffAt hU
  apply (ht.inner ℝ hs).congr_of_eventuallyEq
  filter_upwards [hU] with w hw
  exact (continuousLinearEquivAt_inner E J a ((extChartAt (𝓡 4) a).symm w) hw.2 _ _).symm

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Exact derivative of the true tensor pairing, using the actual induced
reference connection on the same two fixed-chart contractions. -/
theorem nativeAdjointTensorInner_fixedChart_fderiv {p s : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (S : Tensor (n := 4) (V := ASDAdjoint.Fiber E) s) (hS : SmoothTensor ASDAdjoint.AdjointModel S)
      (a : ASDGeometry.Complement G) (z : Model 4)
      (hz : z ∈ (extChartAt (𝓡 4) a).target)
      (dir : Fin 4) (i : Fin p → Fin 4) (k : Fin s → Fin 4),
      fderiv ℝ (fun w =>
        ⟪T ((extChartAt (𝓡 4) a).symm w) (fun j => chartFrame a w (i j)),
          S ((extChartAt (𝓡 4) a).symm w) (fun j => chartFrame a w (k j))⟫_ℝ)
        z (EuclideanSpace.basisFun (Fin 4) ℝ dir) =
      ⟪Dref.val (fun y => T y (fun j => nativeFixedChartField a (i j) y))
          ((extChartAt (𝓡 4) a).symm z) (chartFrame a z dir),
        S ((extChartAt (𝓡 4) a).symm z) (fun j => chartFrame a z (k j))⟫_ℝ +
      ⟪T ((extChartAt (𝓡 4) a).symm z) (fun j => chartFrame a z (i j)),
        Dref.val (fun y => S y (fun j => nativeFixedChartField a (k j) y))
          ((extChartAt (𝓡 4) a).symm z) (chartFrame a z dir)⟫_ℝ := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT S hS a z hz dir i k
  let x := (extChartAt (𝓡 4) a).symm z
  let Ti : ASDAdjoint.Section E := fun y => T y (fun j => nativeFixedChartField a (i j) y)
  let Sk : ASDAdjoint.Section E := fun y => S y (fun j => nativeFixedChartField a (k j) y)
  have hx : x ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).baseSet := by
    simpa only [x,TangentBundle.trivializationAt_baseSet,extChartAt_source] using
      (extChartAt (𝓡 4) a).map_target hz
  have hTi := (nativeSmoothTensor_fixedChart_contraction_contMDiffAt
    ASDAdjoint.AdjointModel T hT a x hx i).mdifferentiableAt (by simp)
  have hSk := (nativeSmoothTensor_fixedChart_contraction_contMDiffAt
    ASDAdjoint.AdjointModel S hS a x hx k).mdifferentiableAt (by simp)
  have hf := nativeAdjointInner_mdifferentiableAt E J Ti Sk x hTi hSk
  have hchain := nativeScalarChartDerivative a z hz (fun y => ⟪Ti y,Sk y⟫_ℝ) hf dir
  have heq : (fun w =>
        ⟪T ((extChartAt (𝓡 4) a).symm w) (fun j => chartFrame a w (i j)),
          S ((extChartAt (𝓡 4) a).symm w) (fun j => chartFrame a w (k j))⟫_ℝ) =ᶠ[𝓝 z]
      (fun w => ⟪Ti ((extChartAt (𝓡 4) a).symm w),Sk ((extChartAt (𝓡 4) a).symm w)⟫_ℝ) := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz] with w hw
    simp only [Ti,Sk,nativeFixedChartField_on_chart a w hw]
  rw [heq.fderiv_eq,hchain,nativeAdjoint_metricCompatibility E J Aref Dref Ti Sk x _ hTi hSk]
  simp only [Ti,Sk,x,nativeFixedChartField_on_chart a z hz]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
