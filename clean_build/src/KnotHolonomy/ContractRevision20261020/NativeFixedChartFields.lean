import KnotHolonomy.ContractRevision20261020.NativeChartCalculus
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeContractions

/-! Literal coordinate tangent fields on one fixed original chart. Their
smoothness uses the genuine tangent trivialization directly, without adding
any norm or auxiliary metric to the original tangent fibers. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The actual fixed-chart field, using only the original tangent chart. -/
def nativeFixedChartField (q : M) (i : Fin n) : VectorField (n := n) (M := M) :=
  fun x => (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).symm x
    (EuclideanSpace.basisFun (Fin n) ℝ i)

theorem nativeFixedChartField_contMDiffOn (q : M) (i : Fin n) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, nativeFixedChartField q i x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n))))
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  intro x hx
  rw [e.contMDiffWithinAt_section _ hx]
  have hc : ContMDiffWithinAt (𝓡 n) 𝓘(ℝ, Model n) ∞
      (fun _ : M => EuclideanSpace.basisFun (Fin n) ℝ i) e.baseSet x :=
    contMDiffWithinAt_const
  apply hc.congr
  · intro y hy
    change (e ⟨y, e.symm y (EuclideanSpace.basisFun (Fin n) ℝ i)⟩).2 = _
    exact congrArg (fun pair : M × Model n => pair.2)
      (e.apply_mk_symm hy (EuclideanSpace.basisFun (Fin n) ℝ i))
  · change (e ⟨x, e.symm x (EuclideanSpace.basisFun (Fin n) ℝ i)⟩).2 = _
    exact congrArg (fun pair : M × Model n => pair.2)
      (e.apply_mk_symm hx (EuclideanSpace.basisFun (Fin n) ℝ i))

theorem nativeFixedChartField_contMDiffAt (q : M) (i : Fin n) (x : M)
    (hx : x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun y => (⟨y, nativeFixedChartField q i y⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n)))) x :=
  ((nativeFixedChartField_contMDiffOn q i) x hx).contMDiffAt
    ((trivializationAt (Model n) (TangentSpace (𝓡 n)) q).open_baseSet.mem_nhds hx)

/-- The field is the literal original inverse-chart derivative basis on
the original chart target. -/
theorem nativeFixedChartField_on_chart (q : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) (i : Fin n) :
    nativeFixedChartField q i ((extChartAt (𝓡 n) q).symm z) = chartFrame q z i := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hx : (extChartAt (𝓡 n) q).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz
  rw [chartFrame_eq_native_symmL q z hz i, e.symmL_apply (R := ℝ) hx]
  rfl

theorem nativeFixedChartField_coordinates (q : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) (i : Fin n) :
    chartVector q (nativeFixedChartField q i) z = EuclideanSpace.basisFun (Fin n) ℝ i := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hx : (extChartAt (𝓡 n) q).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz
  rw [chartVector_eq_native_coordinates q _ z hz]
  change (e ⟨(extChartAt (𝓡 n) q).symm z,
    e.symm ((extChartAt (𝓡 n) q).symm z) (EuclideanSpace.basisFun (Fin n) ℝ i)⟩).2 = _
  exact congrArg (fun pair : M × Model n => pair.2)
    (e.apply_mk_symm hx (EuclideanSpace.basisFun (Fin n) ℝ i))

theorem nativeFixedChartField_coordinate_fderiv_zero (q : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) (i : Fin n) :
    fderiv ℝ (chartVector q (nativeFixedChartField q i)) z = 0 := by
  have heq : chartVector q (nativeFixedChartField q i) =ᶠ[𝓝 z]
      (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target q).mem_nhds hz)
      (fun w hw => nativeFixedChartField_coordinates q w hw i)
  exact heq.fderiv_eq.trans (fderiv_const_apply _)

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- Contraction of the same original smooth tensor with fixed-chart fields
is an actual smooth local bundle section at every point of that chart. -/
theorem nativeSmoothTensor_fixedChart_contraction_contMDiffAt {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q x : M) (hx : x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet)
    (index : Fin p → Fin n) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, a y (fun j => nativeFixedChartField q (index j) y)⟩ : TotalSpace F V)) x :=
  smoothTensor_contraction_contMDiffAt F a ha x
    (fun j => nativeFixedChartField q (index j))
    (fun j => nativeFixedChartField_contMDiffAt q (index j) x hx)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
