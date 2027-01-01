import KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFrames

/-! Actual tensor reconstruction in one fixed original tangent/bundle
chart. The same genuine chart maps act on every covariant slot and fiber
value. These maps are defined on the original fibers, and their inverse
identities hold on the original common chart; no abstract replacement
tensor space or preferred-chart regularity is used. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeModelTensorCoefficients

variable {n p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

def nativeTensorChartBase (a : M) : Set M :=
  (extChartAt (𝓡 n) a).source ∩ (trivializationAt F V a).baseSet

theorem nativeTensorChartBase_isOpen (a : M) : IsOpen (nativeTensorChartBase (n := n) F (V := V) a) :=
  (isOpen_extChartAt_source a).inter (trivializationAt F V a).open_baseSet

theorem nativeTensorChartBase_self (a : M) : a ∈ nativeTensorChartBase (n := n) F (V := V) a :=
  ⟨mem_extChartAt_source a,mem_baseSet_trivializationAt F V a⟩

theorem nativeTensorChartBase_tangent (a x : M) (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx.1

theorem nativeTensorChartBase_chart_mem (a x : M) (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    extChartAt (𝓡 n) a x ∈ chartDomain F (V := V) a := by
  refine ⟨(extChartAt (𝓡 n) a).map_source hx.1,?_⟩
  simpa only [Set.mem_preimage,(extChartAt (𝓡 n) a).left_inv hx.1] using hx.2

theorem nativeTensorChartBase_inverse_mem (a : M) (z : Model n)
    (hz : z ∈ chartDomain F (V := V) a) :
    (extChartAt (𝓡 n) a).symm z ∈ nativeTensorChartBase (n := n) F (V := V) a :=
  ⟨(extChartAt (𝓡 n) a).map_target hz.1,hz.2⟩

/-- Original fiber/tangent coordinates, evaluated at one actual physical
point. This is a genuine model multilinear map of the same tensor. -/
def nativeFixedChartModelTensor (a : M) (T : Tensor (n := n) (V := V) p) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F :=
  ((trivializationAt F V a).continuousLinearMapAt ℝ x).compContinuousMultilinearMap
    ((T x).compContinuousLinearMap
      (fun _ => (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ x))

/-- A local coefficient field produces tensors in the ORIGINAL dependent
fibers. The original mapAt/symmL are used even in the auxiliary values
outside the common chart. -/
def nativeFixedChartTensorAssembly (a : M)
    (c : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F) :
    Tensor (n := n) (V := V) p := fun x =>
  ((trivializationAt F V a).symmL ℝ x).compContinuousMultilinearMap
    ((c (extChartAt (𝓡 n) a x)).compContinuousLinearMap
      (fun _ => (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).continuousLinearMapAt ℝ x))

theorem nativeFixedChartTensorAssembly_model (a : M)
    (c : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F)
    (x : M) (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    nativeFixedChartModelTensor F (V := V) a
      (nativeFixedChartTensorAssembly F (V := V) a c) x =
      c (extChartAt (𝓡 n) a x) := by
  let e := trivializationAt F V a
  let et := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hxt := nativeTensorChartBase_tangent (n := n) F a x hx
  apply ContinuousMultilinearMap.ext
  intro v
  change e.continuousLinearMapAt ℝ x (e.symmL ℝ x
    (c (extChartAt (𝓡 n) a x)
      (fun j => et.continuousLinearMapAt ℝ x (et.symmL ℝ x (v j))))) = _
  rw [e.continuousLinearMapAt_symmL hx.2]
  simp only [et.continuousLinearMapAt_symmL hxt]

theorem nativeFixedChartModelTensor_injective (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a)
    (T U : Tensor (n := n) (V := V) p)
    (h : nativeFixedChartModelTensor F a T x = nativeFixedChartModelTensor F a U x) :
    T x = U x := by
  let e := trivializationAt F V a
  let et := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hxt := nativeTensorChartBase_tangent (n := n) F a x hx
  apply ContinuousMultilinearMap.ext
  intro v
  have hv := congrArg (fun C : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F =>
    C (fun j => et.continuousLinearMapAt ℝ x (v j))) h
  change e.continuousLinearMapAt ℝ x
      (T x (fun j => et.symmL ℝ x (et.continuousLinearMapAt ℝ x (v j)))) =
    e.continuousLinearMapAt ℝ x
      (U x (fun j => et.symmL ℝ x (et.continuousLinearMapAt ℝ x (v j)))) at hv
  simp only [et.symmL_continuousLinearMapAt hxt] at hv
  have hv' := congrArg (e.symmL ℝ x) hv
  simpa only [e.symmL_continuousLinearMapAt hx.2] using hv'

theorem nativeFixedChartModelTensor_scalarCoefficient {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (a : M) (T : Tensor (n := n) (V := V) p) (z : Model n)
    (hz : z ∈ chartDomain F (V := V) a) (index : Fin p → Fin n) (out : Fin r) :
    b.repr (nativeFixedChartModelTensor F a T ((extChartAt (𝓡 n) a).symm z)
      (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))) out =
        tensorCoefficient F b T a index out z := by
  let x := (extChartAt (𝓡 n) a).symm z
  let e := trivializationAt F V a
  change b.repr (e.continuousLinearMapAt ℝ x (T x (fun j =>
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ x
      (EuclideanSpace.basisFun (Fin n) ℝ (index j))))) out = _
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hz.2]
  have hslots : (fun j : Fin p =>
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ x
        (EuclideanSpace.basisFun (Fin n) ℝ (index j))) =
        (fun j => chartFrame a z (index j)) := by
    funext j
    exact (chartFrame_eq_native_symmL a z hz.1 (index j)).symm
  rw [hslots]
  rfl

section Scalar
variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

def nativeScalarChartModel (c : (Fin p → Fin n) → Fin r → Model n → ℝ) (z : Model n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F :=
  actualModelTensorFromCoefficients (fun index => ∑ out : Fin r, c index out z • b out)

theorem nativeScalarChartModel_coefficient (c : (Fin p → Fin n) → Fin r → Model n → ℝ)
    (z : Model n) (index : Fin p → Fin n) (out : Fin r) :
    b.repr (nativeScalarChartModel F b c z
      (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))) out = c index out z := by
  rw [nativeScalarChartModel,actualModelTensorFromCoefficients_basis]
  exact congrFun (b.repr_sum_self (fun l => c index l z)) out

theorem nativeScalarChartModel_continuousOn (c : (Fin p → Fin n) → Fin r → Model n → ℝ)
    (U : Set (Model n)) (hc : ∀ index out, ContinuousOn (c index out) U) :
    ContinuousOn (nativeScalarChartModel F b c) U := by
  change ContinuousOn (fun z => ∑ index : Fin p → Fin n,
    (actualModelTensorMonomial index).smulRight (∑ out : Fin r, c index out z • b out)) U
  apply continuousOn_finsetSum
  intro index hindex
  apply (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model n) F
    (actualModelTensorMonomial index)).continuous.comp_continuousOn
  apply continuousOn_finsetSum
  intro out hout
  exact (hc index out).smul continuousOn_const

theorem nativeFixedChartModelTensor_eq_scalarModel (a : M)
    (T : Tensor (n := n) (V := V) p)
    (c : (Fin p → Fin n) → Fin r → Model n → ℝ) (z : Model n)
    (hz : z ∈ chartDomain F (V := V) a)
    (hc : ∀ index out, tensorCoefficient F b T a index out z = c index out z) :
    nativeFixedChartModelTensor F a T ((extChartAt (𝓡 n) a).symm z) = nativeScalarChartModel F b c z := by
  apply actualModelTensor_ext_basis
  intro index
  apply b.repr.injective
  ext out
  rw [nativeFixedChartModelTensor_scalarCoefficient F b a T z hz,
    nativeScalarChartModel_coefficient]
  exact hc index out

end Scalar

#print axioms nativeFixedChartTensorAssembly_model
#print axioms nativeFixedChartModelTensor_injective
#print axioms nativeFixedChartModelTensor_eq_scalarModel

end KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
