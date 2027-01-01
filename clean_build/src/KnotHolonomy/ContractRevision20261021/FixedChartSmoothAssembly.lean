import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorFromTests

/-!
Genuine all-rank tensor assembly from a finite array of smooth scalar
coefficients in one fixed original tangent and bundle chart. A constructed
actual manifold cutoff gives a globally SmoothTensor field in the original
dependent fibers. Every covariant slot uses the same actual tangent chart.

This generalizes the exact local-contraction proof used for the original
affine cutoff tensor. It does not reuse the pathological preferred selector,
and it does not assume that the assembled tensor is smooth. No global
Sobolev density statement follows merely from this local construction.

SOURCE CANDIDATE until the exact source and fresh owned-declaration audit
have both passed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients

variable {n p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- A single finite coefficient array assembles ONE tensor in the actual
original fibers, before the scalar localization is applied. -/
def fixedChartScalarTensor (q : M)
    (c : (Fin p → Fin n) → Fin r → Model n → ℝ) :
    Tensor (n := n) (V := V) p :=
  nativeFixedChartTensorAssembly F q (nativeScalarChartModel F b c)

/-- The localization multiplies that same actual tensor. This handles
rank zero as well: no off-chart value of a trivialization is assumed zero. -/
def cutoffFixedChartScalarTensor (q : M)
    (c : (Fin p → Fin n) → Fin r → Model n → ℝ) (psi : M → ℝ) :
    Tensor (n := n) (V := V) p :=
  fun x => psi x • fixedChartScalarTensor F (V := V) b q c x

/-- Smoothness on the genuine common chart is computed by finite sums
of scalar coefficients and the actual smooth tangent/bundle chart maps. -/
theorem fixedChartScalarTensor_contraction_contMDiffOn
    (q : M) (c : (Fin p → Fin n) → Fin r → Model n → ℝ)
    (hc : ∀ index out, ContDiff ℝ ∞ (c index out))
    (X : Fin p → VectorField (n := n) (M := M))
    (hX : ∀ j, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, fixedChartScalarTensor F (V := V) b q c x (fun j => X j x)⟩ : TotalSpace F V))
      (nativeTensorChartBase (n := n) F (V := V) q) := by
  let U := nativeTensorChartBase (n := n) F (V := V) q
  let et := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  let e := trivializationAt F V q
  have hU : IsOpen U := nativeTensorChartBase_isOpen (n := n) F (V := V) q
  have hUt : U ⊆ et.baseSet :=
    fun x hx => nativeTensorChartBase_tangent (n := n) F q x hx
  have hchart : ContMDiffOn (𝓡 n) 𝓘(ℝ, Model n) ∞ (extChartAt (𝓡 n) q) U := by
    apply contMDiffOn_extChartAt.mono
    intro x hx
    simpa only [extChartAt_source] using hx.1
  have hXcoord (j : Fin p) : ContMDiffOn (𝓡 n) 𝓘(ℝ, Model n) ∞
      (fun x => et.continuousLinearMapAt ℝ x (X j x)) U := by
    have h := (et.contMDiffOn_section_iff hU hUt).mp (hX j).contMDiffOn
    apply h.congr
    intro x hx
    exact et.continuousLinearMapAt_apply_of_mem ℝ (hUt hx) (X j x)
  have hslot (j : Fin p) (i : Fin n) : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord i).toContinuousLinearMap
        (et.continuousLinearMapAt ℝ x (X j x))) U :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord i).toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (hXcoord j)
  have hcoef (index : Fin p → Fin n) (out : Fin r) :
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun x => c index out (extChartAt (𝓡 n) q x)) U :=
    (hc index out).contMDiff.comp_contMDiffOn hchart
  have hsum : ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞
      (fun x => ∑ index : Fin p → Fin n,
        (∏ j : Fin p, ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord (index j)).toContinuousLinearMap
          (et.continuousLinearMapAt ℝ x (X j x))) •
          (∑ out : Fin r, c index out (extChartAt (𝓡 n) q x) • b out)) U := by
    apply contMDiffOn_finsetSum
    intro index _
    apply (contMDiffOn_finsetProd (fun j _ => hslot j (index j))).smul
    apply contMDiffOn_finsetSum
    intro out _
    exact (hcoef index out).smul contMDiffOn_const
  apply (e.contMDiffOn_section_iff hU (fun _ hx => hx.2)).mpr
  apply hsum.congr
  intro x hx
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx.2]
  change e.continuousLinearMapAt ℝ x
    (e.symmL ℝ x (nativeScalarChartModel F b c (extChartAt (𝓡 n) q x)
      (fun j => et.continuousLinearMapAt ℝ x (X j x)))) = _
  rw [e.continuousLinearMapAt_symmL hx.2]
  simp only [nativeScalarChartModel, actualModelTensorFromCoefficients,
    ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smulRight_apply,
    actualModelTensorMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

/-- The literal original all-chart SmoothTensor predicate holds for the
constructed global tensor. Smoothness is an output of the proof. -/
theorem cutoffFixedChartScalarTensor_smooth
    (q : M) (c : (Fin p → Fin n) → Fin r → Model n → ℝ)
    (hc : ∀ index out, ContDiff ℝ ∞ (c index out))
    (psi : M → ℝ) (hpsi : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ psi)
    (hsupport : tsupport psi ⊆ nativeTensorChartBase (n := n) F (V := V) q) :
    SmoothTensor F (cutoffFixedChartScalarTensor F (V := V) b q c psi) := by
  apply nativeSmoothTensor_of_smoothGlobalContractions F
  intro X hX
  have hlocal := fixedChartScalarTensor_contraction_contMDiffOn F (V := V) b q c hc X hX
  have h := hpsi.contMDiffOn.smul_section_of_tsupport
    (nativeTensorChartBase_isOpen (n := n) F (V := V) q) hsupport hlocal
  change ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
    (fun x => (⟨x, psi x • fixedChartScalarTensor F (V := V) b q c x (fun j => X j x)⟩ :
      TotalSpace F V))
  exact h

/-- At an actual chart point, the model is computed from the original
inverse maps, including the exact scalar cutoff factor. -/
theorem cutoffFixedChartScalarTensor_model
    (q : M) (c : (Fin p → Fin n) → Fin r → Model n → ℝ) (psi : M → ℝ)
    (z : Model n) (hz : z ∈ chartDomain F (V := V) q) :
    nativeFixedChartModelTensor F q (cutoffFixedChartScalarTensor F (V := V) b q c psi)
      ((extChartAt (𝓡 n) q).symm z) =
        psi ((extChartAt (𝓡 n) q).symm z) • nativeScalarChartModel F b c z := by
  let x := (extChartAt (𝓡 n) q).symm z
  have hx := nativeTensorChartBase_inverse_mem (n := n) F (V := V) q z hz
  have hmodel := nativeFixedChartTensorAssembly_model F (V := V) q
    (nativeScalarChartModel F b c) x hx
  dsimp only [x] at hmodel
  rw [(extChartAt (𝓡 n) q).right_inv hz.1] at hmodel
  apply ContinuousMultilinearMap.ext
  intro v
  change (trivializationAt F V q).continuousLinearMapAt ℝ x
    (psi x • (fixedChartScalarTensor F (V := V) b q c x
      (fun j => (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).symmL ℝ x (v j)))) = _
  rw [map_smul]
  change psi x • (nativeFixedChartModelTensor F q
    (fixedChartScalarTensor F (V := V) b q c) x) v = _
  rw [show nativeFixedChartModelTensor F q (fixedChartScalarTensor F (V := V) b q c) x =
    nativeScalarChartModel F b c z from hmodel]
  rfl

/-- Each scalar coordinate is literally the given coordinate of the
same assembled tensor, with the same cutoff. -/
theorem cutoffFixedChartScalarTensor_coefficient
    (q : M) (c : (Fin p → Fin n) → Fin r → Model n → ℝ) (psi : M → ℝ)
    (z : Model n) (hz : z ∈ chartDomain F (V := V) q)
    (index : Fin p → Fin n) (out : Fin r) :
    tensorCoefficient F b (cutoffFixedChartScalarTensor F (V := V) b q c psi) q index out z =
      psi ((extChartAt (𝓡 n) q).symm z) * c index out z := by
  rw [← nativeFixedChartModelTensor_scalarCoefficient F b q _ z hz,
    cutoffFixedChartScalarTensor_model F b q c psi z hz]
  simp only [ContinuousMultilinearMap.smul_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul, nativeScalarChartModel_coefficient]

theorem cutoffFixedChartScalarTensor_zero_of_notMem_tsupport
    (q x : M) (c : (Fin p → Fin n) → Fin r → Model n → ℝ) (psi : M → ℝ)
    (hx : x ∉ tsupport psi) : cutoffFixedChartScalarTensor F (V := V) b q c psi x = 0 := by
  change psi x • fixedChartScalarTensor F (V := V) b q c x = 0
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- The common cutoff exists near any point of the original common
chart and works for EVERY smooth coefficient array, not a separate cutoff
or witness for each tensor component. -/
theorem exists_common_fixedChart_cutoff (q x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) q) :
    ∃ psi : M → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ psi ∧ HasCompactSupport psi ∧
      tsupport psi ⊆ nativeTensorChartBase (n := n) F (V := V) q ∧
      (∀ᶠ y in 𝓝 x, psi y = 1) ∧
      ∀ c : (Fin p → Fin n) → Fin r → Model n → ℝ,
        (∀ index out, ContDiff ℝ ∞ (c index out)) →
          SmoothTensor F (cutoffFixedChartScalarTensor F (V := V) b q c psi) := by
  obtain ⟨psi, _, hsupport⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
      ((nativeTensorChartBase_isOpen (n := n) F (V := V) q).mem_nhds hx)
  exact ⟨psi, psi.contMDiff, psi.hasCompactSupport, hsupport,
    psi.eventuallyEq_one, fun c hc =>
      cutoffFixedChartScalarTensor_smooth F b q c hc psi psi.contMDiff hsupport⟩

#print axioms fixedChartScalarTensor_contraction_contMDiffOn
#print axioms cutoffFixedChartScalarTensor_smooth
#print axioms cutoffFixedChartScalarTensor_model
#print axioms cutoffFixedChartScalarTensor_coefficient
#print axioms exists_common_fixedChart_cutoff
end KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
