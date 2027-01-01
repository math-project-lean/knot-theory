import KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryTensorH1

/-!
Finite frozen-frame inversion and local AE assembly for the original
one-form tensor. This is just the continuous representative readback of
the supplied twelve rows, not another regularity theorem or gluing step.
SOURCE_ONLY until exact native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualOrdinaryContinuousTensorAssembly
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeFixedChartTensorAssembly NativeMetricCoordinates NativeMetricVolume NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryMaximalL2 ActualMaximalOrdinaryTensorH1

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem exists_actualOrdinaryContinuousModel
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (Q : Set (Model 4)) (hQ : IsOpen Q)
    (hQc : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 1)
    (g : Fin 4 → Fin ASDDomains.coefficientDimension → Model 4 → ℝ)
    (hg : ∀ j out, ContinuousOn (g j out) Q)
    (hae : ∀ j out, actualOrdinaryFrozenScalarValue S q z0 T j out
      =ᵐ[volume.restrict Q] g j out) :
    ∃ c : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
      ContinuousOn c Q ∧
      (fun z => nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z))
        =ᵐ[volume.restrict Q] c := by
  let d : (Fin 1 → Fin 4) → Fin ASDDomains.coefficientDimension → Model 4 → ℝ :=
    fun index out z => ∑ j : Fin 4,
      nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0) * g j out z
  have hd : ∀ index out, ContinuousOn (d index out) Q := by
    intro index out
    apply continuousOn_finsetSum
    intro j hj
    exact continuousOn_const.mul (hg j out)
  let c := nativeScalarChartModel AdjointModel ASDDomains.coefficientBasis d
  refine ⟨c,nativeScalarChartModel_continuousOn AdjointModel ASDDomains.coefficientBasis d Q hd,?_⟩
  have hall : ∀ᵐ z ∂volume.restrict Q, ∀ j out,
      actualOrdinaryFrozenScalarValue S q z0 T j out z = g j out z :=
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun out => hae j out))
  filter_upwards [hall,ae_restrict_mem hQ.measurableSet] with z hz hzQ
  apply nativeFixedChartModelTensor_eq_scalarModel AdjointModel ASDDomains.coefficientBasis
    q T d z (hQc hzQ)
  intro index out
  have hi : index = fun _ => index 0 := by
    funext j
    exact congrArg index (Subsingleton.elim _ _)
  rw [hi,actualOrdinaryScalarCoefficient_from_frozen S q z0 hz0 T (index 0) out z]
  change (∑ j : Fin 4, _ * actualOrdinaryFrozenScalarValue S q z0 T j out z) =
    ∑ j : Fin 4, _ * g j out z
  apply Finset.sum_congr rfl
  intro j hj
  rw [hz j out]

theorem actualFixedChartTensorAssembly_local_ae (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion)
    (Q : Set (Model 4)) (hQ : IsOpen Q)
    (hQc : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 1)
    (c : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hae : (fun z => nativeFixedChartModelTensor AdjointModel q T
      ((extChartAt (𝓡 4) q).symm z)) =ᵐ[volume.restrict Q] c) :
    ∀ᵐ x ∂S.measure, x ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q ∧
      extChartAt (𝓡 4) q x ∈ Q →
      nativeFixedChartTensorAssembly AdjointModel q c x = T x := by
  have ha : ∀ᵐ z ∂volume, z ∈ Q →
      nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z) = c z :=
    (ae_restrict_iff' hQ.measurableSet).mp hae
  have hphys : ∀ᵐ x ∂S.measure,
      x ∈ (extChartAt (𝓡 4) q).source ∩
        ((trivializationAt AdjointModel (Fiber S.bundle) q).baseSet ∩
          (extChartAt (𝓡 4) q) ⁻¹' Q) →
      nativeFixedChartTensorAssembly AdjointModel q c x = T x := by
    apply (actualCommonChart_predicate_ae_iff S.completion S.metricData.metric S.measure
      hS.volume q ((trivializationAt AdjointModel (Fiber S.bundle) q).baseSet ∩
        (extChartAt (𝓡 4) q) ⁻¹' Q)
      (fun x => nativeFixedChartTensorAssembly AdjointModel q c x = T x)).mpr
    filter_upwards [ha] with z hz hzU
    have hzQ : z ∈ Q := by
      simpa only [Set.mem_preimage,(extChartAt (𝓡 4) q).right_inv hzU.1] using hzU.2.2
    have hx := nativeTensorChartBase_inverse_mem (n := 4) AdjointModel q z (hQc hzQ)
    apply nativeFixedChartModelTensor_injective AdjointModel q ((extChartAt (𝓡 4) q).symm z)
      hx (nativeFixedChartTensorAssembly AdjointModel q c) T
    rw [nativeFixedChartTensorAssembly_model AdjointModel q c _ hx,
      (extChartAt (𝓡 4) q).right_inv hzU.1]
    exact (hz hzQ).symm
  filter_upwards [hphys] with x hx hxW
  exact hx ⟨hxW.1.1,hxW.1.2,hxW.2⟩

#print axioms exists_actualOrdinaryContinuousModel
#print axioms actualFixedChartTensorAssembly_local_ae
end KnotHolonomy.ContractRevision20261031.ActualOrdinaryContinuousTensorAssembly
end
