import GeometrySourceFrame
import GeometryIntrinsicMetric
import GeometryTwoFormFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : LocalConnectionCoefficients A V)

private def tensorFinite (i : A.Chart) (q : ℕ) :
    FiniteDimensional ℝ (NativeOrdered A.dimension q (V i)) := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  exact FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- Both original LC slot corrections and the original colour connection. -/
def connectionCorrectionLinear (q : ℕ) (i : A.Chart) (z : A.Model) :
    NativeOrdered A.dimension q (V i) →ₗ[ℝ] NativeOrdered A.dimension (q+1) (V i) where
  toFun T := colourConnectionTensor C i z T - tangentConnectionTensor C i z T
  map_add' := by
    intro T U
    ext w
    simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.add_apply,
      colourConnectionTensor_apply, tangentConnectionTensor_slotSum, map_add,
      Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro r T
    ext w
    simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.smul_apply,
      colourConnectionTensor_apply, tangentConnectionTensor_slotSum, map_smul,
      Finset.smul_sum, smul_sub, RingHom.id_apply]

def connectionCorrection (q : ℕ) (i : A.Chart) (z : A.Model) :
    NativeOrdered A.dimension q (V i) →L[ℝ] NativeOrdered A.dimension (q+1) (V i) := by
  letI := tensorFinite B i q
  exact (connectionCorrectionLinear C q i z).toContinuousLinearMap

theorem connectionCorrection_smooth (q : ℕ) (i : A.Chart)
    (hC : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) :
    ContDiffOn ℝ ∞ (connectionCorrection B C q i) (A.domain i) := by
  letI := tensorFinite B i q
  apply contDiffOn_clm_apply.mpr
  intro T
  exact (colourConnectionTensor_smooth C i (fun _ => T) (A.domain i) contDiffOn_const hC).sub
    (tangentConnectionTensor_smooth C i (fun _ => T) (A.domain i) contDiffOn_const hΓ)

/-- Contract the derivative and first tensor slot in the actual smooth
orthonormal tangent frame; the last covector slot is retained. -/
def nativeDivergenceContraction (i : A.Chart) (z : A.Model) :
    NativeOrdered A.dimension 3 (V i) →L[ℝ] NativeOrdered A.dimension 1 (V i) :=
  (continuousMultilinearCurryFin1 ℝ A.Model (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (∑ j : Fin A.dimension,
      (orderedEvaluation ![actualTangentFrame g i z j, actualTangentFrame g i z j]).comp
        (continuousMultilinearCurryRightEquiv' ℝ 2 A.Model (V i)).toContinuousLinearEquiv.toContinuousLinearMap)

include B in
theorem nativeDivergenceContraction_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (nativeDivergenceContraction (V:=V) g i) (A.domain i) := by
  letI := tensorFinite B i 3
  apply contDiffOn_clm_apply.mpr
  intro T
  change ContDiffOn ℝ ∞ (fun z =>
    (continuousMultilinearCurryFin1 ℝ A.Model (V i)).symm
      ((∑ j : Fin A.dimension,
        (orderedEvaluation ![actualTangentFrame g i z j, actualTangentFrame g i z j]).comp
          (continuousMultilinearCurryRightEquiv' ℝ 2 A.Model (V i)).toContinuousLinearEquiv.toContinuousLinearMap) T)) (A.domain i)
  apply (continuousMultilinearCurryFin1 ℝ A.Model (V i)).symm.contDiff.comp_contDiffOn
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  change ContDiffOn ℝ ∞ (fun z => ∑ j : Fin A.dimension,
    T.curryRight ![actualTangentFrame g i z j, actualTangentFrame g i z j]) (A.domain i)
  apply ContDiffOn.sum
  intro j _
  apply T.curryRight.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro k
  fin_cases k <;>
    exact unitFrameField_smooth (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.smooth i) j

/-- J(U⁻¹(f,F))=(-f,sqrt(2)F), the original GG37 normalization once. -/
def normalizedScalarLift (i : A.Chart) :
    (V i × NativeAlternating A.dimension 2 (V i)) →L[ℝ] NativeOrdered A.dimension 0 (V i) :=
  -((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (V i) (NativeAlternating A.dimension 2 (V i))))

def normalizedFormLift (i : A.Chart) :
    (V i × NativeAlternating A.dimension 2 (V i)) →L[ℝ] NativeOrdered A.dimension 2 (V i) :=
  Real.sqrt 2 • ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).comp
    (ContinuousLinearMap.snd ℝ (V i) (NativeAlternating A.dimension 2 (V i))))

def nativeAdjointFirstJet (i : A.Chart) (z : A.Model) :
    (A.Model →L[ℝ] (V i × NativeAlternating A.dimension 2 (V i))) →L[ℝ]
      NativeOrdered A.dimension 1 (V i) :=
  -((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => A.Model) (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ A.Model _ _ (normalizedScalarLift (A:=A) (V:=V) i))) -
  (nativeDivergenceContraction (V:=V) g i z).comp
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => A.Model) (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ A.Model _ _ (normalizedFormLift (A:=A) (V:=V) i)))

def nativeAdjointZeroJet (i : A.Chart) (z : A.Model) :
    (V i × NativeAlternating A.dimension 2 (V i)) →L[ℝ] NativeOrdered A.dimension 1 (V i) :=
  -((connectionCorrection B C 0 i z).comp (normalizedScalarLift (A:=A) (V:=V) i)) -
  (nativeDivergenceContraction (V:=V) g i z).comp
    ((connectionCorrection B C 2 i z).comp (normalizedFormLift (A:=A) (V:=V) i))

/-- The actual normalized covariant adjoint expression, before coordinates. -/
def nativeNormalizedAdjoint (i : A.Chart)
    (t : A.Model → V i × NativeAlternating A.dimension 2 (V i)) (z : A.Model) :
    NativeOrdered A.dimension 1 (V i) :=
  -orderedCovariantTensor C i (fun y => normalizedScalarLift (A:=A) (V:=V) i (t y)) z -
    nativeDivergenceContraction (V:=V) g i z
      (orderedCovariantTensor C i (fun y => normalizedFormLift (A:=A) (V:=V) i (t y)) z)

theorem nativeNormalizedAdjoint_firstJet (i : A.Chart)
    (t : A.Model → V i × NativeAlternating A.dimension 2 (V i)) (z : A.Model)
    (ht : DifferentiableAt ℝ t z) :
    nativeNormalizedAdjoint g C i t z =
      nativeAdjointFirstJet g i z (fderiv ℝ t z) + nativeAdjointZeroJet B g C i z (t z) := by
  have h0 : fderiv ℝ (fun y => normalizedScalarLift (A:=A) (V:=V) i (t y)) z =
      (normalizedScalarLift (A:=A) (V:=V) i).comp (fderiv ℝ t z) :=
    ((normalizedScalarLift (A:=A) (V:=V) i).hasFDerivAt.comp z ht.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => normalizedFormLift (A:=A) (V:=V) i (t y)) z =
      (normalizedFormLift (A:=A) (V:=V) i).comp (fderiv ℝ t z) :=
    ((normalizedFormLift (A:=A) (V:=V) i).hasFDerivAt.comp z ht.hasFDerivAt).fderiv
  unfold nativeNormalizedAdjoint orderedCovariantTensor orderedDerivativeTensor
  rw [h0,h2]
  let d0 : NativeOrdered A.dimension 1 (V i) := ((normalizedScalarLift (A:=A) (V:=V) i).comp (fderiv ℝ t z)).uncurryLeft
  let d2 : NativeOrdered A.dimension 3 (V i) := ((normalizedFormLift (A:=A) (V:=V) i).comp (fderiv ℝ t z)).uncurryLeft
  let c0 := colourConnectionTensor C i z (normalizedScalarLift (A:=A) (V:=V) i (t z))
  let t0 := tangentConnectionTensor C i z (normalizedScalarLift (A:=A) (V:=V) i (t z))
  let c2 := colourConnectionTensor C i z (normalizedFormLift (A:=A) (V:=V) i (t z))
  let t2 := tangentConnectionTensor C i z (normalizedFormLift (A:=A) (V:=V) i (t z))
  let D := nativeDivergenceContraction (V:=V) g i z
  change -(d0 + c0 - t0) - D (d2 + c2 - t2) =
    (-d0 - D d2) + (-(c0-t0) - D (c2-t2))
  rw [map_sub,map_add,map_sub]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
