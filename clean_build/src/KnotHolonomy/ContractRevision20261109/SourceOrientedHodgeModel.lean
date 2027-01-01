import KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport

/-! A pointwise four-dimensional Hodge formula on arbitrary actual tangent
spaces. The signed metric density and the original six-pair convention are
explicit. The original hodgeAt is proved equal to this formula. No cap is
treated as a disk Completion, and no Sobolev or cap analytic model is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open SourceActualEndHodgeTransport

section Finite
variable {E F V W : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def basisPair (b : Module.Basis (Fin 4) ℝ E) (k : Fin 6) :
    E [⋀^Fin 2]→L[ℝ] ℝ :=
  realCovectorWedge (b.coord (ASDGeometry.pairFirst k)).toContinuousLinearMap
    (b.coord (ASDGeometry.pairSecond k)).toContinuousLinearMap

theorem basisPair_frame (b : Module.Basis (Fin 4) ℝ E) (l k : Fin 6) :
    basisPair b l ![b (ASDGeometry.pairFirst k),b (ASDGeometry.pairSecond k)] =
      if l=k then 1 else 0 := by
  rw [basisPair,realCovectorWedge_apply]
  fin_cases l <;> fin_cases k <;>
    simp [ASDGeometry.pairFirst,ASDGeometry.pairSecond,Module.Basis.coord_apply]

/-- The genuine alternating form reconstructed from its six actual basis values. -/
def formOfCoefficients (b : Module.Basis (Fin 4) ℝ E) (c : Fin 6 → V) :
    E [⋀^Fin 2]→L[ℝ] V :=
  ∑ k : Fin 6,(basisPair b k).smulRight (c k)

theorem formOfCoefficients_readback (b : Module.Basis (Fin 4) ℝ E) (c : Fin 6 → V) :
    actualTwoFormFrameCoefficient (formOfCoefficients b c) b = c := by
  funext k
  simp [actualTwoFormFrameCoefficient,formOfCoefficients,
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smulRight_apply,basisPair_frame]

theorem formOfCoefficients_coefficients (b : Module.Basis (Fin 4) ℝ E)
    (A : E [⋀^Fin 2]→L[ℝ] V) :
    formOfCoefficients b (actualTwoFormFrameCoefficient A b)=A :=
  actualTwoFormFrameCoefficient_injective b _ _ (formOfCoefficients_readback b _)

def orientedHodge (b : Module.Basis (Fin 4) ℝ E)
    (Q : LinearMap.BilinForm ℝ E) (orientation : E [⋀^Fin 4]→L[ℝ] ℝ)
    (A : E [⋀^Fin 2]→L[ℝ] V) : E [⋀^Fin 2]→L[ℝ] V :=
  formOfCoefficients b (fun k =>
    (nativeScalarOrientationSign (orientation b) * Real.sqrt (Q.toMatrix b).det) •
      actualTwoFormCoefficientHodge
        (actualTwoFormCoefficientPullback (Q.toMatrix b)⁻¹
          (actualTwoFormFrameCoefficient A b)) k)

theorem orientedHodge_coefficients (b : Module.Basis (Fin 4) ℝ E)
    (Q : LinearMap.BilinForm ℝ E) (orientation : E [⋀^Fin 4]→L[ℝ] ℝ)
    (A : E [⋀^Fin 2]→L[ℝ] V) :
    actualTwoFormFrameCoefficient (orientedHodge b Q orientation A) b =
      fun k => (nativeScalarOrientationSign (orientation b)*Real.sqrt (Q.toMatrix b).det) •
        actualTwoFormCoefficientHodge
          (actualTwoFormCoefficientPullback (Q.toMatrix b)⁻¹
            (actualTwoFormFrameCoefficient A b)) k :=
  formOfCoefficients_readback b _

theorem coefficientPullback_linear (R : Matrix (Fin 4) (Fin 4) ℝ)
    (c : Fin 6 → V) (J : V →L[ℝ] W) :
    actualTwoFormCoefficientPullback R (fun k => J (c k)) =
      fun k => J (actualTwoFormCoefficientPullback R c k) := by
  funext k
  simp only [actualTwoFormCoefficientPullback,map_sum,map_smul]

/-- Naturality follows from the actual tangent metric and orientation.
Only the positivity comparison of the actual top forms is required; their
normalizations need not coincide. The fibre map is literal and arbitrary. -/
theorem orientedHodge_pullback (b : Module.Basis (Fin 4) ℝ E)
    (D : E ≃L[ℝ] F) (J : V →L[ℝ] W)
    (Q : LinearMap.BilinForm ℝ E) (R : LinearMap.BilinForm ℝ F)
    (oE : E [⋀^Fin 4]→L[ℝ] ℝ) (oF : F [⋀^Fin 4]→L[ℝ] ℝ)
    (hQ : ∀ v w,Q v w=R (D v) (D w))
    (ho : 0<oE b ↔ 0<oF (b.map D.toLinearEquiv))
    (A : F [⋀^Fin 2]→L[ℝ] V) :
    orientedHodge b Q oE
      (J.compContinuousAlternatingMap (A.compContinuousLinearMap D.toContinuousLinearMap)) =
    J.compContinuousAlternatingMap
      ((orientedHodge (b.map D.toLinearEquiv) R oF A).compContinuousLinearMap
        D.toContinuousLinearMap) := by
  let c := b.map D.toLinearEquiv
  have hGram : Q.toMatrix b=R.toMatrix c := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
    exact hQ (b i) (b j)
  have hsign : nativeScalarOrientationSign (oE b)=nativeScalarOrientationSign (oF c) := by
    simp only [nativeScalarOrientationSign,ho]
    rfl
  have hD (i : Fin 4) : D.toContinuousLinearMap (b i)=c i := rfl
  apply actualTwoFormFrameCoefficient_injective b
  rw [orientedHodge_coefficients,
    actualTwoFormFrameCoefficient_pullback A D.toContinuousLinearMap J b c hD,
    actualTwoFormFrameCoefficient_pullback _ D.toContinuousLinearMap J b c hD,
    orientedHodge_coefficients,hGram,hsign,coefficientPullback_linear]
  funext k
  rw [map_smul]
  rfl
end Finite

section Original
variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact identification with the original SOURCE Hodge, in every actual
basis and with its original signed volume. No new convention is substituted. -/
theorem original_hodgeAt_eq_orientedHodge (q : ASDGeometry.Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V) :
    ASDGeometry.hodgeAt G g q A =
      orientedHodge b (actualMetricBilinear g q) (ASDGeometry.orientationForm G q) A := by
  letI := G.ambientCharts;letI := G.ambientManifold
  apply actualTwoFormFrameCoefficient_injective b
  rw [nativeHodgeAt_basisCoefficients,nativeHodgeBasisVolume_eq_signedDensity,
    orientedHodge_coefficients]

theorem original_orientedHodge_basis_independent (q : ASDGeometry.Complement G)
    (b c : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V) :
    orientedHodge b (actualMetricBilinear g q) (ASDGeometry.orientationForm G q) A =
      orientedHodge c (actualMetricBilinear g q) (ASDGeometry.orientationForm G q) A :=
  (original_hodgeAt_eq_orientedHodge G g q b A).symm.trans
    (original_hodgeAt_eq_orientedHodge G g q c A)
end Original
end KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
