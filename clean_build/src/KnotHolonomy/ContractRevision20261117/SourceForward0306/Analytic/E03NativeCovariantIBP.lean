import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeFiniteReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers NativeMollifiers
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
variable (R : NativeOrderedTensorData A V B q) (i : A.Chart) (w : Fin q → A.Model)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

/-- The literal colour and EACH tangent correction are removed with their
actual signs. This is a native covariant-coefficient expression, not an
assumed weak derivative or physical measure identity. -/
def nativeCovariantPrincipal (C : LocalConnectionCoefficients A V)
    (s : nativeChartStage R.toNativeLinearTransport i K) (v : A.Model) (x : A.Model) : NativeE 3 :=
  Geometry.GG37.nativeColour A V B i
    (orderedCovariantTensor C i (s.val.val i) x (Fin.cons v w) -
      C.coefficient i x v (s.val.val i x w) +
      tangentSlotDifferential i (s.val.val i x) (fun _ => C.christoffel i x v) w)

/-- The full-native compact stage itself supplies differentiability; no
ordinary/covariant dictionary equality is accepted as an input. -/
theorem nativeCovariantPrincipal_eq_derivative (C : LocalConnectionCoefficients A V)
    (s : nativeChartStage R.toNativeLinearTransport i K) (v : A.Model) (x : A.Model) :
    nativeCovariantPrincipal R i w K C s v x =
      fderiv ℝ (coefficientField R i w 1 K hK hKU s) x v := by
  have hT : ContDiff ℝ ∞ (s.val.val i) :=
    contDiff_of_compact_inside (A.domain_open i) hK hKU (s.val.val i)
      (NativeCompactCore.core_smooth s.val i) s.property.1
  let L := nativeColourReadout B i w
  have he : coefficientField R i w 1 K hK hKU s = fun y => L (s.val.val i y) := by
    funext y
    simp only [coefficientField_value, one_smul]
    rfl
  have hd := (L.hasFDerivAt.comp x (hT.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => L (s.val.val i y)) x = L.comp (fderiv ℝ (s.val.val i) x) at hd
  rw [he, hd]
  change Geometry.GG37.nativeColour A V B i (_ - _ + _) =
    Geometry.GG37.nativeColour A V B i ((fderiv ℝ (s.val.val i) x v) w)
  congr 1
  simp only [orderedCovariantTensor_apply, Fin.cons_zero, Fin.tail_cons]
  abel

include hK hKU in
/-- Actual flat full-chart volume IBP for the covariant residual. The native
physical measure/density readback is deliberately NOT asserted here. -/
theorem nativeCovariantPrincipal_volume_ibp (C : LocalConnectionCoefficients A V)
    (s : nativeChartStage R.toNativeLinearTransport i K) (v : A.Model)
    (φ : compactTests A.dimension 3) :
    (∫x, inner ℝ (nativeCovariantPrincipal R i w K C s v x) (φ.val x)) =
      -(∫x, inner ℝ (nativeColourReadout B i w (s.val.val i x))
        ((directionalCompactTest A.dimension 3 v φ).val x)) := by
  simp_rw [nativeCovariantPrincipal_eq_derivative R i w K hK hKU]
  simpa only [coefficientField_value, one_smul] using
    smooth_compact_directional_ibp A.dimension 3 (coefficientField R i w 1 K hK hKU s)
      (coefficientField_smooth R i w 1 K hK hKU s) v φ

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeCovariantPrincipal_eq_derivative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeCovariantPrincipal_volume_ibp
