import KnotHolonomy.ContractRevision20261020.NativeTensorFourierAlgebra
import KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutator

/-! Local Fourier regularity of the SAME actual alternating curvature
is obtained from its literal reference, antisymmetric derivative and
actual bracket tensors. Every equality is in the original tensor fiber. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeWeakCurvatureConstruction NativeCurvatureCoefficientPolynomial NativeMetricCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {dim : ℕ} (basis : Module.Basis (Fin dim) ℝ AdjointModel)

/-- An exact equality of actual continuous multilinear tensor fields,
with the same reference and same input/first-derivative tensors. -/
theorem actualWeakCurvature_toTensor
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) :
    (fun q => (actualWeakCurvature E a da Fref q).toContinuousMultilinearMap) =
      ((fun q => (Fref q).toContinuousMultilinearMap) +
        (da-nativeTensorReindex (Equiv.swap (0 : Fin 2) 1) da)) +
        nativeTensorCommutator E a a := by
  letI := G.ambientCharts; letI := G.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have hl : (fun i : Fin 1 => v (Fin.castAdd 1 i)) = (fun _ : Fin 1 => v 0) := by
    funext i
    fin_cases i
    rfl
  have hr : (fun i : Fin 1 => v (Fin.natAdd 1 i)) = (fun _ : Fin 1 => v 1) := by
    funext i
    fin_cases i
    rfl
  change actualWeakCurvature E a da Fref q v =
    Fref q v + (da q v-da q (v ∘ Equiv.swap (0 : Fin 2) 1)) +
      actualCommutator (E.Fiber q) (a q (fun i => v (Fin.castAdd 1 i)))
        (a q (fun i => v (Fin.natAdd 1 i)))
  rw [actualWeakCurvature_tuple E a da Fref q v,hl,hr]

theorem nativeAdjointTensor_sub_localFourierSobolev {p : ℕ}
    (a b : ASDAdjoint.CovariantTensor E p) (q : ASDGeometry.Complement G) (s : ℝ) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : ∀ index out, nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis a q index out) s)
      (hb : ∀ index out, nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis b q index out) s),
      ∀ index out, nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (a-b) q index out) s := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb index out
  have heq : tensorCoefficient AdjointModel basis a q index out - tensorCoefficient AdjointModel basis b q index out
      =ᵐ[volume.restrict (chartDomain AdjointModel (V := Fiber E) q)]
        tensorCoefficient AdjointModel basis (a-b) q index out := by
    filter_upwards [ae_restrict_mem (nativeWeakChartDomain_isOpen AdjointModel (V := Fiber E) q).measurableSet]
      with z hz
    exact (actualTensorCoefficient_sub AdjointModel basis q z hz a b index out).symm
  exact nativeLocalFourierSobolev_of_ae_eq
    (nativeLocalFourierSobolev_sub (ha index out) (hb index out)) heq

/-- Regularity is proved for the literal same curvature polynomial;
the original alternating object is retained throughout. -/
theorem actualWeakCurvature_localFourierSobolev
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (s : ℝ) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hFref : ∀ index out, nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (fun x => (Fref x).toContinuousMultilinearMap) q index out) s)
      (hda : ∀ index out, nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis da q index out) s)
      (hbracket : ∀ index out, nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (nativeTensorCommutator E a a) q index out) s),
      ∀ index out, nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis
          (fun x => (actualWeakCurvature E a da Fref x).toContinuousMultilinearMap) q index out) s := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hFref hda hbracket
  rw [actualWeakCurvature_toTensor E a da Fref]
  apply nativeTensorCoefficient_add_localFourierSobolev AdjointModel basis _ _ q s
  · apply nativeTensorCoefficient_add_localFourierSobolev AdjointModel basis _ _ q s hFref
    exact nativeAdjointTensor_sub_localFourierSobolev E J basis da
      (nativeTensorReindex (Equiv.swap (0 : Fin 2) 1) da) q s hda
      (nativeTensorCoefficient_reindex_localFourierSobolev AdjointModel basis
        (Equiv.swap (0 : Fin 2) 1) da q s hda)
  · exact hbracket

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
