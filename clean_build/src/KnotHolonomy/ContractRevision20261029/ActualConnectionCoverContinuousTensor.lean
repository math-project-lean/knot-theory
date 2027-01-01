import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverFourierSobolev
import KnotHolonomy.ContractRevision20261021.ASDSetup
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierGluing
import KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The continuous full-cover connection tensor of the SAME original E21
configuration. Its H³ budget follows from the original order ≥ 4. The
first jet is not promoted to C¹; only the zero tensor is represented
continuously. The a.e. class is unchanged, and continuity fixes its axis
value uniquely. This supplies the connection side of the continuous
tangential weak-slice argument.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The original configuration, including its minimal order, already
supplies the full-source C⁰ representative of every zero-jet coefficient.
No smoothness or trace conclusion is added to the original inputs.
-/
theorem actualConnectionCover_coefficient_continuous_representative
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (index : Fin 1 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    ∃ f : Model 4 → ℝ, ContinuousOn f U ∧
      canonicalCoverScalarCoefficient S hS s 1 (S.order - 1) a 0 index out
        =ᵐ[volume.restrict U] f := by
  dsimp only
  have horder := hS.order_admissible
  exact nativeLocalFourierSobolev_continuous_representative _
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    _ 3 (by norm_num)
    (originalSobolev_canonicalCoverScalar_localFourierSobolev S hS
      (nativeOriginalComplementAnchor S.completion) s 1 (S.order - 1) a
      3 0 (by simp only [Fin.val_zero, zero_add]; omega) index out)

def actualConnectionCoverContinuousCoefficient
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (index : Fin 1 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    Model 4 → ℝ :=
  Classical.choose (actualConnectionCover_coefficient_continuous_representative
    S hS s a index out)

theorem actualConnectionCoverContinuousCoefficient_spec
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (index : Fin 1 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    ContinuousOn (actualConnectionCoverContinuousCoefficient S hS s a index out) U ∧
      canonicalCoverScalarCoefficient S hS s 1 (S.order - 1) a 0 index out
        =ᵐ[volume.restrict U]
          actualConnectionCoverContinuousCoefficient S hS s a index out :=
  Classical.choose_spec (actualConnectionCover_coefficient_continuous_representative
    S hS s a index out)

/-- A genuine multilinear tensor reconstructed from that one coefficient
family. It represents the SAME canonical connection zero jet.
-/
def actualConnectionCoverContinuousTensor
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
  nativeScalarChartModel AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (actualConnectionCoverContinuousCoefficient S hS s a) z

theorem actualConnectionCoverContinuousTensor_coefficient
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z : Model 4) (index : Fin 1 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr
      (actualConnectionCoverContinuousTensor S hS s a z
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) out =
      actualConnectionCoverContinuousCoefficient S hS s a index out z :=
  nativeScalarChartModel_coefficient AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (actualConnectionCoverContinuousCoefficient S hS s a) z index out

theorem actualConnectionCoverContinuousTensor_continuousOn
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    ContinuousOn (actualConnectionCoverContinuousTensor S hS s a)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  exact nativeScalarChartModel_continuousOn AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis _ _
    (fun index out => (actualConnectionCoverContinuousCoefficient_spec
      S hS s a index out).1)

theorem actualConnectionCoverContinuousTensor_ae
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    canonicalCoverTensor S hS s 1 (S.order - 1) a 0 =ᵐ[
      volume.restrict (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)]
        actualConnectionCoverContinuousTensor S hS s a := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ index out,
      canonicalCoverScalarCoefficient S hS s 1 (S.order - 1) a 0 index out z =
        actualConnectionCoverContinuousCoefficient S hS s a index out z :=
    ae_all_iff.mpr (fun index => ae_all_iff.mpr (fun out =>
      (actualConnectionCoverContinuousCoefficient_spec S hS s a index out).2))
  filter_upwards [hall] with z hz
  apply actualModelTensor_ext_basis
  intro index
  apply b.repr.injective
  ext out
  change canonicalCoverScalarCoefficient S hS s 1 (S.order - 1) a 0 index out z =
    b.repr (nativeScalarChartModel AdjointModel b
      (actualConnectionCoverContinuousCoefficient S hS s a) z
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) out
  rw [nativeScalarChartModel_coefficient]
  exact hz index out

/-- Any other continuous representative of this same original Sobolev
zero jet agrees at every full-source point, including the axis.
-/
theorem actualConnectionCoverContinuousTensor_unique
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hf : ContinuousOn f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hae : canonicalCoverTensor S hS s 1 (S.order - 1) a 0 =ᵐ[
      volume.restrict (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)] f) :
    EqOn (actualConnectionCoverContinuousTensor S hS s a) f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply MeasureTheory.Measure.eqOn_open_of_ae_eq
    ((actualConnectionCoverContinuousTensor_ae S hS s a).symm.trans hae)
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    (actualConnectionCoverContinuousTensor_continuousOn S hS s a) hf

#print axioms actualConnectionCover_coefficient_continuous_representative
#print axioms actualConnectionCoverContinuousTensor_ae
#print axioms actualConnectionCoverContinuousTensor_unique

end KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
end
