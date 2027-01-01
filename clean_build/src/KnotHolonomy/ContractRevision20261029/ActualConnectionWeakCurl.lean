import KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
import KnotHolonomy.ContractRevision20261029.ModelWeakCurlAlgebra
import KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
import KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverContinuousTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Convert

/-! The original weak connection has a continuous tangential curl made
from the SAME actual curvature. The weak identity below is derived from
the original canonical adjacent-jet tests. No trace, differentiability,
or curl identity is added to the physical input data. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualConnectionWeakCurl

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverPartials
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverContinuousTensor
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartials
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ModelWeakCurlAlgebra

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The continuous ordinary curl of the actual connection, calculated
from the already fixed actual normal curvature and original reference.
The reference, bracket, and B terms have their actual signs. -/
def actualConnectionContinuousCurlVector
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4) (z : Model 4) : AdjointModel :=
  let ei := EuclideanSpace.basisFun (Fin 4) ℝ i
  let ej := EuclideanSpace.basisFun (Fin 4) ℝ j
  let a := actualConnectionCoverContinuousTensor S hS s u.val
  let B := referenceCoverCoefficients S hS s
  (actualNormalCurvature S hS u s z ![ei,ej] -
      recoveredCoverTensor B z ![ei,ej] -
      actualCommutator SU2Model (a z (fun _ => ei)) (a z (fun _ => ej)) -
      B z ei (a z (fun _ => ej)) + B z ej (a z (fun _ => ei)))

def actualConnectionContinuousCurl
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (z : Model 4) : ℝ :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr
    (actualConnectionContinuousCurlVector S hS s u i j z) out

theorem actualConnectionContinuousCurlVector_continuousOn
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4) :
    ContinuousOn (actualConnectionContinuousCurlVector S hS s u i j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let ei := EuclideanSpace.basisFun (Fin 4) ℝ i
  let ej := EuclideanSpace.basisFun (Fin 4) ℝ j
  have ha := actualConnectionCoverContinuousTensor_continuousOn S hS s u.val
  have hF := actualCoverContinuousTensor_continuousOn S hS
    (nativeOriginalComplementAnchor S.completion) s u
  have hR := (referenceCoverTensor_contDiffOn S hS s).continuousOn
  have hB := (referenceCoverCoefficients_condition S hS s).1.continuousOn
  have hc : ContinuousOn (fun z => actualCommutator SU2Model
      (actualConnectionCoverContinuousTensor S hS s u.val z (fun _ => ei))
      (actualConnectionCoverContinuousTensor S hS s u.val z (fun _ => ej))) U :=
    ((commutatorContinuous SU2Model).continuous.comp_continuousOn
      (ha.eval_const (fun _ => ei))).clm_apply (ha.eval_const (fun _ => ej))
  exact (((((hF.eval_const ![ei,ej]).sub (hR.eval_const ![ei,ej])).sub hc).sub
        ((hB.clm_apply continuousOn_const).clm_apply (ha.eval_const (fun _ => ej)))).add
        ((hB.clm_apply continuousOn_const).clm_apply (ha.eval_const (fun _ => ei))))

theorem actualConnectionContinuousCurl_continuousOn
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    ContinuousOn (actualConnectionContinuousCurl S hS s u i j out)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  exact (KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.continuous.comp_continuousOn
      (actualConnectionContinuousCurlVector_continuousOn S hS s u i j)

/-- The continuous curl is the ordinary antisymmetric weak partial of
the SAME canonical zero/first pair, almost everywhere on the full cover.
This does not give a pointwise value to either individual first partial.
-/
theorem actualConnectionContinuousCurl_ae
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    actualConnectionContinuousCurl S hS s u i j out =ᵐ[
      volume.restrict (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)]
      (fun z =>
        canonicalCoverScalarPartial S hS s 1 (S.order - 1) u.val
          ⟨0, by have h := hS.order_admissible; omega⟩ i (fun _ => j) out z -
        canonicalCoverScalarPartial S hS s 1 (S.order - 1) u.val
          ⟨0, by have h := hS.order_admissible; omega⟩ j (fun _ => i) out z) := by
  have ha := actualConnectionCoverContinuousTensor_ae S hS s u.val
  have hF := actualCoverContinuousTensor_ae S hS
    (nativeOriginalComplementAnchor S.completion) s u
  filter_upwards [ha,hF] with z haz hFz
  unfold actualConnectionContinuousCurl actualConnectionContinuousCurlVector
  dsimp only
  change KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr
    (actualCoverContinuousTensor S hS (nativeOriginalComplementAnchor S.completion) s u z _ -
      _ - _ - _ + _) out = _
  rw [← hFz, ← haz, actualCoverCurvature_eq_canonical_polynomial]
  have hv := nativeModelWeakCurvature_partialCurl (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s)
    (canonicalCoverTensor S hS s 1 (S.order - 1) u.val 0)
    (canonicalCoverTensor S hS s 1 (S.order - 1) u.val
      ⟨1, by have h := hS.order_admissible; omega⟩)
    (recoveredCoverTensor (referenceCoverCoefficients S hS s)) z i j
  have hs := congrArg (fun T : AdjointModel =>
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr T out) hv.symm
  convert! hs using 1 <;>
    simp only [canonicalCoverScalarPartial, canonicalCoverTensorPartial,
      Fin.castSucc_mk, Fin.succ_mk, Fin.mk_zero, map_sub, Finsupp.sub_apply]
  rfl

/-- The same original weak configuration, with the SAME continuous
curvature-derived curl, satisfies the genuine full-cover distributional
equation. All displayed fields are fixed constructions from `S,hS,u`.
-/
theorem actualConnectionContinuousCurl_test_identity
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test)
    (hsub : tsupport test ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ z, actualConnectionContinuousCurl S hS s u i j out z * test z +
      actualConnectionCoverContinuousCoefficient S hS s u.val (fun _ => j) out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i) -
      actualConnectionCoverContinuousCoefficient S hS s u.val (fun _ => i) out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ j)) = 0 := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let q0 := nativeOriginalComplementAnchor S.completion
  let zero : Fin (S.order - 1) := ⟨0, by have h := hS.order_admissible; omega⟩
  let P (i j : Fin 4) := canonicalCoverScalarPartial S hS s 1 (S.order - 1)
    u.val zero i (fun _ => j) out
  let A (i : Fin 4) := canonicalCoverScalarCoefficient S hS s 1 (S.order - 1)
    u.val 0 (fun _ => i) out
  let D (i : Fin 4) := fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hP (i j : Fin 4) : Integrable (fun z => P i j z * test z) :=
    nativeLocalL2_testPairing_integrable U _
      (originalSobolev_canonicalCoverScalarPartial_locallyL2 S hS q0 s
        1 (S.order - 1) u.val zero i (fun _ => j) out)
      (tsupport test) hcompact.isCompact hsub test htest.continuous.continuousOn
      (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hD (i : Fin 4) : Continuous (D i) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDzero (i : Fin 4) (z : Model 4) (hz : z ∉ tsupport test) : D i z = 0 := by
    dsimp [D]
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
    rfl
  have hA (i j : Fin 4) : Integrable (fun z => A j z * D i z) :=
    nativeLocalL2_testPairing_integrable U _
      (originalSobolev_canonicalCoverScalar_locallyL2 S hS q0 s
        1 (S.order - 1) u.val 0 (fun _ => j) out)
      (tsupport test) hcompact.isCompact hsub (D i) (hD i).continuousOn
      (hDzero i)
  have hweak (i j : Fin 4) :
      (∫ z, P i j z * test z) = -(∫ z, A j z * D i z) :=
    originalSobolev_canonicalCoverScalar_test_identity S hS q0 s 1 (S.order - 1)
      u.val zero i (fun _ => j) out test htest hcompact hsub
  have hcAE := (ae_restrict_iff' (ASDGeometry.uniformizingSource_isOpen
    S.completion nu (S.atlas.charts s).chart).measurableSet).mp
      (actualConnectionContinuousCurl_ae S hS s u i j out)
  have haiAE := (ae_restrict_iff' (ASDGeometry.uniformizingSource_isOpen
    S.completion nu (S.atlas.charts s).chart).measurableSet).mp
      (actualConnectionCoverContinuousCoefficient_spec S hS s u.val (fun _ => i) out).2
  have hajAE := (ae_restrict_iff' (ASDGeometry.uniformizingSource_isOpen
    S.completion nu (S.atlas.charts s).chart).measurableSet).mp
      (actualConnectionCoverContinuousCoefficient_spec S hS s u.val (fun _ => j) out).2
  calc
    _ = ∫ z, (P i j z - P j i z) * test z + A j z * D i z - A i z * D j z := by
      apply integral_congr_ae
      filter_upwards [hcAE,haiAE,hajAE] with z hc hi hj
      by_cases hz : z ∈ tsupport test
      · rw [hc (hsub hz), ← hi (hsub hz), ← hj (hsub hz)]
        rfl
      · simp [D, image_eq_zero_of_notMem_tsupport hz,
          fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
    _ = 0 := by
      simp_rw [sub_mul]
      have hpp : Integrable (fun z => P i j z * test z - P j i z * test z) :=
        (hP i j).sub (hP j i)
      have hsum : Integrable (fun z => P i j z * test z - P j i z * test z + A j z * D i z) :=
        hpp.add (hA i j)
      rw [integral_sub hsum (hA j i),
        integral_add hpp (hA i j),
        integral_sub (hP i j) (hP j i), hweak i j, hweak j i]
      ring

#print axioms actualConnectionContinuousCurl_continuousOn
#print axioms actualConnectionContinuousCurl_ae
#print axioms actualConnectionContinuousCurl_test_identity

end KnotHolonomy.ContractRevision20261029.ActualConnectionWeakCurl
end
