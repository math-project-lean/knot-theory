import KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
import KnotHolonomy.ContractRevision20261020.NativeCanonicalSolutionCurvature
import KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial

/-! One full-cover curvature polynomial, fixed by the SAME original
zero and first canonical jets and the SAME reference-cover connection.
At every off-axis point it is exactly the pullback of the SAME original
canonical curvature, on every actual tangent tuple. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCanonicalNormalTensor NativeModelCurvaturePolynomial
open NativeCoverCoefficientCurvature NativeReferenceCoverCurvature NativeOrbifoldCommutator
open NativeOriginalSolutionCurvature NativeCanonicalSolutionCurvature
open NativeWeakCurvatureConstruction NativeCurvatureCoefficientPolynomial

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCanonicalCoverCurvatureMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCanonicalCoverCurvatureBorel :
    BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def nativeCanonicalCoverCurvature (s : Completion.Surface d) (m : ℕ) (hm : 2 ≤ m)
    (u : ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  nativeModelWeakCurvature
    (nativeCanonicalCoverJet S s 1 (m-1) u.val.val 0)
    (nativeCanonicalCoverJet S s 1 (m-1) u.val.val ⟨1,by omega⟩)
    (recoveredCoverTensor (referenceCoverCoefficients S hS s))

/-- Exact all-tuples identification. No null-set modification, new
physical representative or alternative curvature is used off the axis. -/
theorem nativeCanonicalCoverCurvature_offAxis
    (s : Completion.Surface d) (m : ℕ) (hm : 2 ≤ m)
    (u : ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin 2 → Model 4),
      nativeCanonicalCoverCurvature S hS s m hm u z.val v =
        (S.atlas.charts s).fiberIsometry z
          (canonicalOriginalSolutionCurvature S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint hS.volume m hm u
            (coverPoint nu (S.atlas.charts s).chart z)
            (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro z v
  let q := coverPoint nu (S.atlas.charts s).chart z
  let a := originalPhysicalRepresentative S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint m u.val
  let da := canonicalOriginalFirstTensor S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint hS.volume m hm u.val
  let Fref := referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint m u
  let aC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
    nativeCanonicalCoverJet S s 1 (m-1) u.val.val 0
  let dC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
    nativeCanonicalCoverJet S s 1 (m-1) u.val.val ⟨1,by omega⟩
  have ha (w : Fin 1 → Model 4) : aC z.val w =
      (S.atlas.charts s).fiberIsometry z
        (a q (fun l => coverTangent nu (S.atlas.charts s).chart z (w l))) :=
    nativeCanonicalCoverJet_offAxis S s 1 (m-1) u.val.val 0 z w
  have hd (w : Fin 2 → Model 4) : dC z.val w =
      (S.atlas.charts s).fiberIsometry z
        (da q (fun l => coverTangent nu (S.atlas.charts s).chart z (w l))) :=
    nativeCanonicalCoverJet_offAxis S s 1 (m-1) u.val.val ⟨1,by omega⟩ z w
  have hFref : recoveredCoverTensor (referenceCoverCoefficients S hS s) z.val v =
      (S.atlas.charts s).fiberIsometry z
        (Fref q (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) :=
    recoveredReferenceCoverTensor_eq S.bundle (S.atlas.charts s) S.adjoint S.reference
      S.nativeAdjoint (referenceCoverCoefficients S hS s)
      (referenceCoverCoefficients_condition S hS s) Fref
      (referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m u) z v
  change nativeModelWeakCurvature aC dC
      (recoveredCoverTensor (referenceCoverCoefficients S hS s)) z.val v =
    (S.atlas.charts s).fiberIsometry z
      (actualWeakCurvature S.bundle a da Fref q
        (fun l => coverTangent nu (S.atlas.charts s).chart z (v l)))
  let I : AdjointFiber (S.bundle.Fiber q) →L[ℝ] AdjointModel :=
    ((S.atlas.charts s).fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap
  let vP : Fin 2 → TangentSpace (𝓡 4) q :=
    fun l => coverTangent nu (S.atlas.charts s).chart z (v l)
  let A0 : AdjointFiber (S.bundle.Fiber q) := a q (fun _ => vP 0)
  let A1 : AdjointFiber (S.bundle.Fiber q) := a q (fun _ => vP 1)
  have hbr : actualCommutator ASDSectors.SU2Model (I A0) (I A1) =
      I (actualCommutator (S.bundle.Fiber q) A0 A1) :=
    (orbifold_actualCommutator S.bundle (S.atlas.charts s) z A0 A1).symm
  rw [nativeModelWeakCurvature_apply, hFref, hd, hd, ha, ha]
  change I (Fref q vP)+(I (da q vP)-I (da q (vP ∘ Equiv.swap (0 : Fin 2) 1)))+
    actualCommutator ASDSectors.SU2Model (I A0) (I A1) =
      I (actualWeakCurvature S.bundle a da Fref q vP)
  rw [hbr,actualWeakCurvature_tuple S.bundle a da Fref q,map_add,map_add,map_sub]

end KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvature
