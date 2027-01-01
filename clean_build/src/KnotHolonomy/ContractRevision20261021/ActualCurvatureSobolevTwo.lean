import KnotHolonomy.ContractRevision20261021.CorePhysicalEmbedding
import KnotHolonomy.ContractRevision20261021.SobolevOrderRestriction
import KnotHolonomy.ContractRevision20261021.CompletedDerivative
import KnotHolonomy.ContractRevision20261021.CompletedAlternation
import KnotHolonomy.ContractRevision20261021.CompletedBracket
import KnotHolonomy.ContractRevision20261021.ActualReferenceCurvatureCoreAdmission
import KnotHolonomy.ContractRevision20261021.PhysicalCurvatureUniqueness

/-!
The already fixed actualCurvature of the SAME original solution
has one global E21 H2 representative. The configuration supplies H3 by literal
restriction of its same finite jet array (original order >= 4). Its SAME
physical background supplies both bracket inputs. The reference curvature is
the solution's existing referenceCurvature, admitted to the actual core by
full-cover and exact-tail arguments. No new energy, Sobolev, density, or
curvature witness assumption is added.

The derivative of the restricted array is used internally in the physical
polynomial. The genuine curvature uniqueness theorem identifies that
polynomial a.e. with the fixed actualCurvature before the final output is
returned. The theorem does not select an independent final F or Omega.

This is an intermediate global H2 theorem, not the full 03.06 conclusion,
weighted end decay, a two-dimensional trace estimate, or Fredholmness.
This overlay retains every original hypothesis and conclusion; its only
proof repair makes multilinear extensionality explicit before evaluating
the original physical polynomial. Native status is recorded separately.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureSobolevTwo
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.CorePhysicalEmbedding
open KnotHolonomy.ContractRevision20261021.SobolevOrderRestriction
open KnotHolonomy.ContractRevision20261021.CompletedDerivative
open KnotHolonomy.ContractRevision20261021.CompletedAlternation
open KnotHolonomy.ContractRevision20261021.CompletedBracket
open KnotHolonomy.ContractRevision20261021.ActualReferenceCurvatureCoreAdmission
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.PhysicalCurvatureUniqueness

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Exact physical polynomial, without any coefficient or smoothness premise. -/
theorem actualWeakCurvature_tensor_eq
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (da : ASDAdjoint.CovariantTensor S.bundle 2)
    (Fref : ASDClosedGraph.TwoForm S.bundle) :
    (fun q => (actualWeakCurvature S.bundle a da Fref q).toContinuousMultilinearMap) =
      (fun q => (Fref q).toContinuousMultilinearMap +
        (nativeTensorExteriorOutput S.bundle da q).toContinuousMultilinearMap +
        nativeTensorCommutator S.bundle a a q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  change Fref q v + antisymmetricDerivative (S.bundle.Fiber q) (da q) v +
      connectionCommutator (S.bundle.Fiber q) (a q) v =
    Fref q v + antisymmetricDerivative (S.bundle.Fiber q) (da q) v +
      nativeTensorCommutator S.bundle a a q v
  apply congrArg (fun z => Fref q v + antisymmetricDerivative (S.bundle.Fiber q) (da q) v + z)
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, connectionCommutator_apply, nativeTensorCommutator_apply]
  apply congrArg₂ (actualCommutator (S.bundle.Fiber q))
  · apply congrArg (a q)
    ext i
    fin_cases i
    rfl
  · apply congrArg (a q)
    ext i
    fin_cases i
    rfl

include hS in
/-- One global H2 element represents the fixed actual curvature of this same
solution on every original geometric Raw with its existing Abelian ends. -/
theorem actualCurvature_exists_same_sobolev_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∃ w : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 2,
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1) w
        (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h3 : 3 ≤ S.order - 1 := by
    have hm := hS.order_admissible
    omega
  let a := canonicalBackground S hS u.val
  have ha : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1) (fun _ => 1) u.val a :=
    canonicalBackground_realizes S hS u.val
  let u3 := sobolevOrderRestriction S 1 3 (S.order-1) h3 u.val
  have ha3 : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 3 (fun _ => 1) u3 a :=
    (sobolevOrderRestriction_physical_iff S 1 3 (S.order-1) h3 u.val (fun _ => 1) a).mpr ha
  let u2 := sobolevOrderRestriction S 1 2 3 (by omega) u3
  have ha2 : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 2 (fun _ => 1) u2 a :=
    (sobolevOrderRestriction_physical_iff S 1 2 3 (by omega) u3 (fun _ => 1) a).mpr ha3
  let da := (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
    1 3 u3).val ⟨1, by omega⟩
  obtain ⟨vD,hD,hda,_⟩ :=
    originalSobolevDerivative_exists_physical_weak_bound S hS 1 2 u3 a ha3
  change PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1) vD da at hD
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.WeakCovariantDerivative
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    coefficientBasis a da at hda
  obtain ⟨vAlt,hAlt,_⟩ := originalSobolevExterior_exists_bound S 2 vD da hD
  obtain ⟨_C,_hC,hbracket⟩ := originalCompletedBracket_exists_bound S hS 1 1 2 (by omega)
  obtain ⟨vBracket,hBracket,_⟩ := hbracket u2 u3 a a ha2 ha3
  let cRef := actualSolutionReferenceCurvatureCore S hS hAbelian u 2
  let vRef := coreSobolev S 2 2 cRef
  have hRef := coreSobolev_physical S 2 2 cRef
  change PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1) vRef
    (fun q => (referenceCurvature S u q).toContinuousMultilinearMap) at hRef
  let vRA := revisedSobolevAdd S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 2 vRef vAlt
  have hRA := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1) vRef vAlt
    (fun q => (referenceCurvature S u q).toContinuousMultilinearMap)
    (fun q => (nativeTensorExteriorOutput S.bundle da q).toContinuousMultilinearMap) hRef hAlt
  let w := revisedSobolevAdd S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 2 vRA vBracket
  have hw := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1) vRA vBracket
    (fun q => (referenceCurvature S u q).toContinuousMultilinearMap +
      (nativeTensorExteriorOutput S.bundle da q).toContinuousMultilinearMap)
    (nativeTensorCommutator S.bundle a a) hRA hBracket
  let Fsame := actualWeakCurvature S.bundle a da (referenceCurvature S u)
  have hpoly := actualWeakCurvature_tensor_eq S a da (referenceCurvature S u)
  rw [← hpoly] at hw
  have hFsame : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalCurvatureRepresents
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val Fsame :=
    ⟨a,da,referenceCurvature S u,ha,hda,referenceCurvature_represents S u,
      actualWeakCurvature_identity S.bundle S.measure a da (referenceCurvature S u)⟩
  have heq := originalCurvatureRepresents_ae_unique S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order hS.volume u.val
    Fsame (actualCurvature S hS u) hFsame (actualCurvature_represents S hS u)
  refine ⟨w,originalPhysical_congr S 2 2 (fun _ => 1) w
    (fun q => (Fsame q).toContinuousMultilinearMap)
    (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap) hw ?_⟩
  filter_upwards [heq] with q hq
  exact congrArg (fun F => F.toContinuousMultilinearMap) hq

#print axioms actualWeakCurvature_tensor_eq
#print axioms actualCurvature_exists_same_sobolev_two
end KnotHolonomy.ContractRevision20261021.ActualCurvatureSobolevTwo
