import KnotHolonomy.ContractRevision20261029.ActualElectricNativeMaximal
import KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldBound
import KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore

/-!
Each SAME original orbifold curvature-core slice has a genuine bounded
physical electric value.  The ambient spatial slice is compact; the deleted
complement is not.  The bound follows from the existing local full-cover
tensor bound and the original physical product-frame readout.

The resulting cutoffs below are elements of the literal native compact
smooth Hessian core.  This does not yet assert convergence of their Hessian
outputs or membership of the uncut slice in the closed minimal graph.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualElectricCoreSliceBound
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261029.ActualTensorElectricSlice
open KnotHolonomy.ContractRevision20261029.ActualEndTensorReadout
open KnotHolonomy.ContractRevision20261029.ActualElectricNativeSliceCore
open KnotHolonomy.ContractRevision20261029.ActualElectricNativeMaximal
open KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldBound
open KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore

private theorem electricFourNorm_le_sum (v : RealForm) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have he : v = ∑ i, PiLp.single 2 i (v i) := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sum,PiLp.ofLp_single,Finset.univ_sum_single]
  calc
    ‖v‖ = ‖∑ i, PiLp.single 2 i (v i)‖ := congrArg norm he
    _ ≤ ∑ i, ‖PiLp.single (β := fun _ : Fin 4 => HilbertSU2) 2 i (v i)‖ :=
      norm_sum_le Finset.univ _
    _ = _ := by simp only [PiLp.norm_single]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
set_option backward.isDefEq.respectTransparency true in
theorem actualCoreElectricSlice_coefficient_bound
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Complement (ASDGeometry.endKnot (K := K) side),
      ‖fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (smoothNativeField _ (0,actualTensorElectricSmoothSlice S b.val.val b.val.property.1 side t)) x‖ ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let L : Set (Completion.Ambient d) :=
    range (fun x : UnitS3 => ASDGeometry.openEndMap (d := d) side (x,t))
  have hL : IsCompact L := isCompact_range
    ((actualOpenEnd_isOpenEmbedding S.completion side).continuous.comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨B,hB,hbound⟩ := locallyBoundedAlongComplement_compact_bound S
    (actualOrbifoldTensorScalarEnergy S b.val.val)
    (actualOrbifoldTensorScalarEnergy_locallyBoundedAlongComplement S hS
      b.val.val b.property b.val.property.1) L hL
  refine ⟨64 * (B+1),by positivity,?_⟩
  intro x
  let q := nativeProductEndPoint S.completion side (x,t)
  let N := ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val q‖
  have hN : 0 ≤ N := norm_nonneg _
  have hNsq : N^2 ≤ B := hbound q ⟨x.val,rfl⟩
  have hNle : N ≤ B+1 := by nlinarith [sq_nonneg (N-1)]
  have hcomp (i : Fin 3) :
      ‖actualElectricCoreReadout S hS b z0 side (Sum.inl i) (x,t)‖ ≤ 16 * (B+1) := by
    have h := actualEndTensorComponent_norm_le S hS b.val.val z0 side ![0,i.succ] (x,t) ht
    change ‖actualEndTensorComponent S b.val.val z0 side ![0,i.succ] (x,t)‖ ≤ _
    have h' : ‖actualEndTensorComponent S b.val.val z0 side ![0,i.succ] (x,t)‖ ≤ 16*N := by
      simpa only [show ((4^2 : ℕ) : ℝ) = 16 by norm_num] using h
    exact h'.trans (mul_le_mul_of_nonneg_left hNle (by norm_num))
  have hcoord (j : Fin 4) :
      ‖fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (smoothNativeField _ (0,actualTensorElectricSmoothSlice S b.val.val b.val.property.1 side t)) x j‖
        ≤ 16 * (B+1) := by
    rw [actualCoreNativeElectricField_coordinate S hS b z0 side t x j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cases_zero,norm_zero]
      positivity
    · exact hcomp i
  calc
    _ ≤ ∑ j : Fin 4, ‖fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (smoothNativeField _ (0,actualTensorElectricSmoothSlice S b.val.val b.val.property.1 side t)) x j‖ :=
      electricFourNorm_le_sum _
    _ ≤ ∑ _j : Fin 4, 16*(B+1) := by
      apply Finset.sum_le_sum
      intro j _
      exact hcoord j
    _ = 64*(B+1) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      ring

/-- Explicit approximants for the SAME b used in the original simultaneous
seven-component slice approximation.  The scalar entry remains exactly zero. -/
def actualCoreElectricCesaroCore
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) (n : ℕ) :
    nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 :=
  nativeConeCesaroCore _ (nu : ℝ) z0
    (0,actualTensorElectricSmoothSlice S b.val.val b.val.property.1 side t) n

theorem actualCoreElectricCesaroCore_graph
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) (n : ℕ) :
    (nativeCompactCoreValueMap _ (Nat.cast_pos.mpr hS.metric.1) z0
        (actualCoreElectricCesaroCore S b z0 side t n),
      nativeCompactCoreHessianMap _ (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
        (actualCoreElectricCesaroCore S b z0 side t n)) ∈
      (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).graph :=
  nativeCompactCoreGraphMap_mem_closedGraph _ (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 _

#print axioms actualCoreElectricSlice_coefficient_bound
#print axioms actualCoreElectricCesaroCore_graph
end KnotHolonomy.ContractRevision20261030.ActualElectricCoreSliceBound
