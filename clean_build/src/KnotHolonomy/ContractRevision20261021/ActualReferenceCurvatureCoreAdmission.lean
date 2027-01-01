import KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
import KnotHolonomy.ContractRevision20261021.ActualReferenceEnergy
import KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
import KnotHolonomy.ContractRevision20261020.NativeOriginalTensorJetLocality

/-!
SOURCE ONLY. The SAME represented physical Fref belongs to the genuine NEW
orbifold-smooth finite-norm core at every finite order, under the original
geometric Raw and flat boundary. One original full-source lift gives its
actual deck law; native jet propagation gives every derivative lift; native
locality makes every derivative zero on the actual open flat tails. The
all-rank ambient compact-energy theorem then supplies the finite scalar
norms. NEW vector measurability is derived separately from actual smoothness.

The final solution wrapper uses exactly referenceCurvature S u, whose
representation was already recovered from that same genuine graph sequence.
No old vector MemLp, reverse density, new global energy assumption, new
reference connection, or independent curvature witness is introduced.
The two new intrinsic-norm helpers and compact-energy module remain separate
SOURCE ONLY dependencies until their exact native gates pass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualReferenceCurvatureCoreAdmission
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
open KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
open KnotHolonomy.ContractRevision20261020.NativeReferenceFlatEnds
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverCurvature
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
open KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualReferenceTensor (Fref : ASDClosedGraph.TwoForm S.bundle) :
    CovariantTensor S.bundle 2 := fun q => (Fref q).toContinuousMultilinearMap

theorem actualReferenceTensor_smooth
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.SmoothTensor AdjointModel (actualReferenceTensor S Fref) :=
  originalReferenceCurvature_smoothTensor S.bundle S.adjoint S.reference
    S.nativeAdjoint Fref hFref

include hS in
theorem actualReferenceTensor_orbifold
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    OrbifoldSmoothTensor S.bundle S.atlas 2 (actualReferenceTensor S Fref) := by
  intro s
  apply actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s)
    (actualReferenceTensor S Fref)
    (recoveredCoverTensor (referenceCoverCoefficients S hS s))
    (referenceCoverTensor_contDiffOn S hS s)
  intro z v
  exact recoveredReferenceCoverTensor_eq S.bundle (S.atlas.charts s) S.adjoint
    S.reference S.nativeAdjoint (referenceCoverCoefficients S hS s)
    (referenceCoverCoefficients_condition S hS s) Fref hFref z v

/-- Every value is the genuine native jet of the SAME represented Fref. -/
def actualReferenceTensorJet
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (j : ℕ) : CovariantTensor S.bundle (CovariantSobolev.tensorRank 2 j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 (actualReferenceTensor S Fref)
    (actualReferenceTensor_smooth S Fref hFref) j).val

theorem actualReferenceTensorJet_smooth
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.SmoothTensor AdjointModel (actualReferenceTensorJet S Fref hFref j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 (actualReferenceTensor S Fref)
    (actualReferenceTensor_smooth S Fref hFref) j).property

include hS in
theorem actualReferenceTensorJet_orbifold
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) (j : ℕ) :
    OrbifoldSmoothTensor S.bundle S.atlas (CovariantSobolev.tensorRank 2 j)
      (actualReferenceTensorJet S Fref hFref j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact originalSmoothTensorJet_orbifold S hS 2 (actualReferenceTensor S Fref)
    (actualReferenceTensor_smooth S Fref hFref)
    (actualReferenceTensor_orbifold S hS Fref hFref) j

include hS in
theorem actualReferenceTensor_zero_on_tail
    (hflat : S.BoundaryIsFlat) (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (q : ASDGeometry.Complement S.completion)
    (hq : 1 < actualAttachedTime d q.val) : actualReferenceTensor S Fref q = 0 := by
  have hzero : Fref q = 0 := by
    rcases nativeComplement_middle_or_exact_tail S.completion q with
      hmiddle | ⟨side,p,ht,hp,heq⟩
    · exact (not_lt_of_ge hmiddle hq).elim
    · apply originalReferenceCurvature_flatEnd S.bundle S.boundary S.reference hS.ends
        Fref hFref side (hflat side) q
      · change q.val ∈ range (ASDGeometry.openEndMap (d := d) side)
        exact ⟨p,congrArg Subtype.val heq.symm⟩
      · exact hq
  change (Fref q).toContinuousMultilinearMap = 0
  rw [hzero]
  rfl

include hS in
/-- All orders vanish on the SAME genuine open time tail by native locality,
not by differentiating an a.e. representative. -/
theorem actualReferenceTensorJet_zero_on_tail
    (hflat : S.BoundaryIsFlat) (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (j : ℕ) (q : ASDGeometry.Complement S.completion)
    (hq : 1 < actualAttachedTime d q.val) : actualReferenceTensorJet S Fref hFref j q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let U : Set (ASDGeometry.Complement S.completion) :=
    {x | 1 < actualAttachedTime d x.val}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((actualAttachedTime_continuous d).comp continuous_subtype_val)
  exact nativeSmoothTensorJet_zero_on_open AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis S.nativeAdjoint.property.1
    (actualReferenceTensor S Fref) (actualReferenceTensor_smooth S Fref hFref) U hU
    (fun x hx => actualReferenceTensor_zero_on_tail S hS hflat Fref hFref x hx) j q hq

include hS in
theorem actualReferenceTensorJet_scalarEnergy_integrable
    (hflat : S.BoundaryIsFlat) (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) (j : ℕ) :
    Integrable (actualOrbifoldTensorScalarEnergy S (actualReferenceTensorJet S Fref hFref j))
      S.measure := by
  have hf := actualOrbifoldTensorScalarEnergy_integrableOn_ambient_compact S hS
    (actualReferenceTensorJet S Fref hFref j)
    (actualReferenceTensorJet_orbifold S hS Fref hFref j)
    {p : Completion.Ambient d | actualAttachedTime d p ≤ 1}
    (nativeAttachedTime_sublevel_isCompact d 1)
    (actualReferenceTensorJet_smooth S Fref hFref j)
  apply hf.integrable_of_forall_notMem_eq_zero
  intro q hq
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hzero := actualReferenceTensorJet_zero_on_tail S hS hflat Fref hFref j q
    (lt_of_not_ge hq)
  change ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
    (actualReferenceTensorJet S Fref hFref j) q‖^2 = 0
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]
  rw [KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualWeightedTensor_norm_sq]
  simp [hzero]

include hS in
/-- NEW vector measurability is derived independently; only scalar energy is
provided by the compact/full-cover/tail argument. -/
theorem actualReferenceTensor_weightedJet_memLp
    (hflat : S.BoundaryIsFlat) (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) (actualReferenceTensor S Fref) j) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hm := rawAdjoint_unweightedJet_measurable S 2 (actualReferenceTensor S Fref)
    (actualReferenceTensor_smooth S Fref hFref) j
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have heq : KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) (actualReferenceTensor S Fref) j =
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (actualReferenceTensorJet S Fref hFref j) := by
    exact (nativeSmoothTensorJet_weighted_eq AdjointModel ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
      (actualReferenceTensor S Fref) (actualReferenceTensor_smooth S Fref hFref)
      (fun _ => 1) j).symm
  rw [heq]
  exact actualReferenceTensorJet_scalarEnergy_integrable S hS hflat Fref hFref j

/-- The SAME Fref itself, with its genuine all-order NEW finite norms and
actual full-cover deck law, is a core element. No density theorem is used. -/
def actualReferenceCurvatureCore
    (hflat : S.BoundaryIsFlat) (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) (k : ℕ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact ⟨⟨actualReferenceTensor S Fref, actualReferenceTensor_smooth S Fref hFref,
    fun j => actualReferenceTensor_weightedJet_memLp S hS hflat Fref hFref j.val⟩,
    actualReferenceTensor_orbifold S hS Fref hFref⟩

theorem actualReferenceCurvatureCore_value
    (hflat : S.BoundaryIsFlat) (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) (k : ℕ) :
    (actualReferenceCurvatureCore S hS hflat Fref hFref k).val.val =
      actualReferenceTensor S Fref := rfl

/-- The original solution supplies its own reference representation; the
existing Abelian boundary supplies flatness. No new input condition is added. -/
def actualSolutionReferenceCurvatureCore
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) (k : ℕ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k :=
  actualReferenceCurvatureCore S hS (fun side => (hAbelian side).1)
    (referenceCurvature S u) (referenceCurvature_represents S u) k

theorem actualSolutionReferenceCurvatureCore_value
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) (k : ℕ) :
    (actualSolutionReferenceCurvatureCore S hS hAbelian u k).val.val =
      (fun q => (referenceCurvature S u q).toContinuousMultilinearMap) := rfl

#print axioms actualReferenceTensor_smooth
#print axioms actualReferenceTensor_orbifold
#print axioms actualReferenceTensorJet_smooth
#print axioms actualReferenceTensorJet_orbifold
#print axioms actualReferenceTensor_zero_on_tail
#print axioms actualReferenceTensorJet_zero_on_tail
#print axioms actualReferenceTensorJet_scalarEnergy_integrable
#print axioms actualReferenceTensor_weightedJet_memLp
#print axioms actualReferenceCurvatureCore_value
#print axioms actualSolutionReferenceCurvatureCore_value
end KnotHolonomy.ContractRevision20261021.ActualReferenceCurvatureCoreAdmission
