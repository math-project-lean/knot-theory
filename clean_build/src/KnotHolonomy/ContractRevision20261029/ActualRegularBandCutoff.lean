import KnotHolonomy.ContractRevision20261021.RegularWeightLogJetBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Auxiliary moving cutoffs for the EXACT accepted 03.06 call site, whose
Regular predicate is `(fun _ => True)` and whose two deltas are positive.
The original nonlinear configuration remains unweighted. Its admitted
profile is used only to construct an actual smooth full-axis scalar
cutoff. Exact physical end translation, already proved for the original
metric, supplies all-order scalar-jet identities for this same cutoff.
No conclusion is asserted for irreducible constant-weight ends.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndTranslation NativeEndPhysicalInverse NativeEndTranslationGeometry
open KnotHolonomy.ContractRevision20261021
open ScalarNativeJets ScalarJetAlgebra ScalarJetNormNaturality
open ActualEndLocalIsometry RegularWeightLogJetBounds AmbientScalarCompactBounds

/-- One numerical smooth band. Its plateau and support are constructed,
not additional conditions imposed on an original physical input. -/
def bandBump (M : ℝ) : ContDiffBump (-M-2 : ℝ) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

theorem bandBump_contDiff (M : ℝ) : ContDiff ℝ ∞ (bandBump M) :=
  (bandBump M).contDiff

theorem bandBump_support_bounds (M y : ℝ) (hy : y ∈ tsupport (bandBump M)) :
    -M-3 ≤ y ∧ y ≤ -M-1 := by
  rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hy
  change |y - (-M-2)| ≤ 1 at hy
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  constructor <;> linarith

theorem bandBump_center (M : ℝ) : bandBump M (-M-2) = 1 := by
  exact (bandBump M).one_of_mem_closedBall (by simp [bandBump])

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

/-- The cutoff is a literal scalar function of the same admitted profile.
It does not rescale or replace the original configuration. -/
def actualRegularBand (M c : ℝ) (q : ASDGeometry.Complement S.completion) : ℝ :=
  bandBump M (Real.log (phi q) + c)

include hphi

theorem actualRegularBand_contMDiff (M c : ℝ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (actualRegularBand S (phi := phi) M c) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact (bandBump_contDiff M).contMDiff.comp
    ((actualRegularWeight_log_contMDiff S hphi).add contMDiff_const)

/-- Its genuine full-source lift includes the axis and the original deck
law, derived directly from the given positive scalar lift. -/
theorem actualRegularBand_orbifoldScalar (M c : ℝ) :
    KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar S.bundle S.atlas
      (actualRegularBand S (phi := phi) M c) := by
  intro s
  obtain ⟨f,hf,hmatch,hdeck⟩ := actualRegularWeight_log_orbifoldScalar S hphi s
  refine ⟨fun z => bandBump M (f z+c),
    (bandBump_contDiff M).comp_contDiffOn (hf.add contDiffOn_const),?_,?_⟩
  · intro z
    exact congrArg (fun r => bandBump M (r+c)) (hmatch z)
  · intro k z hz
    exact congrArg (fun r => bandBump M (r+c)) (hdeck k z hz)

theorem actualRegularBand_center (M c : ℝ)
    (q : ASDGeometry.Complement S.completion)
    (hq : Real.log (phi q) + c = -M-2) :
    actualRegularBand S (phi := phi) M c q = 1 := by
  rw [actualRegularBand,hq,bandBump_center]

/-- Every native scalar jet vanishes when the actual band coordinate is
outside the bump's topological support. This is an actual locality proof. -/
theorem actualRegularBand_jetNorm_zero_of_notMem
    (M c : ℝ) (j : ℕ) (q : ASDGeometry.Complement S.completion)
    (hq : Real.log (phi q)+c ∉ tsupport (bandBump M)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    scalarJetNorm S.metricData.metric (actualRegularBand S (phi := phi) M c)
      (actualRegularBand_contMDiff S hphi M c) j q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let U : Set (ASDGeometry.Complement S.completion) :=
    {x | Real.log (phi x)+c ∉ tsupport (bandBump M)}
  have hU : IsOpen U := (isClosed_tsupport (bandBump M)).isOpen_compl.preimage
    (((actualRegularWeight_log_contMDiff S hphi).continuous).add continuous_const)
  have heq := scalarJet_congr_on_open S.metricData.metric
    (actualRegularBand S (phi := phi) M c) (fun _ => (0 : ℝ))
    (actualRegularBand_contMDiff S hphi M c) contMDiff_const U hU
    (fun x hx => by
      change bandBump M (Real.log (phi x)+c) = 0
      exact image_eq_zero_of_notMem_tsupport hx) j q hq
  have hn : scalarJetNorm S.metricData.metric (actualRegularBand S (phi := phi) M c)
      (actualRegularBand_contMDiff S hphi M c) j q =
      scalarJetNorm S.metricData.metric (fun _ => (0 : ℝ)) contMDiff_const j q := by
    unfold scalarJetNorm KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
    rw [heq]
  rw [hn]
  cases j with
  | zero => rw [scalarJetNorm_zero]; simp
  | succ j => exact scalarJetNorm_const_succ_zero S.metricData.metric 0 j q

/-- The same band is translated along the literal original end. The
shift uses that end's given positive delta; it is not a weight change. -/
theorem actualRegularBand_physicalTranslation
    (M : ℝ) (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ actualPhysicalEndTail S.completion side) :
    actualRegularBand S (phi := phi) M (delta side*c)
        (nativePhysicalEndTranslation S.completion side anchor c hc q) =
      actualRegularBand S (phi := phi) M 0 q := by
  unfold actualRegularBand
  rw [actualRegularWeight_log_physicalTranslation S hphi side anchor c hc q hq]
  congr 1
  simp [actualEndLogRate]

theorem actualRegularBand_scalarJetNorm_physicalTranslation
    (hS : S.GeometryConditions) (M : ℝ)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (j : ℕ) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ actualPhysicalEndTail S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    scalarJetNorm S.metricData.metric
      (actualRegularBand S (phi := phi) M (delta side*c))
      (actualRegularBand_contMDiff S hphi M (delta side*c)) j
      (nativePhysicalEndTranslation S.completion side anchor c hc q) =
    scalarJetNorm S.metricData.metric (actualRegularBand S (phi := phi) M 0)
      (actualRegularBand_contMDiff S hphi M 0) j q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hn := scalarJetNorm_pullback S.metricData.metric S.metricData.metric
    (nativePhysicalEndTranslation S.completion side anchor c hc)
    (actualPhysicalEndTail S.completion side)
    (actualPhysicalEndTail_isOpen S.completion side)
    (actualPhysicalEndTranslation_tail_contMDiffOn S.completion side anchor c hc)
    (fun x hx => actualPhysicalEndTranslation_isInvertible
      S.completion nu S.metricData hS.metric side anchor c hc x hx)
    (fun x hx => actualPhysicalEndTranslation_metric
      S.completion nu S.metricData hS.metric side anchor c hc x hx)
    (actualRegularBand S (phi := phi) M 0)
    (actualRegularBand S (phi := phi) M (delta side*c))
    (actualRegularBand_contMDiff S hphi M 0)
    (actualRegularBand_contMDiff S hphi M (delta side*c))
    (fun x hx => (actualRegularBand_physicalTranslation S hphi M side anchor c hc x hx).symm)
    j q hq
  exact hn.symm

#print axioms actualRegularBand_orbifoldScalar
#print axioms actualRegularBand_jetNorm_zero_of_notMem
#print axioms actualRegularBand_scalarJetNorm_physicalTranslation

end KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
end
