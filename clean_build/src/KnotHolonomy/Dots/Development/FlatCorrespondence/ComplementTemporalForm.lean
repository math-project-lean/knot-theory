import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyTemporalRegularity
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPartition
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPathChoices

/-! Actual complement temporal coefficients, with the smooth spatial
partition and reference paths constructed from existing genuine geometry. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- One genuine subordinate spatial partition, kept fixed over all parameters. -/
def complementTemporalPartition (K : Representative) :
    SmoothPartitionOfUnity (Complement K) (𝓡 3) (Complement K) univ :=
  (complement_exists_smoothPartition K (complementSimplyConnectedOpenCover K)).choose

theorem complementTemporalPartition_subordinate (K : Representative) :
    (complementTemporalPartition K).IsSubordinate (complementSimplyConnectedOpenCover K).baseSet :=
  (complement_exists_smoothPartition K (complementSimplyConnectedOpenCover K)).choose_spec

variable (K : Representative) (b : Complement K)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  (J : ModelWithCorners ℝ E H)
  (ρ : T → (FundamentalGroup (Complement K) b →* SU2))
local instance temporalComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The actual temporal coefficients use the genuine complement cover,
proved global reference paths and constructed smooth subordinate partition. -/
def complementFamilyTemporalForm (i x : Complement K) : TangentMatrixForm J (M := T) :=
  familyTemporalPartitionForm (𝓡 3) J (complementSimplyConnectedOpenCover K)
    (actualComplementReferencePaths K b) ρ (complementTemporalPartition K) i x

variable [J.Boundaryless]
  (hρ : ∀ γ, MDifferentiable J 𝓘(ℝ, Matrix2) (fun t => (ρ t γ : Matrix2)))
include hρ

theorem complementFamilyTemporalForm_mem_su2 (i x : Complement K) (t : T) (v : TangentSpace J t) :
    complementFamilyTemporalForm K b J ρ i x t v ∈ su2 :=
  familyTemporalPartitionForm_mem_su2 (𝓡 3) J (complementSimplyConnectedOpenCover K)
    (actualComplementReferencePaths K b) ρ (complementTemporalPartition K) hρ i x t v

theorem complementFamilyTemporalForm_gauge (i j x : Complement K) :
    manifoldGaugeTransform J (complementFamilyTemporalForm K b J ρ i x)
      (fun t => familyRepresentationTransition (complementSimplyConnectedOpenCover K)
        (actualComplementReferencePaths K b) ρ i j (x, t)) =
      complementFamilyTemporalForm K b J ρ j x :=
  familyTemporalPartitionForm_gauge (𝓡 3) J (complementSimplyConnectedOpenCover K)
    (actualComplementReferencePaths K b) ρ (complementTemporalPartition K) hρ i j x

omit [J.Boundaryless] hρ in
/-- Actual joint native smoothness on every complement patch, with all
partition/subordination and global path-choice inputs discharged. -/
theorem complementFamilyTemporalForm_contMDiffOn [IsManifold J ∞ T]
    (hsmooth : ∀ γ, ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2))) (i : Complement K) :
    ContMDiffOn ((𝓡 3).prod J.tangent) 𝓘(ℝ, Matrix2) ∞
      (fun w : Complement K × TangentBundle J T => complementFamilyTemporalForm K b J ρ i w.1 w.2.proj w.2.2)
      {z | z.1 ∈ (complementSimplyConnectedOpenCover K).baseSet i} :=
  familyTemporalPartitionForm_contMDiffOn (𝓡 3) J (complementSimplyConnectedOpenCover K)
    (actualComplementReferencePaths K b) ρ hsmooth (complementTemporalPartition K)
    (complementTemporalPartition_subordinate K) i

end KnotHolonomy.Dots.Development.FlatCorrespondence
