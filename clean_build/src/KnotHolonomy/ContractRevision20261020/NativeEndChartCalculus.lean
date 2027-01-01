import KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus
import KnotHolonomy.ContractRevision20261020.NativeEndMatrixColumn
import KnotHolonomy.ContractRevision20261020.NativeBoundaryPullbackRegularity
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
import KnotHolonomy.ContractRevision20261020.NativeOriginalSectionCalculus

/-! Exact Euclidean Cartan input in the original physical end. The same
section, same original rank-two connection, and same literal boundary
projection occur in every coordinate derivative. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeEndChartCalculus
open KnotHolonomy.FullContracts20261013 ASDSectors
open NativeEndReferenceCalculus NativeEndFrameRegularity NativeEndParameterGeometry
open NativeEndMatrixColumn NativeMatrixCartanCalculus NativeBoundaryPullbackRegularity
open NativeCovariantCalculus NativeGlobalChartFields PositiveWeightSupply
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

section Chart
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem nativeVectorChartDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (f : M → F)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ,F) f ((extChartAt (𝓡 n) q).symm z))
    (i : Fin n) :
    fderiv ℝ (fun w => f ((extChartAt (𝓡 n) q).symm w)) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
      mvfderiv (𝓡 n) f ((extChartAt (𝓡 n) q).symm z) (chartFrame q z i) := by
  have hinverse :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) q hz).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hf hinverse
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
      (EuclideanSpace.basisFun (Fin n) ℝ i))
  simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    Function.comp_def, chartFrame] using h

theorem coordinatePullback_chartFrame
    {L : Representative}
    (B : TangentMatrixForm (𝓡 3) (M := KnotHolonomy.Family.KnotComplement.Complement L))
    (f : M → KnotHolonomy.Family.KnotComplement.Complement L)
    (a : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hf : MDifferentiableAt (𝓡 n) (𝓡 3) f ((extChartAt (𝓡 n) a).symm z))
    (i : Fin n) :
    coordinatePullback (𝓡 3) B (f ∘ (extChartAt (𝓡 n) a).symm) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
    B (f ((extChartAt (𝓡 n) a).symm z))
      (mfderiv (𝓡 n) (𝓡 3) f ((extChartAt (𝓡 n) a).symm z) (chartFrame a z i)) := by
  have hinverse :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) a hz).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).mdifferentiableAt (by simp)
  rw [coordinatePullback_apply, mfderiv_comp z hf hinverse]
  rfl
end Chart

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def endChartSection (side : Bool) (a : ASDGeometry.Complement G)
    (s : ASDConfiguration.Section E) (z : Model 4) : Matrix2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact firstColumn (ASDReference.endCoefficient E side
    ((extChartAt (𝓡 4) a).symm z) (s ((extChartAt (𝓡 4) a).symm z)))

def endChartBoundary (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) : Model 4 →
      KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact endBoundary G side anchor ∘ (extChartAt (𝓡 4) a).symm

def endChartConnection (B : ASDReference.BoundaryConnections (K := K))
    (side : Bool) (anchor : physicalEndOpen G side) (a : ASDGeometry.Complement G) :
    Model 4 → Model 4 →L[ℝ] Matrix2 :=
  coordinatePullback (𝓡 3) (B side).val (endChartBoundary (G := G) side anchor a)

theorem endChartSection_contDiffAt (side : Bool) (a : ASDGeometry.Complement G)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (z : Model 4)
    (hz : by letI := G.ambientCharts; exact z ∈ (extChartAt (𝓡 4) a).target)
    (he : by letI := G.ambientCharts; exact ((extChartAt (𝓡 4) a).symm z).val ∈ actualEndOpen G side) :
    ContDiffAt ℝ ∞ (endChartSection E side a s) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hc := endCoefficient_contMDiffAt E side s hs ((extChartAt (𝓡 4) a).symm z) he
  have hi := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) a hz).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  exact firstColumn.contDiff.contDiffAt.comp z (hc.comp z hi).contDiffAt

theorem endChartSection_fderiv (side : Bool) (a : ASDGeometry.Complement G)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (z : Model 4)
    (hz : by letI := G.ambientCharts; exact z ∈ (extChartAt (𝓡 4) a).target)
    (he : by letI := G.ambientCharts; exact ((extChartAt (𝓡 4) a).symm z).val ∈ actualEndOpen G side)
    (i : Fin 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    fderiv ℝ (endChartSection E side a s) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      firstColumn (mvfderiv (𝓡 4) (fun q => ASDReference.endCoefficient E side q (s q))
        ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f : ASDGeometry.Complement G → SU2Model := fun q => ASDReference.endCoefficient E side q (s q)
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞ f ((extChartAt (𝓡 4) a).symm z) :=
    endCoefficient_contMDiffAt E side s hs ((extChartAt (𝓡 4) a).symm z) he
  have hfirst : ContMDiffAt 𝓘(ℝ,SU2Model) 𝓘(ℝ,Matrix2) ∞ firstColumn
      (f ((extChartAt (𝓡 4) a).symm z)) := firstColumn.contDiff.contMDiff.contMDiffAt
  have h := nativeVectorChartDerivative a z hz (firstColumn ∘ f)
    ((hfirst.comp _ hc).mdifferentiableAt (by simp)) i
  rw [firstColumn_mvfderiv f _ _ (hc.mdifferentiableAt (by simp))] at h
  exact h

theorem endChartBoundary_contMDiffAt (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) (z : Model 4)
    (hz : by letI := G.ambientCharts; exact z ∈ (extChartAt (𝓡 4) a).target)
    (he : by letI := G.ambientCharts; exact ((extChartAt (𝓡 4) a).symm z).val ∈ actualEndOpen G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 3) ∞ (endChartBoundary (G := G) side anchor a) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (endBoundary_contMDiffAt G side anchor _ he).comp z
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) a hz).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz))

theorem endChartConnection_apply (B : ASDReference.BoundaryConnections (K := K))
    (side : Bool) (anchor : physicalEndOpen G side) (a : ASDGeometry.Complement G)
    (z : Model 4)
    (hz : by letI := G.ambientCharts; exact z ∈ (extChartAt (𝓡 4) a).target)
    (he : by letI := G.ambientCharts; exact ((extChartAt (𝓡 4) a).symm z).val ∈ actualEndOpen G side)
    (i : Fin 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    endChartConnection (G := G) B side anchor a z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
    (B side).val (endBoundary G side anchor ((extChartAt (𝓡 4) a).symm z))
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) ((extChartAt (𝓡 4) a).symm z)
        (chartFrame a z i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact coordinatePullback_chartFrame (B side).val (endBoundary G side anchor) a z hz
    ((endBoundary_contMDiffAt G side anchor _ he).mdifferentiableAt (by simp)) i

theorem endChartDirection_originalConnection
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E)
    (hA : ASDReference.EndReferenceCondition E B A)
    (side : Bool) (anchor : physicalEndOpen G side) (a : ASDGeometry.Complement G)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (z : Model 4)
    (hz : by letI := G.ambientCharts; exact z ∈ (extChartAt (𝓡 4) a).target)
    (he : by letI := G.ambientCharts; exact ((extChartAt (𝓡 4) a).symm z).val ∈ actualEndOpen G side)
    (ht : by letI := G.ambientCharts; exact 1 < actualAttachedTime d ((extChartAt (𝓡 4) a).symm z).val)
    (i : Fin 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    matrixDirection (endChartConnection (G := G) B side anchor a) (endChartSection E side a s)
      (EuclideanSpace.basisFun (Fin 4) ℝ i) z =
      firstColumn (ASDReference.endCoefficient E side ((extChartAt (𝓡 4) a).symm z)
        (A.val.val s ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have h := congrArg firstColumn (originalEndReference_physical E B A hA side anchor s hs
    ((extChartAt (𝓡 4) a).symm z) he ht (chartFrame a z i))
  rw [map_add, firstColumn_matrix_mul] at h
  unfold matrixDirection
  rw [endChartSection_fderiv E side a s hs z hz he i,
    endChartConnection_apply B side anchor a z hz he i]
  exact h.symm

#print axioms endChartDirection_originalConnection

end KnotHolonomy.ContractRevision20261020.NativeEndChartCalculus
