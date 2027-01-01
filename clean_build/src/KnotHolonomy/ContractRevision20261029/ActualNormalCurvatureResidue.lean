import KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature

/-!
The native parallel-normal-reduction theorem is applied to the actual physical
curvature endomorphism, not merely a formal curvature symbol. Tensoriality and
local chart formulas are reused from the already verified canonical providers.
The SAME original normal residue consequently commutes with actual ambient
curvature on the whole original reduction neighborhood.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTangent
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalCurvatureFormula
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTraceRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature
open KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCurvatureResidue
universe u
variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- A literal locally smooth section is evaluated by the actual physical
curvature endomorphism on its actual point value. -/
theorem ambientCurvatureAction_eq_physical
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (s : (y : Ambient d) → E.AmbientFiber y)
    (hs : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (TotalSpace.mk' SU2Model y (s y) : TotalSpace SU2Model E.AmbientFiber)) U)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hxU : x ∈ U) (hxe : x ∈ e.baseSet) :
    ambientCurvatureAction E B X Y s x =
      actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hxe (X x) (Y x) (s x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (e.continuousLinearEquivAt ℝ x hxe).injective
  rw [Trivialization.coe_continuousLinearEquivAt_eq]
  rw [actualAmbientPhysicalCurvature_fields_chart G E e B hB hSU2 X Y hX hY x hxe]
  have h := actualAmbientCurvatureAction_chart_expression G E e B hB U hU s hs
    X Y hX hY x hxU hxe
  simpa only [chartCoordinates, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hxe] using h

/-- The physical curvature commutes with the SAME actual rank-one projection.
All native tangent and fiber values are retained, without a chosen eigenframe. -/
theorem physicalCurvature_projection
    (R : NormalReduction E) (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
    (q : R.neighborhood) (hqe : q.val ∈ e.baseSet)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (z : E.AmbientFiber q.val) :
    actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hqe (X q.val) (Y q.val)
        (R.projection q z) =
      R.projection q (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hqe
        (X q.val) (Y q.val) z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨V, hV, hz⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 4) SU2Model z
  have hqV : q.val ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
  obtain ⟨s, hs, hsgerm⟩ := actualSmoothSection_globalGerm E.bundle (interior V)
    isOpen_interior q.val hqV (FiberBundle.extend SU2Model z) (hz.mono interior_subset)
  have hsz : s q.val = z := by
    simpa only [FiberBundle.extend_apply_self] using hsgerm.self_of_nhds
  have hps := projectedSection_smoothOn G E R s hs
  have hpval : projectedSection E R s q.val = R.projection q z := by
    unfold projectedSection
    split_ifs with h
    · rw [hsz]
    · exact (h q.property).elim
  have hcart := ambientCurvatureAction_projected G E R B hB hP s hs X Y hX hY q
  rw [ambientCurvatureAction_eq_physical G E e B hB hSU2 R.neighborhood R.neighborhood.isOpen
    (projectedSection E R s) hps X Y hX hY q.val q.property hqe,
    ambientCurvatureAction_eq_physical G E e B hB hSU2 Set.univ isOpen_univ s hs.contMDiffOn
      X Y hX hY q.val (mem_univ _) hqe, hpval, hsz] at hcart
  exact hcart

/-- Complex linearity now transfers the proved projection identity to the
literal physical residue i(2P-Id), retaining its original sign and factor two. -/
theorem physicalCurvature_residue
    (R : NormalReduction E) (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
    (q : R.neighborhood) (hqe : q.val ∈ e.baseSet)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (z : E.AmbientFiber q.val) :
    actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hqe (X q.val) (Y q.val)
        (residueAction E R q z) =
      residueAction E R q (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hqe
        (X q.val) (Y q.val) z) := by
  simp only [residueAction, map_smul, map_sub,
    physicalCurvature_projection G E e R B hB hSU2 hP q hqe X Y hX hY z]

/-- Every pair of original tangent vectors is covered, using the already
proved actual smooth tangent extension rather than restricting the domain. -/
theorem physicalCurvature_residue_all_tangents
    (R : NormalReduction E) (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)
    (q : R.neighborhood) (hqe : q.val ∈ e.baseSet)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) q.val)
    (z : E.AmbientFiber q.val) :
    actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hqe v w
        (residueAction E R q z) =
      residueAction E R q
        (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 q.val hqe v w z) := by
  have h := physicalCurvature_residue G E e R B hB hSU2 hP q hqe
    (actualAmbientGlobalTangentExtension G q.val v) (actualAmbientGlobalTangentExtension G q.val w)
    (actualAmbientGlobalTangentExtension_smooth G q.val v)
    (actualAmbientGlobalTangentExtension_smooth G q.val w) z
  simpa only [actualAmbientGlobalTangentExtension_at] using h

#print axioms physicalCurvature_projection
#print axioms physicalCurvature_residue_all_tangents
end KnotHolonomy.ContractRevision20261029.ActualNormalCurvatureResidue
end
