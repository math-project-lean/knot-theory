import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission
import KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureLinearization
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeRegularity
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement
open SingularAnalysis SU2HilbertTrace SU2OneForm GaugeGeometry FixedConeBridge
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
attribute [local instance] nativeSU2Module
set_option maxHeartbeats 11500000

namespace KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature

variable {K : Representative}

private abbrev Form (K : Representative) := ConeSmoothOneForm K HilbertSU2

private theorem traceRows_sub (X Y : Fin 3 → Matrix2) :
    traceRows X - traceRows Y = traceRows (fun i => X i - Y i) := by
  ext i : 1
  change (Real.sqrt 2)⁻¹ • X i.1 i.2.1 i.2.2 - (Real.sqrt 2)⁻¹ • Y i.1 i.2.1 i.2.2 =
    (Real.sqrt 2)⁻¹ • (X i.1 - Y i.1) i.2.1 i.2.2
  rw [Matrix.sub_apply,smul_sub]

private def suForm (a : Form K) :
    ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun q : Complement K => TangentSpace (𝓡 3) q →L[ℝ] su2) := by
  refine ⟨fun p => toActual.toContinuousLinearMap.comp (a p), ?_⟩
  apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
  have ha : ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff a z)).2
  exact toActual.contDiff.comp_contMDiff ha

private theorem su_read (a : Form K) :
    (originalPhysicalExtended K (suForm a)).2 = a := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  apply toActual.injective
  exact (originalPhysicalExtended_apply K (suForm a) p v).2

theorem the_native_hilbert_difference_and_its_curl_give_the_exact_two_physical_rows :
  ∀ (K : Representative) (B : SmoothConnection K) (ν : ℕ) (hν : 0 < (ν : ℝ)),
    let V := PiLp 2 (fun _ : Fin 3 => HilbertSU2)
    let E := fun a : V => traceRows (fun i => SU2HilbertTrace.toMatrix (a i))
    let read := fun (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) =>
      (WithLp.toLp 2 (fun i => a p (patchedConeFrame K (ν : ℝ) 1 p i)) : V)
    let cov := hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) B.val B.property.1 B.property.2
    let curl := nativeSmoothHodgeD1 K hν.ne' 1 cov hcov
    ∀ A : SmoothConnection K, ∃ a : ConeSmoothOneForm K HilbertSU2,
      (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
        SU2HilbertTrace.toMatrix (a p v) = A.val p v - B.val p v) ∧
      (∀ p, E (read a p) = formRows ν A p - formRows ν B p) ∧
      (∀ p, E (read (curl a) p) =
        spatialRows ν A p - spatialRows ν B p - quadraticRows ν A B p) := by
  intro K B ν hν V E read cov hcov curl A
  let a : Form K := nativeMatrixSmoothOneForm K A.val A.property.1 A.property.2 -
    nativeMatrixSmoothOneForm K B.val B.property.1 B.property.2
  have ha (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      toMatrix (a p v) = A.val p v - B.val p v := by
    change toMatrix (nativeMatrixOneForm K A.val A.property.1 p v -
      nativeMatrixOneForm K B.val B.property.1 p v) = _
    rw [map_sub,nativeMatrixOneForm_toMatrix,nativeMatrixOneForm_toMatrix]
  have hs (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      (suForm a p v : Matrix2) = A.val p v - B.val p v := ha p v
  have heq : B.val + (1 : ℝ) • su2FormToMatrix (𝓡 3) (suForm a) = A.val := by
    rw [one_smul]
    funext p
    apply ContinuousLinearMap.ext
    intro v
    change B.val p v + (suForm a p v : Matrix2) = A.val p v
    rw [hs,add_sub_cancel]
  have hlin (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
      toMatrix (nativeSmoothD1 cov a p u w) =
        complementCurvature K A.val p u w - complementCurvature K B.val p u w -
          ((A.val p u - B.val p u) * (A.val p w - B.val p w) -
            (A.val p w - B.val p w) * (A.val p u - B.val p u)) := by
    have hv := originalPhysicalExtended_D1 K B.val B.property.1 (suForm a) p u w
    rw [su_read] at hv
    have hx := complementCurvature_affine_expansion K B.val B.property.1 B.property.2
      (suForm a) 1 p u w
    rw [heq,one_smul,one_pow,one_smul,hs,hs] at hx
    unfold cov
    rw [hv,toMatrix_symm,hx,add_assoc,add_sub_cancel_left,add_sub_cancel_right]
  refine ⟨a,ha,?_,?_⟩
  · intro p
    unfold formRows
    rw [traceRows_sub]
    apply congrArg traceRows
    funext i
    exact ha p (patchedConeFrame K (ν : ℝ) 1 p i)
  · intro p
    unfold spatialRows quadraticRows
    rw [traceRows_sub,traceRows_sub]
    apply congrArg traceRows
    funext i
    change toMatrix (curl a p (patchedConeFrame K (ν : ℝ) 1 p i)) = _
    have hc : curl a p (patchedConeFrame K (ν : ℝ) 1 p i) =
        nativeSmoothD1 cov a p (patchedConeFrame K (ν : ℝ) 1 p (coneHodgeFirst i))
          (patchedConeFrame K (ν : ℝ) 1 p (coneHodgeSecond i)) :=
      patchedConeHodgeTwo_frame K hν.ne' 1 p (nativeSmoothD1 cov a p) i
    rw [hc]
    exact hlin p _ _

end KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
