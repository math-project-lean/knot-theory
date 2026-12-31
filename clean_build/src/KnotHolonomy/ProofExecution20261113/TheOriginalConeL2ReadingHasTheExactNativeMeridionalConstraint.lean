import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero

namespace KnotHolonomy.ProofExecution20261113.TheOriginalConeL2ReadingHasTheExactNativeMeridionalConstraint

universe u

theorem the_original_cone_reading_supplies_the_actual_native_l2_collar_constraint :
  ∀ (K : Representative) (R : SmoothConnection K)
      (flat : ∀ p, complementCurvature K R.val p = 0)
      (b : Complement K) (paths : (x : Complement K) → Path.Homotopic.Quotient b x)
      (ν : ℕ) (hν : 0 < (ν : ℝ)),
    let ρ := complementFlatHolonomy K R.val R.property.1 R.property.2 flat b
    let iso := complementClosedReconstruction K R.val R.property.1 R.property.2 flat b paths
    let μ := patchedConeMeasure K (ν : ℝ)
    let read := fun (β : ConeSmoothOneForm K HilbertSU2) (p : Complement K) =>
      (WithLp.toLp 2 (fun i => β p (patchedConeFrame K (ν : ℝ) 1 p i)) :
        PiLp 2 (fun _ : Fin 3 => HilbertSU2))
    ∀ (β : ConeSmoothOneForm K HilbertSU2), MemLp (read β) 2 μ →
    ∀ α : complementOriginalClosedOneForms K R.val R.property.1,
      (∀ p v, toActual (β p v) = α.val p v) →
      let τ := complementClosedFormCocycle K b paths ρ (iso.symm α)
      NativeMemL2 K (ν : ℝ) 1 (smoothNativeField K (originalPhysicalExtended K α.val)) ∧
      τ ∈ meridionalCocycles ρ (collarBasedPositiveMeridian K b paths) := by
  intro K R flat b paths ν hν
  dsimp only
  intro β hRead α hActual
  let ρ := complementFlatHolonomy K R.val R.property.1 R.property.2 flat b
  let iso := complementClosedReconstruction K R.val R.property.1 R.property.2 flat b paths
  let m := collarBasedPositiveMeridian K b paths
  let τ := complementClosedFormCocycle K b paths ρ (iso.symm α)
  let extend : PiLp 2 (fun _ : Fin 3 => HilbertSU2) →L[ℝ]
      PiLp 2 (fun _ : Fin 4 => HilbertSU2) :=
    { toFun := fun q => WithLp.toLp 2 ![0, q 0, q 1, q 2]
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [PiLp.add_apply]
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [PiLp.smul_apply]
      cont := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => HilbertSU2)).comp
        apply continuous_pi
        intro i
        fin_cases i
        · exact continuous_const
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => HilbertSU2) 0
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => HilbertSU2) 1
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => HilbertSU2) 2 }
  have hOne (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      (originalPhysicalExtended K α.val).2 p v = β p v := by
    apply toActual.injective
    exact (originalPhysicalExtended_apply K α.val p v).2.trans (hActual p v).symm
  have hCoordinates :
      fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K (originalPhysicalExtended K α.val)) =
        (fun p => extend (WithLp.toLp 2 (fun i => β p (patchedConeFrame K (ν : ℝ) 1 p i)))) := by
    funext p
    have hZero := (originalPhysicalExtended_apply K α.val p
      (patchedConeFrame K (ν : ℝ) 1 p 0)).1
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hZero
    · exact hOne p (patchedConeFrame K (ν : ℝ) 1 p 0)
    · exact hOne p (patchedConeFrame K (ν : ℝ) 1 p 1)
    · exact hOne p (patchedConeFrame K (ν : ℝ) 1 p 2)
  have hB : NativeMemL2 K (ν : ℝ) 1
      (smoothNativeField K (originalPhysicalExtended K α.val)) := by
    unfold NativeMemL2
    rw [hCoordinates]
    exact extend.comp_memLp' hRead
  have hperiod :=
    KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero.original_closed_L2_collar_period_zero
      K (ν : ℝ) hν 1 R.val R.property.1 R.property.2 flat b paths α hB
  let L : su2 →ₗ[ℝ] su2 := adjointDifference (ρ m)
  let W : Submodule ℝ su2 := LinearMap.range L
  have hrange : τ m ∈ W := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (τ m)).mp
    intro ell hell
    apply hperiod ell
    apply LinearMap.ext
    intro v
    have hz : ell (L v) = 0 :=
      (Submodule.mem_dualAnnihilator (W := W) ell).mp hell (L v) ⟨v, rfl⟩
    change ell (adjointDifference (ρ m) v) = 0 at hz
    simp only [adjointDifference, LinearMap.sub_apply, LinearMap.id_apply, map_sub] at hz
    exact sub_eq_zero.mp hz
  exact ⟨hB, (mem_meridionalCocycles ρ m τ).mpr hrange⟩

end KnotHolonomy.ProofExecution20261113.TheOriginalConeL2ReadingHasTheExactNativeMeridionalConstraint
