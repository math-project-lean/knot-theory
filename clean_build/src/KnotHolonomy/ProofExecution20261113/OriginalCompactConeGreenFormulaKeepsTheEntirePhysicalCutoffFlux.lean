import KnotHolonomy.Dots.Development.SphereIntegration.ConeCurlGreenIntegral
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeSmoothScalarProduct
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeOneFormInner
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeHodge
import KnotHolonomy.FullContracts20261013.FloerConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement renaming Connection → SmoothConnection
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone GaugeGeometry ReferenceConnection
open ManifoldConnections SU2HilbertTrace BoundaryTransport
open scoped _root_.Topology ContDiff Manifold InnerProductSpace Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option maxRecDepth 9000

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactConeGreenFormulaKeepsTheEntirePhysicalCutoffFlux

theorem the_original_compact_green_identity_includes_the_exact_cutoff_wedge_without_global_integrability_of_the_two_forms :
  ∀ (K : Representative) (B : SmoothConnection K) (ν : ℕ) (hν : 0 < (ν : ℝ)),
    let μ := patchedConeMeasure K (ν : ℝ)
    let V := PiLp 2 (fun _ : Fin 3 => HilbertSU2)
    let read := fun (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) =>
      (WithLp.toLp 2 (fun i => a p (patchedConeFrame K (ν : ℝ) 1 p i)) : V)
    let cov := hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) B.val B.property.1 B.property.2
    let curl := nativeSmoothHodgeD1 K hν.ne' 1 cov hcov
    ∀ a b : ConeSmoothOneForm K HilbertSU2,
    ∀ χ : Complement K → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    let flux := fun p : Complement K =>
      nativeConeOneFormInner K (ν : ℝ) 1 p
        (patchedConeHodgeTwo K (ν : ℝ) 1 p
          (scalarColoredWedge K p (mvfderiv (𝓡 3) χ p) (a p))) (b p)
    let g := fun p => χ p * (inner ℝ (read (curl a) p) (read b p) -
      inner ℝ (read a p) (read (curl b) p)) + flux p
    Integrable g μ ∧ (∫ p, g p ∂μ) = 0 := by
  intro K B ν hν μ V read cov hcov curl a b χ hχ hs flux g
  let cut := smoothOneFormMultiply K χ hχ a
  have hcut (i : Fin 3) : HasCompactSupport
      (fun p => cut p (complementCoordinateFrame K 1 p (Pi.single i 1))) := by
    change HasCompactSupport (fun p => χ p • a p (complementCoordinateFrame K 1 p (Pi.single i 1)))
    exact hs.smul_right
  let L := fun p => nativeConeOneFormInner K (ν : ℝ) 1 p (cut p) (curl b p)
  let R := fun p => nativeConeOneFormInner K (ν : ℝ) 1 p (b p) (curl cut p)
  have hgreen : Integrable L μ ∧ Integrable R μ ∧ (∫ p, L p ∂μ) = ∫ p, R p ∂μ :=
    nativeConeCurlGreen_integral K hν 1 B.val B.property.1 B.property.2 cut b hcut
  let corr := fun p : Complement K => (WithLp.toLp 2 (fun i : Fin 3 =>
    patchedConeHodgeTwo K (ν : ℝ) 1 p
      (scalarColoredWedge K p (mvfderiv (𝓡 3) χ p) (a p))
      (patchedConeFrame K (ν : ℝ) 1 p i)) : V)
  have hRead (p : Complement K) : read cut p = χ p • read a p := by
    apply PiLp.ext
    intro i
    rfl
  have hCurl (p : Complement K) :
      read (curl cut) p = χ p • read (curl a) p + corr p := by
    apply PiLp.ext
    intro i
    exact congrArg (fun α : NativeOneForm K p => α (patchedConeFrame K (ν : ℝ) 1 p i))
      (nativeCurl_scalar_product K hν.ne' 1 cov hcov χ hχ a p)
  have hInner (x y : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
      nativeConeOneFormInner K (ν : ℝ) 1 p (x p) (y p) = inner ℝ (read x p) (read y p) := by
    rw [PiLp.inner_apply]
    rfl
  have hFlux (p : Complement K) : flux p = inner ℝ (corr p) (read b p) := by
    rw [PiLp.inner_apply]
    rfl
  have hid : g = fun p => R p - L p := by
    funext p
    unfold g R L
    rw [hInner b (curl cut), hInner cut (curl b),
      real_inner_comm (read (curl cut) p) (read b p), hCurl, hRead, hFlux,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  rw [hid]
  refine ⟨hgreen.2.1.sub hgreen.1, ?_⟩
  rw [integral_sub hgreen.2.1 hgreen.1, hgreen.2.2, sub_self]

end KnotHolonomy.ProofExecution20261113.OriginalCompactConeGreenFormulaKeepsTheEntirePhysicalCutoffFlux
