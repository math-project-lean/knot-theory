import KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalPotential
import KnotHolonomy.ContractRevision20261031.FixedRootAffineOverlap

/-!
The affine overlap germ of the SAME actual boundary kernel potentials.
Both original phases and both patches are supplied internally from the
original Abelian boundary. On one smaller connected ball their phase
difference is constant before eta is selected. The same actual eta then
supplies both continuous AE representatives and both local potentials.

`rootPhaseRotate delta` means planar angle 2*delta, exactly matching the
existing e^(2*i*psi) untwist. The output is only a local affine overlap;
it does not assert original A-to-holonomy, a global genuine-group cocycle,
Seifert injection, or a numerical index conclusion. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalPotentialOverlap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance ActualClosedScalarModelWeak ActualAbelianRootReadouts
open ActualBoundaryContinuousUntwistedCurl ActualBoundaryLocalUntwistedCurl
open NativeLocalConeCoordinateReadout ActualBoundaryModelWeakCurl
open ActualBoundaryLocalPotential FixedWeakAbelianCurlUntwist FixedRootAffineOverlap

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- Pointwise algebra on the original rough readout. This alone does not
authorize restricting a rough representative to a curve. -/
theorem actualBoundaryUntwistedReadout_phase_change
    (psiP psiQ : Model 3 → ℝ)
    (eta : actualBoundaryOneFormKernel S hS z0 side) (i : Fin 3) (x : Model 3) :
    (fun c => actualBoundaryUntwistedReadout S hS z0 side psiP eta c i x) =
      rootPhaseRotate (psiP x-psiQ x)
        (fun c => actualBoundaryUntwistedReadout S hS z0 side psiQ eta c i x) := by
  let v : Fin 3 → ℝ :=
    ![actualBoundaryModelOneFormReadout S hS z0 side eta i
        (WithLp.toLp 2 ((1 : ℝ),(0 : ℂ))) x,
      actualBoundaryModelOneFormReadout S hS z0 side eta i rootReal x,
      actualBoundaryModelOneFormReadout S hS z0 side eta i rootImag x]
  have hp : (fun c => actualBoundaryUntwistedReadout S hS z0 side psiP eta c i x) =
      rootPhaseRotate (psiP x) v := by
    funext c
    fin_cases c <;> rfl
  have hq : (fun c => actualBoundaryUntwistedReadout S hS z0 side psiQ eta c i x) =
      rootPhaseRotate (psiQ x) v := by
    funext c
    fin_cases c <;> rfl
  rw [hp,hq,← rootPhaseRotate_add]
  congr 1
  ring

/-- The actual phases/patches and the overlap ball precede eta. No local
representative, local primitive, or global representation is a new input. -/
theorem exists_actualBoundaryLocalPotential_affine_overlap
    (hAb : AbelianBoundary S)
    (p q : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ U V : Set (Model 3), ∃ psiP psiQ : Model 3 → ℝ,
      IsOpen U ∧ IsOpen V ∧
      nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p ∈ U ∧
      nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 q ∈ V ∧
      U ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0 ∧
      V ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0 ∧
      ContDiffOn ℝ ∞ psiP U ∧ ContDiffOn ℝ ∞ psiQ V ∧
      psiP (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p) = 0 ∧
      psiQ (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 q) = 0 ∧
      (∀ x ∈ U, ∀ d : Fin 3,
        fderiv ℝ psiP x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
          scalarModelConnectionCoefficient (ASDGeometry.endKnot (K := K) side) z0
            (S.boundary side).val (S.boundary side).property.1 d x) ∧
      (∀ x ∈ V, ∀ d : Fin 3,
        fderiv ℝ psiQ x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
          scalarModelConnectionCoefficient (ASDGeometry.endKnot (K := K) side) z0
            (S.boundary side).val (S.boundary side).property.1 d x) ∧
      ∀ x ∈ U ∩ V, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U ∩ V ∧
        (∀ y ∈ Metric.ball x r, psiP y-psiQ y = psiP x-psiQ x) ∧
        ∀ eta : actualBoundaryOneFormKernel S hS z0 side,
          ∃ (bP bQ : Fin 3 → Fin 3 → Model 3 → ℝ)
            (FP FQ : Fin 3 → Model 3 → ℝ),
          (∀ c i, ContinuousOn (bP c i) U) ∧
          (∀ c i, ContinuousOn (bQ c i) V) ∧
          (∀ c i, actualBoundaryUntwistedReadout S hS z0 side psiP eta c i
            =ᵐ[volume.restrict U] bP c i) ∧
          (∀ c i, actualBoundaryUntwistedReadout S hS z0 side psiQ eta c i
            =ᵐ[volume.restrict V] bQ c i) ∧
          (∀ c, FP c (nativeConeModelCoordinates
            (ASDGeometry.endKnot (K := K) side) z0 p) = 0) ∧
          (∀ c, FQ c (nativeConeModelCoordinates
            (ASDGeometry.endKnot (K := K) side) z0 q) = 0) ∧
          (∀ c y, y ∈ U → HasFDerivAt (FP c) (modelCoordinateCovector (bP c) y) y) ∧
          (∀ c y, y ∈ V → HasFDerivAt (FQ c) (modelCoordinateCovector (bQ c) y) y) ∧
          (∀ c i y, y ∈ Metric.ball x r →
            bP c i y = rootPhaseRotate (psiP x-psiQ x) (fun d => bQ d i y) c) ∧
          ∀ c y, y ∈ Metric.ball x r →
            FP c y-rootPhaseRotate (psiP x-psiQ x) (fun d => FQ d y) c =
              FP c x-rootPhaseRotate (psiP x-psiQ x) (fun d => FQ d x) c := by
  obtain ⟨U,hU,hp,hUU,psiP,hpsiP,hpsiP0,hgradP,hactualP⟩ :=
    exists_actualBoundaryLocalPotential S hS z0 side hAb p
  obtain ⟨V,hV,hq,hVU,psiQ,hpsiQ,hpsiQ0,hgradQ,hactualQ⟩ :=
    exists_actualBoundaryLocalPotential S hS z0 side hAb q
  refine ⟨U,V,psiP,psiQ,hU,hV,hp,hq,hUU,hVU,hpsiP,hpsiQ,hpsiP0,hpsiQ0,
    hgradP,hgradQ,?_⟩
  intro x hx
  have hgrad (y : Model 3) (hy : y ∈ U ∩ V) :
      fderiv ℝ psiP y = fderiv ℝ psiQ y := by
    have he : (fderiv ℝ psiP y).toLinearMap = (fderiv ℝ psiQ y).toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro i
      exact (hgradP y hy.1 i).trans (hgradQ y hy.2 i).symm
    ext v
    exact LinearMap.congr_fun he v
  obtain ⟨r,hr,hsub,hphase⟩ := exists_sameGradientPhaseBall U V hU hV psiP psiQ
    (hpsiP.differentiableOn (by norm_num)) (hpsiQ.differentiableOn (by norm_num)) hgrad x hx
  refine ⟨r,hr,hsub,hphase,?_⟩
  intro eta
  obtain ⟨bP,FP,hbP,haP,hFP0,hFP⟩ := hactualP eta
  obtain ⟨bQ,FQ,hbQ,haQ,hFQ0,hFQ⟩ := hactualQ eta
  have hcoefficient : ∀ c i y, y ∈ Metric.ball x r →
      bP c i y = rootPhaseRotate (psiP x-psiQ x) (fun d => bQ d i y) c := by
    apply rootPhaseReadout_eqOn_of_ae (Metric.ball x r) Metric.isOpen_ball
      (psiP x-psiQ x)
      (actualBoundaryUntwistedReadout S hS z0 side psiP eta)
      (actualBoundaryUntwistedReadout S hS z0 side psiQ eta) bP bQ
      (fun c i => ae_restrict_of_ae_restrict_of_subset
        (hsub.trans inter_subset_left) (haP c i))
      (fun c i => ae_restrict_of_ae_restrict_of_subset
        (hsub.trans inter_subset_right) (haQ c i))
      (fun c i => (hbP c i).mono (hsub.trans inter_subset_left))
      (fun c i => (hbQ c i).mono (hsub.trans inter_subset_right))
    intro c i y hy
    have h := congr_fun (actualBoundaryUntwistedReadout_phase_change
      S hS z0 side psiP psiQ eta i y) c
    rw [hphase y hy] at h
    exact h
  refine ⟨bP,bQ,FP,FQ,hbP,hbQ,haP,haQ,hFP0,hFQ0,hFP,hFQ,hcoefficient,?_⟩
  exact rootPhasePotential_affineOn (Metric.ball x r) Metric.isOpen_ball
    (convex_ball x r).isPreconnected (psiP x-psiQ x) bP bQ FP FQ
    (fun c y hy => hFP c y (hsub hy).1)
    (fun c y hy => hFQ c y (hsub hy).2)
    hcoefficient x (Metric.mem_ball_self hr)

#print axioms actualBoundaryUntwistedReadout_phase_change
#print axioms exists_actualBoundaryLocalPotential_affine_overlap
end KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalPotentialOverlap
end
