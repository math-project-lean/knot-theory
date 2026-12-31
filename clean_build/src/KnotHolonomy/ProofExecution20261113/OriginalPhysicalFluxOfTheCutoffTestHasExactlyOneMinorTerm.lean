import KnotHolonomy.ProofExecution20261113.OriginalGlobalConeCoordinatesReadAllPhysicalDerivativesAndAdjugateFluxes
import KnotHolonomy.ProofExecution20261113.OriginalCutoffPiolaIdentityHasOnlyOneActualFluxError
import KnotHolonomy.ProofExecution20261113.OriginalFrameTransferInBothDirectionsPreservesEveryConullCoordinateSet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold
open scoped _root_.Topology ContDiff Manifold Matrix BigOperators ENNReal NNReal
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17200000
set_option synthInstance.maxHeartbeats 660000
set_option maxRecDepth 13000
open KnotHolonomy.ProofExecution20261113
open OriginalGlobalConeCoordinatesReadAllPhysicalDerivativesAndAdjugateFluxes
open OriginalCutoffPiolaIdentityHasOnlyOneActualFluxError
open OriginalFrameTransferInBothDirectionsPreservesEveryConullCoordinateSet
set_option maxHeartbeats 21500000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalFluxOfTheCutoffTestHasExactlyOneMinorTerm

theorem the_physical_jacobian_and_test_integrals_are_exact_and_the_cutoff_flux_is_the_single_physical_adjugate_error :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    let μ := patchedConeMeasure K ν
    let X := complementCoordinates K 1
    let U : Set R3 := complementCoordinateOpen K 1
    let e := patchedConeFrame K ν 1
    let M := fun p => (nativeFrameCoordinateRows K 1 p (e p)).transpose
    ∀ (W : Set R3) (F : R3 → R3), IsOpen W → W ⊆ U → ContDiffOn ℝ ∞ F W →
      let J := fun x => (fderiv ℝ F x).det
      let A := fun p => Matrix.of fun (i j : Fin 3) =>
        fderiv ℝ F (X p) (fun k => M p k j) i
      (∀ p, (A p).det = J (X p) * (M p).det) ∧
      ∀ (φ : R3 → ℝ), ContDiff ℝ ∞ φ →
        (∀ x ∈ U, x ∉ W → ∀ᶠ y in 𝓝 x, y ∈ W → φ (F y) = 0) →
        ∀ v : R3,
        let g := fun x => J x * fderiv ℝ φ (F x) v
        let G := fun p => W.indicator g (X p) * (M p).det
        (IntegrableOn g W → Integrable G μ ∧ (∫ x in W, g x) = ∫ p, G p ∂μ) ∧
        ∀ χ : Complement K → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
          ∃ H : Complement K → ℝ, Integrable H μ ∧ (∫ p, H p ∂μ) = 0 ∧
            ∀ p, (X p ∉ W → H p - χ p * G p = 0) ∧
              (X p ∈ W → H p - χ p * G p =
                φ (F (X p)) * ∑ j,
                  mvfderiv (𝓡 3) χ p (e p j) * ((A p).adjugate.mulVec v) j) := by
  intro K ν hν μ X U e M W F hW hWU hF J A
  let u : Fin 3 → R3 := fun j => Pi.single j 1
  let D := fun x => Matrix.of fun (i j : Fin 3) => fderiv ℝ F x (u j) i
  obtain ⟨_, hcut, hframe⟩ :=
    the_actual_coordinate_extensions_read_the_physical_columns_and_the_entire_adjugate_flux_in_the_positive_frame
      K ν
  obtain ⟨hdet, hpiola⟩ :=
    each_actual_test_on_the_smooth_domain_with_locally_vanishing_pullback_has_only_the_single_cutoff_flux_error
      U W F (complementCoordinateOpen K 1).isOpen hW hWU hF
  have htransfer :=
    (the_true_open_subchart_transfer_preserves_integrability_both_ways_and_every_almost_everywhere_coordinate_identity
      K ν hν).2.2.1
  constructor
  · intro p
    have he : A p = D (X p) * M p := (hframe F p).1
    have hd : (D (X p)).det = J (X p) := hdet (X p)
    rw [he, Matrix.det_mul, hd]
  intro φ hφ hzero v g G
  constructor
  · intro hg
    have ht := htransfer W g hW hWU
    exact ⟨ht.1.mp hg, ht.2 hg⟩
  intro χ hχ hs
  let χ' := complementCoordinateExtension K 1 χ
  obtain ⟨hc, hcompact, hinside, hread⟩ := hcut χ hχ hs
  let b := fun x => χ' x * g x + φ (F x) * fderiv ℝ χ' x ((D x).adjugate.mulVec v)
  have hb : IntegrableOn b W ∧ (∫ x in W, b x) = 0 :=
    hpiola φ hφ hzero χ' hc hcompact hinside v
  let H := fun p => W.indicator b (X p) * (M p).det
  have ht := htransfer W b hW hWU
  refine ⟨H, ht.1.mp hb.1, (ht.2 hb.1).symm.trans hb.2, ?_⟩
  intro p
  constructor
  · intro hp
    unfold H G
    rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul, mul_zero, sub_zero]
  · intro hp
    have hval : χ' (X p) = χ p := (hread p).1
    have hflux : fderiv ℝ χ' (X p) ((D (X p)).adjugate.mulVec v) * (M p).det =
        ∑ j, mvfderiv (𝓡 3) χ p (e p j) * ((A p).adjugate.mulVec v) j := by
      have he : fderiv ℝ χ' (X p) ((D (X p)).adjugate.mulVec v) * (M p).det =
          ∑ j, fderiv ℝ χ' (X p) (fun i => M p i j) * ((A p).adjugate.mulVec v) j :=
        (hframe F p).2 (fderiv ℝ χ' (X p)) v
      refine he.trans (Finset.sum_congr rfl fun j _ => ?_)
      exact congrArg (fun t : ℝ => t * ((A p).adjugate.mulVec v) j) ((hread p).2 j)
    unfold H G
    rw [indicator_of_mem hp, indicator_of_mem hp, ← hflux]
    unfold b
    rw [hval]
    ring

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalFluxOfTheCutoffTestHasExactlyOneMinorTerm
