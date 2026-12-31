import KnotHolonomy.Dots.Development.SphereIntegration.CompactExtension
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrientation
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.Jacobian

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
set_option maxHeartbeats 23500000

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalConeCoordinatesReadAllPhysicalDerivativesAndAdjugateFluxes

theorem the_actual_coordinate_extensions_read_the_physical_columns_and_the_entire_adjugate_flux_in_the_positive_frame :
  ∀ (K : Representative) (ν : ℝ),
    let μ := patchedConeMeasure K ν
    let X := complementCoordinates K 1
    let U : Set R3 := complementCoordinateOpen K 1
    let e := patchedConeFrame K ν 1
    let M := fun p => (nativeFrameCoordinateRows K 1 p (e p)).transpose
    (∀ q : Complement K → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ q →
      let q' := complementCoordinateExtension K 1 q
      ContDiffOn ℝ ∞ q' U ∧ ∀ p, q' (X p) = q p ∧
        ∀ j, fderiv ℝ q' (X p) (fun i => M p i j) = mvfderiv (𝓡 3) q p (e p j)) ∧
    (∀ χ : Complement K → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      let χ' := complementCoordinateExtension K 1 χ
      ContDiff ℝ ∞ χ' ∧ HasCompactSupport χ' ∧ tsupport χ' ⊆ U ∧
        ∀ p, χ' (X p) = χ p ∧
          ∀ j, fderiv ℝ χ' (X p) (fun i => M p i j) = mvfderiv (𝓡 3) χ p (e p j)) ∧
    ∀ F : R3 → R3,
      let u : Fin 3 → R3 := fun j => Pi.single j 1
      let D := fun x => Matrix.of fun (i j : Fin 3) => fderiv ℝ F x (u j) i
      let A := fun p => Matrix.of fun (i j : Fin 3) =>
        fderiv ℝ F (X p) (fun k => M p k j) i
      ∀ p, A p = D (X p) * M p ∧
        ∀ (L : R3 →L[ℝ] ℝ) (v : R3),
          L ((D (X p)).adjugate.mulVec v) * (M p).det =
            ∑ j, L (fun i => M p i j) * ((A p).adjugate.mulVec v) j := by
  intro K ν μ X U e M
  have hder {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (f : Complement K → V) (hf : ContDiffOn ℝ ∞ (complementCoordinateExtension K 1 f) U)
      (p : Complement K) (j : Fin 3) :
      fderiv ℝ (complementCoordinateExtension K 1 f) (X p) (fun i => M p i j) =
        mvfderiv (𝓡 3) f p (e p j) := by
    have hg := hf.contDiffAt ((complementCoordinateOpen K 1).isOpen.mem_nhds
      (complementCoordinates_mem K 1 p))
    have he : complementCoordinateExtension K 1 f ∘ complementCoordinates K 1 = f :=
      funext (complementCoordinateExtension_apply K 1 f)
    conv_rhs => rw [← he]
    rw [mvfderiv_comp p (hg.differentiableAt (by simp)).mdifferentiableAt
      ((complementCoordinates_contMDiff K 1).mdifferentiable (by simp) p), mvfderiv_eq_fderiv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro q hq q'
    have hc : ContDiffOn ℝ ∞ q' U := by
      have hsub : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, ℂ) ∞
          (fun x : complementCoordinateOpen K 1 => q' x) := by
        have he : (fun x : complementCoordinateOpen K 1 => q' x) =
            q ∘ (complementCoordinateDiffeomorph K 1).symm := by
          funext x
          exact Subtype.val_injective.extend_apply _ _ x
        rw [he]
        exact hq.comp (complementCoordinateDiffeomorph K 1).symm.contMDiff
      intro x hx
      let y : complementCoordinateOpen K 1 := ⟨x, hx⟩
      have ha : ContMDiffAt 𝓘(ℝ, R3) 𝓘(ℝ, ℂ) ∞ q' y :=
        (contMDiffAt_subtype_iff (f := q') (x := y)).mp (hsub y)
      exact ha.contDiffAt.contDiffWithinAt
    exact ⟨hc, fun p => ⟨complementCoordinateExtension_apply K 1 q p, hder q hc p⟩⟩
  · intro χ hχ hs χ'
    have hc : ContDiff ℝ ∞ χ' := complementCoordinateExtension_contDiff K 1 hs hχ
    exact ⟨hc, complementCoordinateExtension_hasCompactSupport K 1 hs,
      complementCoordinateExtension_tsupport_subset K 1 hs,
      fun p => ⟨complementCoordinateExtension_apply K 1 χ p, hder χ hc.contDiffOn p⟩⟩
  · intro F u D A p
    have hsum (v : R3) : (∑ j, v j • u j) = v := by
      funext i
      simp [u, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    have hcols (B : Matrix (Fin 3) (Fin 3) ℝ) (v : R3) :
        B.mulVec v = ∑ j, v j • (fun i => B i j) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hD (x v : R3) : (D x).mulVec v = fderiv ℝ F x v := by
      rw [hcols]
      conv_rhs => rw [← hsum v, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    have hA : A p = D (X p) * M p := by
      apply Matrix.ext
      intro i j
      exact congrFun (hD (X p) (fun k => M p k j)).symm i
    refine ⟨hA, ?_⟩
    intro L v
    have hmat : M p * (A p).adjugate = (M p).det • (D (X p)).adjugate := by
      rw [hA, Matrix.adjugate_mul_distrib, ← Matrix.mul_assoc, Matrix.mul_adjugate,
        smul_mul_assoc, one_mul]
    calc
      _ = L ((M p).det • ((D (X p)).adjugate.mulVec v)) := by
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = L ((M p).mulVec ((A p).adjugate.mulVec v)) := by
        rw [Matrix.mulVec_mulVec, hmat, Matrix.smul_mulVec]
      _ = _ := by
        rw [hcols, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, smul_eq_mul, mul_comm]

end KnotHolonomy.ProofExecution20261113.OriginalGlobalConeCoordinatesReadAllPhysicalDerivativesAndAdjugateFluxes
