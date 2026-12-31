import KnotHolonomy.ProofExecution20261113.OriginalNormalFrameTransitionReadsItsSourceAngle
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsReadActualBoundaryRates
import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions

open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed (sourceAngularForm)

open KnotHolonomy.ProofExecution20261113.OriginalNormalFrameTransitionReadsItsSourceAngle
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsReadActualBoundaryRates

local notation "I" => 𝓡∂ 2
local notation "J" => 𝓡 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "φ" => Completion.surfaceCore

namespace KnotHolonomy.ProofExecution20261113.OriginalSameNormalVectorGivesMatchingCorrectedPotentials

private theorem rotated {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : Fin 2 → V) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hm : M = !![M 0 0, -(M 1 0); M 1 0, M 0 0])
    (hb : ∀ j, b j = ∑ i, M i j • a i) (z : ℂ) :
    let g := (⟨M 0 0, M 1 0⟩ : ℂ)
    let E := Complex.orthonormalBasisOneI.repr
    E z 0 • b 0 + E z 1 • b 1 =
      E (g * z) 0 • a 0 + E (g * z) 1 • a 1 := by
  intro g E
  have h01 : M 0 1 = -M 1 0 := congrArg (fun N => N 0 1) hm
  have h11 : M 1 1 = M 0 0 := congrArg (fun N => N 1 1) hm
  rw [hb 0, hb 1, Fin.sum_univ_two, Fin.sum_univ_two, h01, h11]
  change z.re • _ + z.im • _ = (M 0 0 * z.re - M 1 0 * z.im) • a 0 +
    (M 0 0 * z.im + M 1 0 * z.re) • a 1
  simp only [smul_add, smul_smul, add_smul, smul_neg, neg_smul, mul_comm, sub_eq_add_neg]
  abel

private theorem eq_angular {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) (f g : PuncturedSource d → ℂ) (h : f =ᶠ[𝓝 p] g) :
    sourceAngularForm d f p = sourceAngularForm d g p := by
  have hd : mvfderiv I f p = mvfderiv I g p := by
    unfold mvfderiv
    rw [h.mfderiv_eq]
    rfl
  unfold sourceAngularForm
  rw [hd, h.eq_of_nhds]

theorem the_same_normal_vector_gives_matching_corrected_potentials :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d)
      (U : Set (PuncturedSource d)) (fa fb : PuncturedSource d → ℂ),
    IsOpen U → U ⊆ goodCorePatch d a ∩ goodCorePatch d b →
    ContMDiffOn I 𝓘(ℝ,ℂ) ∞ fa U → (∀ p ∈ U, fa p ≠ 0) →
    ContMDiffOn I 𝓘(ℝ,ℂ) ∞ fb U → (∀ p ∈ U, fb p ≠ 0) →
    let M := fun p : PuncturedSource d => CompletionOrientedNormalFrame.frameTransition d a b (φ d p)
    let g := fun p => (⟨M p 0 0, M p 1 0⟩ : ℂ)
    let E := Complex.orthonormalBasisOneI.repr
    let same := fun p => CompletionOrientedNormalFrame.normalVector d a (φ d p) (E (fa p)) =
      CompletionOrientedNormalFrame.normalVector d b (φ d p) (E (fb p))
    let agree := fun p => physicalChartCorePotential d a p + sourceAngularForm d fa p =
      physicalChartCorePotential d b p + sourceAngularForm d fb p
    (∀ p ∈ U, same p ↔ fa p = g p * fb p) ∧
    (∀ p ∈ U, (∀ᶠ q in 𝓝 p, fa q = g q * fb q) → agree p) ∧
    ((∀ p ∈ U, fa p = g p * fb p) → ∀ p ∈ U, agree p) ∧
    ((∀ p ∈ U, same p) → ∀ p ∈ U, agree p) := by
  intro K d a b U fa fb ho hu _hfa _hna hfb hnb M g E same agree
  let := (G₀ d).ambientCharts
  let := (G₀ d).ambientManifold
  let := (G₀ d).surfaceCharts
  let := (G₀ d).surfaceManifold
  obtain ⟨_,hs,hn,hd⟩ := the_normal_frame_transition_reads_its_source_angle d a b
  have hg : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ g U := hs.mono hu
  have hz (p) (hp : p ∈ U) : g p ≠ 0 :=
    norm_ne_zero_iff.mp ((hn p (hu hp)).trans_ne one_ne_zero)
  have hm := (the_actual_logarithmic_form_reads_products_inverses_and_rims d U g ho hg hz).1
    fb hfb hnb
  have hsame (p : PuncturedSource d) (hp : p ∈ U) : same p ↔ fa p = g p * fb p := by
    have hv : φ d p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
        CompletionNormalQuotientLocalFactory.localBaseSet d b := by
      rw [← (CompletionOrientedNormalFrame.surfaceChart_spec d a).1,
          ← (CompletionOrientedNormalFrame.surfaceChart_spec d b).1]
      exact hu hp
    have hr := (CompletionOrientedNormalFrame.frameTransition_spec d a b).2 _ hv
    have he : CompletionOrientedNormalFrame.normalVector d b (φ d p) (E (fb p)) =
        CompletionOrientedNormalFrame.normalVector d a (φ d p) (E (g p * fb p)) := by
      have expand (c : Completion.Surface d) (u : Model 2) :
          CompletionOrientedNormalFrame.normalVector d c (φ d p) u =
          u 0 • CompletionOrientedNormalFrame.orientedNormalFrame d c 0 (φ d p) +
            u 1 • CompletionOrientedNormalFrame.orientedNormalFrame d c 1 (φ d p) := by
        change innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) u •
            CompletionOrientedNormalFrame.orientedNormalFrame d c 0 (φ d p) +
          innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1) u •
            CompletionOrientedNormalFrame.orientedNormalFrame d c 1 (φ d p) = _
        simp [innerSL_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      rw [expand, expand]
      exact rotated (fun i => CompletionOrientedNormalFrame.orientedNormalFrame d a i (φ d p))
        (fun i => CompletionOrientedNormalFrame.orientedNormalFrame d b i (φ d p))
        (M p) hr.2.2.2.1 hr.2.2.1 (fb p)
    have hinj : Injective (CompletionOrientedNormalFrame.normalVector d a (φ d p)) :=
      Function.LeftInverse.injective (g := CompletionOrientedNormalFrame.normalCoordinates d a (φ d p))
        (CompletionOrientedNormalFrame.normalCoordinates_spec d a (φ d p) hv.1).1
    unfold same
    rw [he, hinj.eq_iff, E.injective.eq_iff]
  have hlocal (p : PuncturedSource d) (hp : p ∈ U)
      (h : ∀ᶠ q in 𝓝 p, fa q = g q * fb q) : agree p := by
    unfold agree
    rw [eq_angular d p fa (fun q => g q * fb q) h, hm p hp, ← hd p (hu hp)]
    abel
  have hglobal (h : ∀ p ∈ U, fa p = g p * fb p) (p : PuncturedSource d) (hp : p ∈ U) :
      agree p := hlocal p hp (Filter.eventually_of_mem (ho.mem_nhds hp) h)
  exact ⟨hsame, hlocal, hglobal, fun h => hglobal fun p hp => (hsame p hp).mp (h p hp)⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d)
      (U : Set (PuncturedSource d)) (fa fb : PuncturedSource d → ℂ),
    IsOpen U → U ⊆ goodCorePatch d a ∩ goodCorePatch d b →
    ContMDiffOn I 𝓘(ℝ,ℂ) ∞ fa U → (∀ p ∈ U, fa p ≠ 0) →
    ContMDiffOn I 𝓘(ℝ,ℂ) ∞ fb U → (∀ p ∈ U, fb p ≠ 0) →
    let M := fun p : PuncturedSource d => CompletionOrientedNormalFrame.frameTransition d a b (φ d p)
    let g := fun p => (⟨M p 0 0, M p 1 0⟩ : ℂ)
    let E := Complex.orthonormalBasisOneI.repr
    let same := fun p => CompletionOrientedNormalFrame.normalVector d a (φ d p) (E (fa p)) =
      CompletionOrientedNormalFrame.normalVector d b (φ d p) (E (fb p))
    let agree := fun p => physicalChartCorePotential d a p + sourceAngularForm d fa p =
      physicalChartCorePotential d b p + sourceAngularForm d fb p
    (∀ p ∈ U, same p ↔ fa p = g p * fb p) ∧
    (∀ p ∈ U, (∀ᶠ q in 𝓝 p, fa q = g q * fb q) → agree p) ∧
    ((∀ p ∈ U, fa p = g p * fb p) → ∀ p ∈ U, agree p) ∧
    ((∀ p ∈ U, same p) → ∀ p ∈ U, agree p) := the_same_normal_vector_gives_matching_corrected_potentials

end KnotHolonomy.ProofExecution20261113.OriginalSameNormalVectorGivesMatchingCorrectedPotentials
