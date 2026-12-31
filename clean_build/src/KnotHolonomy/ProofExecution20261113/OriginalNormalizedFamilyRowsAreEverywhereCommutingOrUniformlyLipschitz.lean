import KnotHolonomy.ProofExecution20261113.OriginalNormalizedFamiliesCommuteOnTheWholeCorrectionTubeAndMatchTheRawExterior
import KnotHolonomy.ProofExecution20261113.OriginalRawSourceFamiliesAreUniformlyLipschitzOnEveryCompactExterior
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison

open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000


open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open MeasureTheory
open KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle
set_option maxHeartbeats 23500000

open KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2
open Filter
set_option maxHeartbeats 26500000
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNormalizedFamiliesCommuteOnTheWholeCorrectionTubeAndMatchTheRawExterior
open OriginalRawSourceFamiliesAreUniformlyLipschitzOnEveryCompactExterior

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedFamilyRowsAreEverywhereCommutingOrUniformlyLipschitz

private def pack : (Fin 3 → Matrix2) →ₗ[ℝ] Triples where
  toFun := traceRows
  map_add' a b := by
    apply PiLp.ext
    intro p
    exact smul_add ((Real.sqrt 2)⁻¹) (a p.1 p.2.1 p.2.2) (b p.1 p.2.1 p.2.2)
  map_smul' c a := by
    apply PiLp.ext
    intro p
    exact smul_comm ((Real.sqrt 2)⁻¹) c (a p.1 p.2.1 p.2.2)

local notation "H₀" => KnotHolonomy.Analysis.SU2AngularConnection.H

private theorem diagonal_difference_zero {K : Representative} (ν : ℕ)
    (A B : SmoothConnection K) (p : Complement K)
    (hA : ∀ v, ∃ z : ℝ, A.val p v = z • H₀)
    (hB : ∀ v, ∃ z : ℝ, B.val p v = z • H₀) : quadraticRows ν A B p = 0 := by
  let e := patchedConeFrame K (ν : ℝ) 1 p
  let b := fun i => A.val p (e i) - B.val p (e i)
  have hb (i : Fin 3) : ∃ z : ℝ, b i = z • H₀ := by
    obtain ⟨s,hs⟩ := hA (e i)
    obtain ⟨t,ht⟩ := hB (e i)
    exact ⟨s - t,by unfold b; rw [hs,ht,sub_smul]⟩
  have hcomm (i j : Fin 3) : b i * b j - b j * b i = 0 := by
    obtain ⟨s,hs⟩ := hb i
    obtain ⟨t,ht⟩ := hb j
    rw [hs,ht,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm s t,sub_self]
  apply PiLp.ext
  intro i
  change (Real.sqrt 2)⁻¹ •
    (b (coneHodgeFirst i.1) * b (coneHodgeSecond i.1) -
      b (coneHodgeSecond i.1) * b (coneHodgeFirst i.1)) i.2.1 i.2.2 = (0 : ℂ)
  rw [hcomm,Matrix.zero_apply,smul_zero]

theorem each_of_the_actual_two_normalized_families_has_zero_quadratic_terms_or_a_uniform_row_estimate :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let U := birthTargetTerminalParameter m hm
    let Ω : ℝ → ℝ := fun u => birthPhaseAngle m u / (2 * Real.pi)
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let J := Icc (0 : ℝ) U
    ∀ (ν : ℕ), 0 < (ν : ℝ) →
    let ctrl := fun (A : ℝ → SmoothConnection K) =>
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ J, ∀ t ∈ J, ∀ p,
        (quadraticRows ν (A t) (A s) p = 0 ∧ quadraticRows ν (A s) (A t) p = 0) ∨
        ‖formRows ν (A t) p - formRows ν (A s) p‖ ≤ C * |t - s|
    ∀ (ι : ℝ → fullBirthParameterOpen m hm) (R F : ℝ → SmoothConnection K),
      (∀ t ∈ J, (ι t).val = t) →
      (∀ t ∈ J, (R t).val = (referenceB m hm (Ω t)).form) →
      (∀ t ∈ J, (F t).val = (fullNativeB m hm (ι t)).form) →
      ctrl R ∧ ctrl F := by
  classical
  intro m hm U Ω K J ν hν ctrl ι R F hι hR hF
  let V := complementTubeBall K (SourceOriginalCollarGaugeNormalization.sourceRadius m hm)
  obtain ⟨_,_,hc,hin,hout⟩ :=
    the_two_actual_normalized_families_are_diagonal_on_the_entire_correction_tube_and_equal_the_raw_forms_off_it
      m hm
  have hraw :=
    the_same_raw_full_and_reference_forms_have_their_true_uniform_native_time_bounds_in_every_spatial_row
      m hm ν hν ι hι Vᶜ hc
  choose c hnon hbound using hraw
  let D := ∑ i : Fin 3, c i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hnon i
  have hle (i : Fin 3) : c i ≤ D :=
    Finset.single_le_sum (f := c) (fun j _ => hnon j) (Finset.mem_univ i)
  let L : (Fin 3 → Matrix2) →L[ℝ] Triples := pack.toContinuousLinearMap
  let e := fun (p : Complement K) i => patchedConeFrame K (ν : ℝ) 1 p i
  have hctrl (A : ℝ → SmoothConnection K)
      (hd : ∀ t ∈ J, ∀ p ∈ V, ∀ v, ∃ z : ℝ, (A t).val p v = z • H₀)
      (hl : ∀ s ∈ J, ∀ t ∈ J, ∀ p ∉ V, ∀ i,
        ‖(A t).val p (e p i) - (A s).val p (e p i)‖ ≤ c i * |t - s|) :
      ctrl A := by
    refine ⟨‖L‖ * D,mul_nonneg (norm_nonneg _) hD,?_⟩
    intro s hs t ht p
    by_cases hp : p ∈ V
    · exact Or.inl ⟨diagonal_difference_zero ν _ _ p (hd t ht p hp) (hd s hs p hp),
        diagonal_difference_zero ν _ _ p (hd s hs p hp) (hd t ht p hp)⟩
    right
    let X := fun (u : ℝ) (i : Fin 3) => (A u).val p (e p i)
    have hX : ‖X t - X s‖ ≤ D * |t - s| := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD (abs_nonneg _))).mpr
      intro i
      exact (hl s hs t ht p hp i).trans (mul_le_mul_of_nonneg_right (hle i) (abs_nonneg _))
    change ‖L (X t) - L (X s)‖ ≤ ‖L‖ * D * |t - s|
    rw [← map_sub,mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg L))
  constructor
  · apply hctrl
    · intro t ht p hp v
      rw [hR t ht]
      exact (hin p hp).1 (Ω t) v
    · intro s hs t ht p hp i
      rw [hR t ht,hR s hs,(hout p hp).1 (Ω t),(hout p hp).1 (Ω s)]
      exact (hbound i p hp s hs t ht).2
  · apply hctrl
    · intro t ht p hp v
      rw [hF t ht]
      exact (hin p hp).2 (ι t) v
    · intro s hs t ht p hp i
      rw [hF t ht,hF s hs,(hout p hp).2 (ι t),(hout p hp).2 (ι s)]
      exact (hbound i p hp s hs t ht).1

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedFamilyRowsAreEverywhereCommutingOrUniformlyLipschitz
