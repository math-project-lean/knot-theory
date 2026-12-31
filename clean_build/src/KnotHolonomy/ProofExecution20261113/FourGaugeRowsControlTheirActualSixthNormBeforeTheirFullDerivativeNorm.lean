import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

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

namespace KnotHolonomy.ProofExecution20261113.FourGaugeRowsControlTheirActualSixthNormBeforeTheirFullDerivativeNorm

universe u

private theorem norm_four_sum_le {G : Type u} [NormedAddCommGroup G]
    (a : Fin 4 → G) (C : ℝ) (ha : ∀ j, ‖a j‖ ≤ C) :
    ‖∑ j, a j‖ ≤ 4 * C := by
  calc
    ‖∑ j, a j‖ ≤ ∑ j, ‖a j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, C := Finset.sum_le_sum fun j _ => ha j
    _ = 4 * C := by
      simp

private theorem row_slot_norm {X H F : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S₀ : Set (X × H)) (Z₀ : Set H) (J : H →L[ℝ] F)
    (M : X × H →L[ℝ] H →L[ℝ] H) (h0 : (0 : H) ∈ Z₀)
    (hDiff : ∀ q ∈ S₀, ∀ r ∈ S₀, ∀ z ∈ Z₀, ∀ w ∈ Z₀,
      ‖J (M q z - M r w)‖ ≤
        ‖q.1 - r.1‖ * (‖J‖ * ‖z‖) + ‖r.1‖ * (‖J‖ * ‖z - w‖))
    (B₀ : ℝ) (hB₀ : 0 ≤ B₀) (q : Fin 4 → X × H) (z : Fin 4 → H)
    (hq : ∀ j, q j ∈ S₀ ∧ ‖(q j).1‖ ≤ 1)
    (hz : ∀ j, z j ∈ Z₀ ∧ ‖z j‖ ≤ B₀) :
    ‖J (∑ j, M (q j) (z j))‖ ≤ 4 * ‖J‖ * (1 * B₀ + 0) := by
  rw [map_sum]
  have hTerm : ∀ j, ‖J (M (q j) (z j))‖ ≤ ‖J‖ * B₀ := by
    intro j
    have hRead : ‖J (M (q j) (z j))‖ ≤ ‖(q j).1‖ * (‖J‖ * ‖z j‖) := by
      simpa only [map_zero, sub_zero, sub_self, norm_zero, zero_mul, zero_add] using
        hDiff (q j) (hq j).1 (q j) (hq j).1 (z j) (hz j).1 0 h0
    calc
      ‖J (M (q j) (z j))‖ ≤ ‖(q j).1‖ * (‖J‖ * ‖z j‖) := hRead
      _ ≤ ‖(q j).1‖ * (‖J‖ * B₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz j).2 (norm_nonneg J))
          (norm_nonneg _)
      _ ≤ 1 * (‖J‖ * B₀) :=
        mul_le_mul_of_nonneg_right (hq j).2 (mul_nonneg (norm_nonneg J) hB₀)
      _ = ‖J‖ * B₀ := one_mul _
  calc
    ‖∑ j, J (M (q j) (z j))‖ ≤ 4 * (‖J‖ * B₀) := norm_four_sum_le _ _ hTerm
    _ = 4 * ‖J‖ * (1 * B₀ + 0) := by ring

private theorem row_slot_difference_norm {X H F : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S₀ : Set (X × H)) (Z₀ : Set H) (J : H →L[ℝ] F)
    (M : X × H →L[ℝ] H →L[ℝ] H)
    (hDiff : ∀ q ∈ S₀, ∀ r ∈ S₀, ∀ z ∈ Z₀, ∀ w ∈ Z₀,
      ‖J (M q z - M r w)‖ ≤
        ‖q.1 - r.1‖ * (‖J‖ * ‖z‖) + ‖r.1‖ * (‖J‖ * ‖z - w‖))
    (B₀ ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (q r : Fin 4 → X × H) (z w : Fin 4 → H)
    (hq : ∀ j, q j ∈ S₀) (hr : ∀ j, r j ∈ S₀ ∧ ‖(r j).1‖ ≤ 1)
    (hz : ∀ j, z j ∈ Z₀ ∧ ‖z j‖ ≤ B₀) (hw : ∀ j, w j ∈ Z₀)
    (hqr : ∀ j, ‖(q j).1 - (r j).1‖ ≤ ε) (hzw : ∀ j, ‖z j - w j‖ ≤ δ) :
    ‖J ((∑ j, M (q j) (z j)) - ∑ j, M (r j) (w j))‖ ≤
      4 * ‖J‖ * (ε * B₀ + δ) := by
  rw [← Finset.sum_sub_distrib, map_sum]
  have hTerm : ∀ j, ‖J (M (q j) (z j) - M (r j) (w j))‖ ≤ ‖J‖ * (ε * B₀ + δ) := by
    intro j
    have hFirst : ‖(q j).1 - (r j).1‖ * (‖J‖ * ‖z j‖) ≤ ε * (‖J‖ * B₀) :=
      mul_le_mul (hqr j) (mul_le_mul_of_nonneg_left (hz j).2 (norm_nonneg J))
        (mul_nonneg (norm_nonneg J) (norm_nonneg _)) hε
    have hSecond : ‖(r j).1‖ * (‖J‖ * ‖z j - w j‖) ≤ ‖J‖ * δ := by
      calc
        ‖(r j).1‖ * (‖J‖ * ‖z j - w j‖) ≤ ‖(r j).1‖ * (‖J‖ * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hzw j) (norm_nonneg J))
            (norm_nonneg _)
        _ ≤ 1 * (‖J‖ * δ) :=
          mul_le_mul_of_nonneg_right (hr j).2 (mul_nonneg (norm_nonneg J) hδ)
        _ = ‖J‖ * δ := one_mul _
    calc
      ‖J (M (q j) (z j) - M (r j) (w j))‖ ≤
          ‖(q j).1 - (r j).1‖ * (‖J‖ * ‖z j‖) + ‖(r j).1‖ * (‖J‖ * ‖z j - w j‖) :=
        hDiff (q j) (hq j) (r j) (hr j).1 (z j) (hz j).1 (w j) (hw j)
      _ ≤ ε * (‖J‖ * B₀) + ‖J‖ * δ := add_le_add hFirst hSecond
      _ = ‖J‖ * (ε * B₀ + δ) := by ring
  calc
    ‖∑ j, J (M (q j) (z j) - M (r j) (w j))‖ ≤ 4 * (‖J‖ * (ε * B₀ + δ)) :=
      norm_four_sum_le _ _ hTerm
    _ = 4 * ‖J‖ * (ε * B₀ + δ) := by ring

private theorem row_jet_norm {X H F : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : H →L[ℝ] F) (c : ℝ) (hc : 0 ≤ c) (M : X × H →L[ℝ] H →L[ℝ] H)
    (hMul : ∀ (x : X) (y z : H), ‖M (x,y) z‖ ≤
      (‖x‖ + c * ‖J y‖ * ‖J‖) * ‖z‖)
    (B₀ D : ℝ) (q : Fin 4 → X × H) (z : Fin 4 → H)
    (hq : ∀ j, ‖(q j).1‖ ≤ 1) (hRead : ∀ j, ‖J (q j).2‖ ≤ D)
    (hz : ∀ j, ‖z j‖ ≤ B₀) :
    ‖∑ j, M (q j) (z j)‖ ≤ 4 * ((1 + c * D * ‖J‖) * B₀) := by
  apply norm_four_sum_le
  intro j
  have hCoeff : ‖(q j).1‖ + c * ‖J (q j).2‖ * ‖J‖ ≤ 1 + c * D * ‖J‖ :=
    add_le_add (hq j) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hRead j) hc) (norm_nonneg J))
  calc
    ‖M (q j) (z j)‖ ≤ (‖(q j).1‖ + c * ‖J (q j).2‖ * ‖J‖) * ‖z j‖ :=
      hMul (q j).1 (q j).2 (z j)
    _ ≤ (1 + c * D * ‖J‖) * B₀ :=
      mul_le_mul hCoeff (hz j) (norm_nonneg _) (le_trans (by positivity) hCoeff)

private theorem row_jet_difference_norm {X H F : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : H →L[ℝ] F) (c : ℝ) (hc : 0 ≤ c) (M : X × H →L[ℝ] H →L[ℝ] H)
    (hMul : ∀ (x : X) (y z : H), ‖M (x,y) z‖ ≤
      (‖x‖ + c * ‖J y‖ * ‖J‖) * ‖z‖)
    (B₀ D D₀ ε δ : ℝ) (q r : Fin 4 → X × H) (z w : Fin 4 → H)
    (hr : ∀ j, ‖(r j).1‖ ≤ 1) (hrRead : ∀ j, ‖J (r j).2‖ ≤ D₀)
    (hz : ∀ j, ‖z j‖ ≤ B₀) (hqr : ∀ j, ‖(q j).1 - (r j).1‖ ≤ ε)
    (hzw : ∀ j, ‖z j - w j‖ ≤ δ) (hqrRead : ∀ j, ‖J ((q j).2 - (r j).2)‖ ≤ D) :
    ‖(∑ j, M (q j) (z j)) - ∑ j, M (r j) (w j)‖ ≤
      4 * ((ε + c * D * ‖J‖) * B₀ + (1 + c * D₀ * ‖J‖) * δ) := by
  rw [← Finset.sum_sub_distrib]
  apply norm_four_sum_le
  intro j
  have hSplit :
      M (q j) (z j) - M (r j) (w j) =
        M (q j - r j) (z j) + M (r j) (z j - w j) := by
    rw [map_sub, sub_apply, map_sub]
    abel
  have hCoeffDiff : ‖(q j).1 - (r j).1‖ + c * ‖J ((q j).2 - (r j).2)‖ * ‖J‖ ≤
      ε + c * D * ‖J‖ :=
    add_le_add (hqr j) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hqrRead j) hc) (norm_nonneg J))
  have hCoeffRight : ‖(r j).1‖ + c * ‖J (r j).2‖ * ‖J‖ ≤ 1 + c * D₀ * ‖J‖ :=
    add_le_add (hr j) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrRead j) hc) (norm_nonneg J))
  have hFirst : ‖M (q j - r j) (z j)‖ ≤ (ε + c * D * ‖J‖) * B₀ := by
    calc
      ‖M (q j - r j) (z j)‖ ≤
          (‖(q j).1 - (r j).1‖ + c * ‖J ((q j).2 - (r j).2)‖ * ‖J‖) * ‖z j‖ :=
        hMul (q j - r j).1 (q j - r j).2 (z j)
      _ ≤ (ε + c * D * ‖J‖) * B₀ :=
        mul_le_mul hCoeffDiff (hz j) (norm_nonneg _) (le_trans (by positivity) hCoeffDiff)
  have hSecond : ‖M (r j) (z j - w j)‖ ≤ (1 + c * D₀ * ‖J‖) * δ := by
    calc
      ‖M (r j) (z j - w j)‖ ≤ (‖(r j).1‖ + c * ‖J (r j).2‖ * ‖J‖) * ‖z j - w j‖ :=
        hMul (r j).1 (r j).2 (z j - w j)
      _ ≤ (1 + c * D₀ * ‖J‖) * δ :=
        mul_le_mul hCoeffRight (hzw j) (norm_nonneg _) (le_trans (by positivity) hCoeffRight)
  rw [hSplit]
  exact (norm_add_le _ _).trans (add_le_add hFirst hSecond)

theorem the_same_four_component_equations_bound_the_critical_slots_first_and_the_whole_jets_second :
  ∀ (X H F : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (S₀ : Set (X × H)) (Z₀ : Set H) (J : H →L[ℝ] F)
      (c : ℝ) (M : X × H →L[ℝ] H →L[ℝ] H), 0 < c → (0 : H) ∈ Z₀ →
      (∀ (u : X) (z w : H), ‖M (u,z) w‖ ≤
        (‖u‖ + c * ‖J z‖ * ‖J‖) * ‖w‖) →
      (∀ q ∈ S₀, ∀ r ∈ S₀, ∀ z ∈ Z₀, ∀ w ∈ Z₀,
        ‖J (M q z - M r w)‖ ≤
          ‖q.1 - r.1‖ * (‖J‖ * ‖z‖) + ‖r.1‖ * (‖J‖ * ‖z - w‖)) →
      let row := fun (B₀ : ℝ) (u : Fin 4 → X × H) (a : Fin 4 → Fin 4 → H) =>
        (∀ i, u i ∈ S₀ ∧ ‖(u i).1‖ ≤ 1) ∧ (∀ i j, a i j ∈ Z₀ ∧ ‖a i j‖ ≤ B₀) ∧
        ∀ i, (u i).2 = ∑ j, M (u j) (a i j)
      let d := fun (B₀ e f : ℝ) => 4 * ‖J‖ * (e * B₀ + f)
      ∀ B₀ : ℝ, 0 ≤ B₀ → ∀ (u : Fin 4 → X × H) (a : Fin 4 → Fin 4 → H), row B₀ u a →
        (∀ i, ‖J (u i).2‖ ≤ d B₀ 1 0 ∧
          ‖(u i).2‖ ≤ 4 * ((1 + c * d B₀ 1 0 * ‖J‖) * B₀)) ∧
        ∀ (v : Fin 4 → X × H) (b : Fin 4 → Fin 4 → H), row B₀ v b →
          ∀ e f : ℝ, 0 ≤ e → 0 ≤ f →
          (∀ j, ‖(u j).1 - (v j).1‖ ≤ e) → (∀ i j, ‖a i j - b i j‖ ≤ f) →
          ∀ i, ‖J ((u i).2 - (v i).2)‖ ≤ d B₀ e f ∧
            ‖(u i).2 - (v i).2‖ ≤ 4 * ((e + c * d B₀ e f * ‖J‖) * B₀ +
              (1 + c * d B₀ 1 0 * ‖J‖) * f) := by
  intro X H F _ _ _ _ _ _ S₀ Z₀ J c M hc h0 hMul hDiff
  dsimp only
  intro B₀ hB₀ u a hRowU
  rcases hRowU with ⟨hu, ha, hEqU⟩
  have hReadU : ∀ i, ‖J (u i).2‖ ≤ 4 * ‖J‖ * (1 * B₀ + 0) := by
    intro i
    rw [hEqU i]
    exact row_slot_norm S₀ Z₀ J M h0 hDiff B₀ hB₀ u (a i) hu (ha i)
  constructor
  · intro i
    refine ⟨hReadU i, ?_⟩
    rw [hEqU i]
    exact row_jet_norm J c hc.le M hMul B₀ _ u (a i)
      (fun j => (hu j).2) hReadU (fun j => (ha i j).2)
  · intro v b hRowV ε δ hε hδ huv hab
    rcases hRowV with ⟨hv, hb, hEqV⟩
    have hReadV : ∀ i, ‖J (v i).2‖ ≤ 4 * ‖J‖ * (1 * B₀ + 0) := by
      intro i
      rw [hEqV i]
      exact row_slot_norm S₀ Z₀ J M h0 hDiff B₀ hB₀ v (b i) hv (hb i)
    have hReadDiff : ∀ i, ‖J ((u i).2 - (v i).2)‖ ≤ 4 * ‖J‖ * (ε * B₀ + δ) := by
      intro i
      rw [hEqU i, hEqV i]
      exact row_slot_difference_norm S₀ Z₀ J M hDiff B₀ ε δ hε hδ u v (a i) (b i)
        (fun j => (hu j).1) hv (ha i) (fun j => (hb i j).1) huv (hab i)
    intro i
    refine ⟨hReadDiff i, ?_⟩
    rw [hEqU i, hEqV i]
    exact row_jet_difference_norm J c hc.le M hMul B₀ _ _ ε δ u v (a i) (b i)
      (fun j => (hv j).2) hReadV (fun j => (ha i j).2) huv (hab i) hReadDiff

end KnotHolonomy.ProofExecution20261113.FourGaugeRowsControlTheirActualSixthNormBeforeTheirFullDerivativeNorm
