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

namespace KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure

universe u

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

section Representatives

variable {Ω V F : Type u} [MeasurableSpace Ω]
  {μ : Measure Ω} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F]

/-- A finite eventual bound passes to the almost-everywhere limit. -/
private theorem six_le_of_ae_limit
    {f : ℕ → Ω → F} {g : Ω → F} {C : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ n, MemLp (f n) 6 μ)
    (hg : AEStronglyMeasurable g μ)
    (ht : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 (g p)))
    (hbound : ∀ᶠ n in atTop, (eLpNorm (f n) 6 μ).toReal ≤ C) :
    eLpNorm g 6 μ ≤ ENNReal.ofReal C := by
  apply Lp.eLpNorm_le_of_ae_tendsto ?_ (fun n => (hf n).aestronglyMeasurable) hg ht
  filter_upwards [hbound] with n hn
  apply (ENNReal.toReal_le_toReal (hf n).eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
  rwa [ENNReal.toReal_ofReal hC]

variable [NormedSpace ℝ F]

/-- The limits use the given pointwise readout of the actual L² representatives. -/
private theorem six_on_closure
    (W : Submodule ℝ (Lp V 2 μ)) (R : V →L[ℝ] F) (K : ℝ) (hK : 0 < K)
    (hW : ∀ z ∈ W, MemLp (fun p => R (z p)) 6 μ ∧
      (eLpNorm (fun p => R (z p)) 6 μ).toReal ≤ K * ‖z‖)
    (z : Lp V 2 μ) (hz : z ∈ closure (W : Set (Lp V 2 μ))) :
    MemLp (fun p => R (z p)) 6 μ ∧
      (eLpNorm (fun p => R (z p)) 6 μ).toReal ≤ K * ‖z‖ := by
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  obtain ⟨s, hs, hsAE⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  let f (n : ℕ) (p : Ω) := R (w (s n) p)
  let g (p : Ω) := R (z p)
  have hf (n : ℕ) : MemLp (f n) 6 μ := (hW _ (hw (s n))).1
  have hg : AEStronglyMeasurable g μ :=
    R.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable z)
  have hfg : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 (g p)) := by
    filter_upwards [hsAE] with p hp
    exact R.continuous.continuousAt.tendsto.comp hp
  have hNorm : Tendsto (fun n => K * ‖w (s n)‖) atTop (𝓝 (K * ‖z‖)) :=
    (hlim.comp hs.tendsto_atTop).norm.const_mul K
  have hApprox (ε : ℝ) (hε : 0 < ε) :
      eLpNorm g 6 μ ≤ ENNReal.ofReal (K * ‖z‖ + ε) := by
    have hMargin : K * ‖z‖ < K * ‖z‖ + ε := lt_add_of_pos_right _ hε
    have hEventually : ∀ᶠ n in atTop,
        (eLpNorm (f n) 6 μ).toReal ≤ K * ‖z‖ + ε := by
      filter_upwards [hNorm.eventually (gt_mem_nhds hMargin)] with n hn
      exact ((hW _ (hw (s n))).2).trans (le_of_lt hn)
    have hNonneg : 0 ≤ K * ‖z‖ + ε :=
      add_nonneg (mul_nonneg hK.le (norm_nonneg _)) hε.le
    exact six_le_of_ae_limit hNonneg hf hg hfg hEventually
  have hMem : MemLp g 6 μ :=
    (hApprox 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hMem, ?_⟩
  by_contra! hLarge
  let ε := ((eLpNorm g 6 μ).toReal - K * ‖z‖) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hLarge)
  have hNonneg : 0 ≤ K * ‖z‖ + ε :=
    add_nonneg (mul_nonneg hK.le (norm_nonneg _)) hε.le
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hApprox ε hε)
  rw [ENNReal.toReal_ofReal hNonneg] at hReal
  change K * ‖z‖ < (eLpNorm g 6 μ).toReal at hLarge
  dsimp only [ε] at hReal
  linarith only [hReal, hLarge]

/-- Build the bounded linear reading on the closed subspace from its L⁶ representatives. -/
private theorem closed_reading
    (W : Submodule ℝ (Lp V 2 μ)) (R : V →L[ℝ] F) (K : ℝ) (hK : 0 < K)
    (hW : ∀ z ∈ W, MemLp (fun p => R (z p)) 6 μ ∧
      (eLpNorm (fun p => R (z p)) 6 μ).toReal ≤ K * ‖z‖) :
    ∃ A : W.topologicalClosure →L[ℝ] Lp F 6 μ, ‖A‖ ≤ K ∧
      ∀ z : W.topologicalClosure, ⇑(A z) =ᵐ[μ] fun p => R ((z : Lp V 2 μ) p) := by
  let g (z : W.topologicalClosure) (p : Ω) := R ((z : Lp V 2 μ) p)
  have hz (z : W.topologicalClosure) :
      MemLp (g z) 6 μ ∧ (eLpNorm (g z) 6 μ).toReal ≤ K * ‖z‖ :=
    six_on_closure W R K hK hW z z.property
  let a (z : W.topologicalClosure) : Lp F 6 μ := (hz z).1.toLp (g z)
  have ha (z : W.topologicalClosure) : ⇑(a z) =ᵐ[μ] g z := (hz z).1.coeFn_toLp
  let L : W.topologicalClosure →ₗ[ℝ] Lp F 6 μ :=
    { toFun := a
      map_add' := by
        intro z w
        apply Lp.ext
        filter_upwards [ha (z + w), ha z, ha w, Lp.coeFn_add (a z) (a w),
          Lp.coeFn_add (z : Lp V 2 μ) (w : Lp V 2 μ)] with p hp hzp hwp hout hin
        calc
          a (z + w) p = R (((z : Lp V 2 μ) + (w : Lp V 2 μ)) p) := hp
          _ = R ((z : Lp V 2 μ) p) + R ((w : Lp V 2 μ) p) := by
            rw [hin]; exact R.map_add _ _
          _ = a z p + a w p := by rw [hzp, hwp]
          _ = (a z + a w) p := hout.symm
      map_smul' := by
        intro c z
        apply Lp.ext
        filter_upwards [ha (c • z), ha z, Lp.coeFn_smul c (a z),
          Lp.coeFn_smul c (z : Lp V 2 μ)] with p hp hzp hout hin
        calc
          a (c • z) p = R ((c • (z : Lp V 2 μ)) p) := hp
          _ = c • R ((z : Lp V 2 μ) p) := by rw [hin]; exact R.map_smul _ _
          _ = c • a z p := by rw [hzp]
          _ = (c • a z) p := hout.symm }
  have hL (z : W.topologicalClosure) : ‖L z‖ ≤ K * ‖z‖ := by
    change ‖(hz z).1.toLp (g z)‖ ≤ K * ‖z‖
    rw [Lp.norm_toLp]
    exact (hz z).2
  refine ⟨L.mkContinuous K hL, L.mkContinuous_norm_le hK.le hL, ?_⟩
  exact ha

end Representatives

section OrthogonalExtension

variable {H E : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The values on a subspace with orthogonal projection and its complement determine the map. -/
private theorem eq_on_orthogonal_decomposition
    (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (A B : H →L[ℝ] E)
    (hS : ∀ x ∈ S, A x = B x)
    (hOrth : ∀ y ∈ Sᗮ, A y = B y) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro x
  let y := S.starProjection x
  let r := x - y
  have hy : y ∈ S := S.starProjection_apply_mem x
  have hr : r ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x
  have hx : r + y = x := sub_add_cancel x y
  calc
    A x = A r + A y := by rw [← hx, map_add]
    _ = B r + B y := by rw [hOrth r hr, hS y hy]
    _ = B x := by rw [← map_add, hx]

end OrthogonalExtension

theorem the_determined_sixth_power_reading_extends_to_all_limit_jets_with_its_original_bound :
  ∀ (Ω V F : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    let H := Lp V 2 μ
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    ∀ (W : Submodule ℝ H) (R : V →L[ℝ] F) (K : ℝ), 0 < K →
      (∀ z ∈ W, MemLp (fun p => R (z p)) 6 μ ∧
        (eLpNorm (fun p => R (z p)) 6 μ).toReal ≤ K * ‖z‖) →
      ∃ J : H →L[ℝ] Lp F 6 μ, ‖J‖ ≤ K ∧
        (∀ z ∈ closure (W : Set H), ⇑(J z) =ᵐ[μ] (fun p => R (z p))) ∧
        (∀ z ∈ Wᗮ, J z = 0) ∧
        (∀ J' : H →L[ℝ] Lp F 6 μ,
          (∀ z ∈ closure (W : Set H), ⇑(J' z) =ᵐ[μ] (fun p => R (z p))) →
          (∀ z ∈ Wᗮ, J' z = 0) → J' = J) := by
  intro Ω V F _ μ _ _ _ _ _ H W R K hK hW
  let S := W.topologicalClosure
  have hSClosed : IsClosed (S : Set H) := isClosed_closure
  let : CompleteSpace S := hSClosed.completeSpace_coe
  obtain ⟨A, hA, hRead⟩ := closed_reading W R K hK hW
  let P : H →L[ℝ] S := S.orthogonalProjectionOnto
  let J : H →L[ℝ] Lp F 6 μ := A.comp P
  have hP : ‖P‖ ≤ 1 := S.orthogonalProjectionOnto_norm_le
  have hNorm : ‖J‖ ≤ K := by
    calc
      ‖J‖ ≤ ‖A‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le A P
      _ ≤ K * 1 := mul_le_mul hA hP P.opNorm_nonneg hK.le
      _ = K := mul_one K
  have hOnClosure (z : H) (hz : z ∈ closure (W : Set H)) :
      ⇑(J z) =ᵐ[μ] fun p => R (z p) := by
    let zS : S := ⟨z, hz⟩
    have hPz : P z = zS := S.orthogonalProjectionOnto_mem_subspace_eq_self zS
    change ⇑(A (P z)) =ᵐ[μ] fun p => R (z p)
    rw [hPz]
    exact hRead zS
  have hOrthEq : Sᗮ = Wᗮ := Submodule.orthogonal_closure W
  have hOnOrthogonal (z : H) (hz : z ∈ Wᗮ) : J z = 0 := by
    have hzS : z ∈ Sᗮ := hOrthEq.symm ▸ hz
    have hPz : P z = 0 := S.orthogonalProjectionOnto_apply_of_mem_orthogonal hzS
    change A (P z) = 0
    rw [hPz, map_zero]
  refine ⟨J, hNorm, hOnClosure, hOnOrthogonal, ?_⟩
  intro J' hJ' hJ'Orth
  apply eq_on_orthogonal_decomposition S J' J
  · intro z hz
    exact Lp.ext ((hJ' z hz).trans (hOnClosure z hz).symm)
  · intro z hz
    have hzW : z ∈ Wᗮ := hOrthEq ▸ hz
    exact (hJ'Orth z hzW).trans (hOnOrthogonal z hzW).symm

end KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure

