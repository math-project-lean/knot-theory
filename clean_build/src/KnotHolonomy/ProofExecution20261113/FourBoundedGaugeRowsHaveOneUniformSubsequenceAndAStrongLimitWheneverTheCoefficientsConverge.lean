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

namespace KnotHolonomy.ProofExecution20261113.FourBoundedGaugeRowsHaveOneUniformSubsequenceAndAStrongLimitWheneverTheCoefficientsConverge

universe u

private def rowHolds {X H : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Set (X × H)) (Z : Set H) (M : X × H →L[ℝ] H →L[ℝ] H)
    (B : ℝ) (q : Fin 4 → X × H) (a : Fin 4 → Fin 4 → H) : Prop :=
  (∀ i, q i ∈ S ∧ ‖(q i).1‖ ≤ 1) ∧
    (∀ i j, a i j ∈ Z ∧ ‖a i j‖ ≤ B) ∧
    ∀ i, (q i).2 = ∑ j, M (q j) (a i j)

private theorem compactPrimitiveValues {X H : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : H →L[ℝ] X) (m : X →L[ℝ] ℝ) (k : ℝ → X)
    (S : Set (X × H)) (R : ℝ) (hR : 0 < R) (hk : Continuous k)
    (hL : IsCompact (closure (L '' Metric.closedBall (0 : H) 1)))
    (hS : ∀ q ∈ S, q.1 = L q.2 + k (m q.1)) :
    ∃ K : Set X, IsCompact K ∧
      ∀ q ∈ S, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ R → q.1 ∈ K := by
  let A := (fun x : X => R • x) '' closure (L '' Metric.closedBall (0 : H) 1)
  let C := k '' Metric.closedBall (0 : ℝ) ‖m‖
  have hA : IsCompact A := hL.image (continuous_const.smul continuous_id)
  have hC : IsCompact C := (isCompact_closedBall (0 : ℝ) ‖m‖).image hk
  refine ⟨(fun y : X × X => y.1 + y.2) '' (A ×ˢ C),
    (hA.prod hC).image (continuous_fst.add continuous_snd), ?_⟩
  intro q hq hq₁ hq₂
  let z := R⁻¹ • q.2
  have hz : z ∈ Metric.closedBall (0 : H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖z‖ = ‖q.2‖ / R := by
        change ‖R⁻¹ • q.2‖ = ‖q.2‖ / R
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm]
      _ ≤ 1 := (div_le_iff₀ hR).2 (by simpa using hq₂)
  have hscale : R • L z = L q.2 := by
    rw [← L.map_smul]
    simp [z, smul_smul, hR.ne']
  have hfirst : L q.2 ∈ A := by
    exact ⟨L z, subset_closure ⟨z, hz, rfl⟩, hscale⟩
  have hm : m q.1 ∈ Metric.closedBall (0 : ℝ) ‖m‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖m q.1‖ ≤ ‖m‖ * ‖q.1‖ := m.le_opNorm _
      _ ≤ ‖m‖ := by
        simpa using mul_le_mul_of_nonneg_left hq₁ (norm_nonneg m)
  exact ⟨(L q.2, k (m q.1)), ⟨hfirst, ⟨m q.1, hm, rfl⟩⟩, (hS q hq).symm⟩

private theorem compactValueSubsequence {X : Type u} [NormedAddCommGroup X]
    {K : Set X} (hK : IsCompact K) (x : ℕ → Fin 4 → X)
    (hx : ∀ n i, x n i ∈ K) :
    ∃ (φ : ℕ → ℕ) (v : Fin 4 → X), StrictMono φ ∧
      Tendsto (fun n => x (φ n)) atTop (𝓝 v) := by
  have hPi : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => K)) :=
    isCompact_univ_pi (fun _ => hK)
  have hxPi (n : ℕ) : x n ∈ Set.pi Set.univ (fun _ : Fin 4 => K) :=
    fun i _ => hx n i
  obtain ⟨v, _, φ, hφ, hv⟩ := hPi.isSeqCompact hxPi
  exact ⟨φ, v, hφ, hv⟩

private theorem convergeDerivatives {X H : Type u}
    [NormedAddCommGroup X] [NormedAddCommGroup H] [CompleteSpace H]
    (q : ℕ → Fin 4 → X × H) (a : ℕ → Fin 4 → Fin 4 → H)
    (v : Fin 4 → X) (b : Fin 4 → Fin 4 → H)
    (D : ℝ × ℝ → ℝ) (hD : Continuous D) (hD₀ : D (0, 0) = 0)
    (hq : Tendsto (fun n i => (q n i).1) atTop (𝓝 v))
    (ha : Tendsto a atTop (𝓝 b))
    (hDiff : ∀ n m i, ‖(q n i).2 - (q m i).2‖ ≤
      D (‖(fun j => (q n j).1) - (fun j => (q m j).1)‖, ‖a n - a m‖)) :
    ∃ z : Fin 4 → H, ∀ i, Tendsto (fun n => (q n i).2) atTop (𝓝 (z i)) := by
  let e := fun p : ℕ × ℕ => ‖(fun j => (q p.1 j).1) - (fun j => (q p.2 j).1)‖
  let f := fun p : ℕ × ℕ => ‖a p.1 - a p.2‖
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, dist_eq_norm] using
      cauchySeq_iff_tendsto_dist_atTop_0.mp hq.cauchySeq
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa only [f, dist_eq_norm] using
      cauchySeq_iff_tendsto_dist_atTop_0.mp ha.cauchySeq
  have hSmall : Tendsto (fun p => D (e p, f p)) atTop (𝓝 0) := by
    change Tendsto (D ∘ fun p => (e p, f p)) atTop (𝓝 0)
    rw [← hD₀]
    exact (hD.tendsto (0, 0)).comp (he.prodMk_nhds hf)
  have hCauchy (i : Fin 4) : CauchySeq (fun n => (q n i).2) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hSmall
    rw [dist_eq_norm]
    exact hDiff p.1 p.2 i
  choose z hz using fun i => cauchySeq_tendsto_of_complete (hCauchy i)
  exact ⟨z, hz⟩

private theorem rowLimit {X H : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Set (X × H)) (Z : Set H) (M : X × H →L[ℝ] H →L[ℝ] H)
    (B : ℝ) (q : ℕ → Fin 4 → X × H) (a : ℕ → Fin 4 → Fin 4 → H)
    (w : Fin 4 → X × H) (b : Fin 4 → Fin 4 → H)
    (hS : IsClosed S) (hZ : IsClosed Z)
    (hrow : ∀ n, rowHolds S Z M B (q n) (a n))
    (hq : Tendsto q atTop (𝓝 w)) (ha : Tendsto a atTop (𝓝 b)) :
    rowHolds S Z M B w b := by
  have hqAt (i : Fin 4) : Tendsto (fun n => q n i) atTop (𝓝 (w i)) :=
    tendsto_pi_nhds.mp hq i
  have haAt (i j : Fin 4) : Tendsto (fun n => a n i j) atTop (𝓝 (b i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ha i) j
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j => ⟨?_, ?_⟩, fun i => ?_⟩
  · exact hS.mem_of_tendsto (hqAt i) (Eventually.of_forall fun n => ((hrow n).1 i).1)
  · exact le_of_tendsto' ((continuous_fst.tendsto (w i)).comp (hqAt i)).norm (fun n => ((hrow n).1 i).2)
  · exact hZ.mem_of_tendsto (haAt i j)
      (Eventually.of_forall fun n => ((hrow n).2.1 i j).1)
  · exact le_of_tendsto' (haAt i j).norm (fun n => ((hrow n).2.1 i j).2)
  · have hEval : Continuous (fun p : (H →L[ℝ] H) × H => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hSum :
        Tendsto (fun n => ∑ j, M (q n j) (a n i j)) atTop (𝓝 (∑ j, M (w j) (b i j))) := by
      refine tendsto_finsetSum Finset.univ (fun j _ => ?_)
      exact (hEval.tendsto _).comp
        (((M.continuous.tendsto (w j)).comp (hqAt j)).prodMk_nhds (haAt i j))
    exact tendsto_nhds_unique ((continuous_snd.tendsto (w i)).comp (hqAt i))
      (hSum.congr (fun n => ((hrow n).2.2 i).symm))

theorem the_compact_value_projection_and_row_modulus_give_one_subsequence_and_each_strong_closed_graph_limit :
  ∀ (X H F : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (S₀ : Set (X × H)) (Z₀ : Set H) (J : H →L[ℝ] F)
      (c : ℝ) (M : X × H →L[ℝ] H →L[ℝ] H), 0 < c →
      IsClosed S₀ → IsClosed Z₀ →
      ∀ (L : H →L[ℝ] X) (m : X →L[ℝ] ℝ) (k : ℝ → X), Continuous k →
      IsCompact (closure (L '' Metric.closedBall (0 : H) 1)) →
      (∀ q ∈ S₀, q.1 = L q.2 + k (m q.1)) →
      (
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
              (1 + c * d B₀ 1 0 * ‖J‖) * f)) →
      let row := fun (B₀ : ℝ) (u : Fin 4 → X × H) (a : Fin 4 → Fin 4 → H) =>
        (∀ i, u i ∈ S₀ ∧ ‖(u i).1‖ ≤ 1) ∧ (∀ i j, a i j ∈ Z₀ ∧ ‖a i j‖ ≤ B₀) ∧
        ∀ i, (u i).2 = ∑ j, M (u j) (a i j)
      ∀ B₀ : ℝ, 0 ≤ B₀ →
      ∀ (u : ℕ → Fin 4 → X × H) (a : ℕ → Fin 4 → Fin 4 → H),
        (∀ n, row B₀ (u n) (a n)) →
        ∃ (φ : ℕ → ℕ) (v : Fin 4 → X), StrictMono φ ∧
          Tendsto (fun n i => (u (φ n) i).1) atTop (𝓝 v) ∧
          ∀ (ψ : ℕ → ℕ) (b : Fin 4 → Fin 4 → H), StrictMono ψ →
            Tendsto (fun n => a (φ (ψ n))) atTop (𝓝 b) →
            ∃ w : Fin 4 → X × H, Tendsto (fun n => u (φ (ψ n))) atTop (𝓝 w) ∧
              (∀ i, (w i).1 = v i) ∧ row B₀ w b := by
  intro X H F _ _ _ _ _ _ _ S₀ Z₀ J c M _ hClosedS hClosedZ L m k hk hL hS hEst
  dsimp only at hEst ⊢
  intro B₀ hB u a hrow
  let d := fun (e f : ℝ) => 4 * ‖J‖ * (e * B₀ + f)
  let R₀ := 4 * ((1 + c * d 1 0 * ‖J‖) * B₀)
  let R := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have huBound (n : ℕ) (i : Fin 4) : ‖(u n i).2‖ ≤ R := by
    have hi : ‖(u n i).2‖ ≤ R₀ := ((hEst B₀ hB (u n) (a n) (hrow n)).1 i).2
    exact hi.trans (le_max_right _ _)
  obtain ⟨K, hK, hmem⟩ := compactPrimitiveValues L m k S₀ R hR hk hL hS
  obtain ⟨φ, v, hφ, hv⟩ := compactValueSubsequence hK (fun n i => (u n i).1)
    (fun n i => hmem _ ((hrow n).1 i).1 ((hrow n).1 i).2 (huBound n i))
  refine ⟨φ, v, hφ, hv, ?_⟩
  intro ψ b hψ hb
  let q := fun n => u (φ (ψ n))
  let α := fun n => a (φ (ψ n))
  have hqv : Tendsto (fun n i => (q n i).1) atTop (𝓝 v) :=
    hv.comp hψ.tendsto_atTop
  have hqRow (n : ℕ) : rowHolds S₀ Z₀ M B₀ (q n) (α n) := hrow (φ (ψ n))
  let D := fun p : ℝ × ℝ =>
    4 * ((p.1 + c * d p.1 p.2 * ‖J‖) * B₀ + (1 + c * d 1 0 * ‖J‖) * p.2)
  have hD : Continuous D := by
    dsimp [D, d]
    fun_prop
  have hD₀ : D (0, 0) = 0 := by simp [D, d]
  have hDiff (n l : ℕ) (i : Fin 4) :
      ‖(q n i).2 - (q l i).2‖ ≤
        D (‖(fun j => (q n j).1) - (fun j => (q l j).1)‖, ‖α n - α l‖) := by
    let x := (fun j => (q n j).1) - (fun j => (q l j).1)
    let y := α n - α l
    have hx (j : Fin 4) : ‖(q n j).1 - (q l j).1‖ ≤ ‖x‖ :=
      norm_le_pi_norm x j
    have hy (i j : Fin 4) : ‖α n i j - α l i j‖ ≤ ‖y‖ :=
      (norm_le_pi_norm (y i) j).trans (norm_le_pi_norm y i)
    exact ((hEst B₀ hB (q n) (α n) (hqRow n)).2 (q l) (α l) (hqRow l)
      ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y) hx hy i).2
  obtain ⟨z, hz⟩ := convergeDerivatives q α v b D hD hD₀ hqv hb hDiff
  let w := fun i => (v i, z i)
  have hw : Tendsto q atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr (fun i => (tendsto_pi_nhds.mp hqv i).prodMk_nhds (hz i))
  exact ⟨w, hw, fun _ => rfl, rowLimit S₀ Z₀ M B₀ q α w b hClosedS hClosedZ hqRow hw hb⟩

end KnotHolonomy.ProofExecution20261113.FourBoundedGaugeRowsHaveOneUniformSubsequenceAndAStrongLimitWheneverTheCoefficientsConverge
