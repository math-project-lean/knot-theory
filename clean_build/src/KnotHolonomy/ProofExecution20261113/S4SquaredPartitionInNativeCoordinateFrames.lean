import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.S4CommonSpinorSquaredPartition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

open Set Function Filter Bundle Manifold Module
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric
open scoped BigOperators Manifold ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4SquaredPartitionInNativeCoordinateFrames

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B264:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0973c9573047_B264_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B264" then
    IO.FS.withFile "B264_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def originalChart (c : Bool) : OpenPartialHomeomorph S4 E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private def south : S4 :=
  ⟨-RoundS4CyclicGeometry.north, mem_sphere_zero_iff_norm.mpr RoundS4CyclicGeometry.neg_north_norm⟩

private def north : S4 :=
  ⟨RoundS4CyclicGeometry.north, mem_sphere_zero_iff_norm.mpr RoundS4CyclicGeometry.north_norm⟩

private theorem south_ne_north : south ≠ north := by
  intro h
  have hCoord := congrArg (fun p : S4 => (p : E5) (0 : Fin 5)) h
  have hNorth : (RoundS4CyclicGeometry.north : E5) 0 = (1 : ℝ) := by
    simp [RoundS4CyclicGeometry.north]
  have hSouth : (south : E5) 0 = (-1 : ℝ) := by simp [south, hNorth]
  rw [hSouth, show (north : E5) 0 = (1 : ℝ) from hNorth] at hCoord
  norm_num at hCoord

private theorem chart_target (c : Bool) : (originalChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem chart_inverse (c : Bool) (x : E4) : (originalChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem chart_at_sphereMap (c : Bool) (x : E4) : originalChart c (sphereMap c x) = x := by
  rw [← chart_inverse c x]
  exact (originalChart c).right_inv (by rw [chart_target]; exact Set.mem_univ _)

private theorem sphereMap_at_chart (c : Bool) (p : S4) (hp : p ∈ (originalChart c).source) :
    sphereMap c (originalChart c p) = p := by
  rw [← chart_inverse c (originalChart c p)]
  exact (originalChart c).left_inv hp

private theorem sphereMap_range (c : Bool) : Set.range (sphereMap c) = (originalChart c).source := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rw [← chart_inverse c x]
    exact (originalChart c).map_target (by rw [chart_target]; exact Set.mem_univ _)
  · intro hp
    exact ⟨originalChart c p, sphereMap_at_chart c p hp⟩

private theorem compact_chart_pullback (c : Bool) (f : S4 → ℝ)
    (hRange : tsupport f ⊆ Set.range (sphereMap c)) :
    HasCompactSupport (fun x : E4 => f (sphereMap c x)) ∧
      tsupport (fun x : E4 => f (sphereMap c x)) ⊆ sphereMap c ⁻¹' tsupport f := by
  let K := tsupport f
  have hKClosed : IsClosed K := isClosed_closure
  have hSource : K ⊆ (originalChart c).source := by
    rw [← sphereMap_range]
    exact hRange
  have hPreimage : sphereMap c ⁻¹' K = (originalChart c) '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨sphereMap c x, hx, chart_at_sphereMap c x⟩
    · rintro ⟨p, hp, rfl⟩
      change sphereMap c (originalChart c p) ∈ K
      rwa [sphereMap_at_chart c p (hSource hp)]
  have hCompact : IsCompact (sphereMap c ⁻¹' K) := by
    rw [hPreimage]
    exact hKClosed.isCompact.image_of_continuousOn ((originalChart c).continuousOn.mono hSource)
  have hPreClosed := hKClosed.preimage (sphereMap_smooth c ∞).continuous
  have hSupport : tsupport (fun x : E4 => f (sphereMap c x)) ⊆ sphereMap c ⁻¹' K := by
    apply closure_minimal _ hPreClosed
    intro x hx
    exact subset_closure hx
  exact ⟨hCompact.of_isClosed_subset isClosed_closure hSupport, hSupport⟩

private theorem tsupport_disjoint_open_zero {f : S4 → ℝ} {U : Set S4}
    (hU : IsOpen U) (hZero : ∀ p ∈ U, f p = 0) : tsupport f ⊆ Uᶜ := by
  apply closure_minimal _ hU.isClosed_compl
  intro p hp hpU
  exact hp (hZero p hpU)

run_cmd recordBoundary "ORIGINAL_CHARTS_AND_COMPACT_PULLBACK_END"

private theorem native_two_chart_cutoffs :
    ∃ g : Bool → S4 → ℝ,
      (∀ c, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (g c)) ∧
      (∀ c, tsupport (g c) ⊆ Set.range (sphereMap c)) ∧
      (∀ c p, 0 ≤ g c p) ∧
      (∀ p, ∑ c : Bool, (g c p) ^ 2 = 1) := by
  have hDisjoint : Disjoint ({south} : Set S4) {north} := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hn
    exact south_ne_north ((Set.mem_singleton_iff.mp hp).symm.trans (Set.mem_singleton_iff.mp hn))
  obtain ⟨t, hZero, hOne, hUnit⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
    isClosed_singleton isClosed_singleton hDisjoint (n := ⊤)
  let angle (p : S4) := (Real.pi / 2) * t p
  let g (c : Bool) (p : S4) :=
    if c then Real.cos (angle p) else Real.sin (angle p)
  have hAngle : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ angle :=
    (contMDiff_const (c := (Real.pi / 2))).mul t.contMDiff
  have hPiHalf : 0 ≤ Real.pi / 2 := by positivity
  have hAngleBounds (p : S4) : angle p ∈ Icc 0 (Real.pi / 2) := by
    exact ⟨mul_nonneg hPiHalf (hUnit p).1,
      by simpa only [angle, mul_one] using mul_le_mul_of_nonneg_left (hUnit p).2 hPiHalf⟩
  have hSmooth (c : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (g c) := by
    cases c
    · exact Real.contDiff_sin.contMDiff.comp hAngle
    · exact Real.contDiff_cos.contMDiff.comp hAngle
  obtain ⟨UZ, hUZ, hSouth, hZeroOn⟩ := eventually_nhdsSet_iff_exists.mp hZero
  obtain ⟨UO, hUO, hNorth, hOneOn⟩ := eventually_nhdsSet_iff_exists.mp hOne
  have hSinSupport : tsupport (g false) ⊆ UZᶜ := tsupport_disjoint_open_zero hUZ (by
    intro p hp
    simp [g, angle, hZeroOn p hp])
  have hCosSupport : tsupport (g true) ⊆ UOᶜ := tsupport_disjoint_open_zero hUO (by
    intro p hp
    simp [g, angle, hOneOn p hp, Real.cos_pi_div_two])
  have hSupport (c : Bool) : tsupport (g c) ⊆ Set.range (sphereMap c) := by
    rw [sphereMap_range]
    intro p hp
    cases c
    · apply (RoundS4CyclicGeometry.chartZero_source p).mpr
      intro h
      have hPole : p = south := Subtype.ext h
      exact (hSinSupport hp) (hSouth (by simp [hPole]))
    · apply (RoundS4CyclicGeometry.chartInfinity_source p).mpr
      intro h
      have hPole : p = north := Subtype.ext h
      exact (hCosSupport hp) (hNorth (by simp [hPole]))
  have hNonneg (c : Bool) (p : S4) : 0 ≤ g c p := by
    cases c
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (hAngleBounds p).1
        ((hAngleBounds p).2.trans (by linarith [Real.pi_pos]))
    · exact Real.cos_nonneg_of_mem_Icc
        ⟨(neg_nonpos.mpr hPiHalf).trans (hAngleBounds p).1, (hAngleBounds p).2⟩
  refine ⟨g, hSmooth, hSupport, hNonneg, ?_⟩
  intro p
  simpa only [Fintype.sum_bool, g, Bool.false_eq_true, if_false, if_true, add_comm] using
    Real.sin_sq_add_cos_sq (angle p)

run_cmd recordBoundary "SMOOTH_SINE_COSINE_POLE_CUTOFFS_END"

private theorem mvfderiv_finite_sum {ι : Type*} (s : Finset ι) (f : ι → S4 → ℝ)
    (hSmooth : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f i)) (p : S4)
    (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => ∑ i ∈ s, f i q) p v =
      ∑ i ∈ s, mvfderiv (𝓡 4) (f i) p v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mvfderiv_const, ContinuousLinearMap.zero_apply]
  | @insert i s hi ih =>
    have hSum : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => ∑ j ∈ s, f j q) :=
      ContMDiff.sum (t := s) (fun j _ => hSmooth j)
    have hSplit : (fun q : S4 => ∑ j ∈ insert i s, f j q) =
        f i + (fun q : S4 => ∑ j ∈ s, f j q) := by
      funext q
      simp only [Finset.sum_insert hi, Pi.add_apply]
    rw [hSplit, mvfderiv_add ((hSmooth i).mdifferentiableAt (by simp))
      (hSum.mdifferentiableAt (by simp)), ContinuousLinearMap.add_apply, ih, Finset.sum_insert hi]

private theorem exact_partition_derivative {ι : Type*} [Fintype ι] (f : ι → S4 → ℝ)
    (hSmooth : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f i))
    (hPartition : ∀ p, ∑ i, (f i p) ^ 2 = 1)
    (p : S4) (v : TangentSpace (𝓡 4) p) :
    (∑ i, 2 * f i p * mvfderiv (𝓡 4) (f i) p v) = 0 := by
  have hDerivative (i : ι) :
      mvfderiv (𝓡 4) (fun q => (f i q) ^ 2) p v = 2 * f i p * mvfderiv (𝓡 4) (f i) p v := by
    have hi : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (f i) p :=
      (hSmooth i).mdifferentiableAt (by simp)
    simp only [pow_two]
    change mvfderiv (𝓡 4) (f i * f i) p v = _
    rw [mvfderiv_mul hi hi]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hConstant : (fun q : S4 => ∑ i, (f i q) ^ 2) = fun _ => (1 : ℝ) :=
    funext hPartition
  calc
    (∑ i, 2 * f i p * mvfderiv (𝓡 4) (f i) p v) =
        ∑ i, mvfderiv (𝓡 4) (fun q => (f i q) ^ 2) p v := by simp only [hDerivative]
    _ = mvfderiv (𝓡 4) (fun q => ∑ i, (f i q) ^ 2) p v :=
      (mvfderiv_finite_sum Finset.univ (fun i q => (f i q) ^ 2)
        (fun i => (hSmooth i).pow 2) p v).symm
    _ = 0 := by rw [hConstant, mvfderiv_const, ContinuousLinearMap.zero_apply]

run_cmd recordBoundary "EXACT_DERIVATIVE_CANCELLATION_END"

theorem exists_native_coordinate_and_unitary_squared_partition :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
      ∃ (n : ℕ) (a : Fin n → S4) (ψ : Fin n × Bool → S4 → ℝ),
        (∀ k : Fin n × Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ k)) ∧
        (∀ k : Fin n × Bool,
          let U := S4LocalTwistedCharts.plusBase E (a k.1) (a k.1) ∩
            S4LocalTwistedCharts.minusBase E (a k.1) (a k.1);
          let O := sphereMap k.2 ⁻¹' U;
          tsupport (ψ k) ⊆ U ∩ Set.range (sphereMap k.2) ∧
          HasCompactSupport (fun x : E4 => ψ k (sphereMap k.2 x)) ∧
          tsupport (fun x : E4 => ψ k (sphereMap k.2 x)) ⊆ O) ∧
        (∀ (k : Fin n × Bool) (p : S4), 0 ≤ ψ k p) ∧
        (∀ p : S4, (∑ k : Fin n × Bool, (ψ k p) ^ 2) = 1) ∧
        (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          (∑ k : Fin n × Bool, 2 * ψ k p * mvfderiv (𝓡 4) (ψ k) p v) = 0) := by
  intro E
  obtain ⟨n, a, ρ, hρ, hρSupport, hρNonneg, hρSquared⟩ :=
    S4CommonSpinorSquaredPartition.exists_common_spinor_squared_partition E
  obtain ⟨g, hg, hgSupport, hgNonneg, hgSquared⟩ := native_two_chart_cutoffs
  let ψ (k : Fin n × Bool) (p : S4) := ρ k.1 p * g k.2 p
  have hSmooth (k : Fin n × Bool) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ k) :=
    (hρ k.1).mul (hg k.2)
  have hSquared (p : S4) : (∑ k : Fin n × Bool, (ψ k p) ^ 2) = 1 := by
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin n, ∑ c : Bool, (ρ i p * g c p) ^ 2) = _
    simp_rw [mul_pow, ← Finset.mul_sum, hgSquared, mul_one]
    exact hρSquared p
  refine ⟨n, a, ψ, hSmooth, ?_, fun k p => mul_nonneg (hρNonneg k.1 p) (hgNonneg k.2 p),
    hSquared, exact_partition_derivative ψ hSmooth hSquared⟩
  intro k
  let U := S4LocalTwistedCharts.plusBase E (a k.1) (a k.1) ∩
    S4LocalTwistedCharts.minusBase E (a k.1) (a k.1)
  have hCommon : tsupport (ψ k) ⊆ U :=
    (tsupport_mul_subset_left (f := ρ k.1) (g := g k.2)).trans (hρSupport k.1)
  have hChart : tsupport (ψ k) ⊆ Set.range (sphereMap k.2) :=
    (tsupport_mul_subset_right (f := ρ k.1) (g := g k.2)).trans (hgSupport k.2)
  obtain ⟨hCompact, hSupport⟩ := compact_chart_pullback k.2 (ψ k) hChart
  exact ⟨fun _ hp => ⟨hCommon hp, hChart hp⟩, hCompact, hSupport.trans (Set.preimage_mono hCommon)⟩

run_cmd recordBoundary "NATIVE_COORDINATE_PARTITION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SquaredPartitionInNativeCoordinateFrames

set_option linter.ambiguousOpen false
