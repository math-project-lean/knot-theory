import P026NativeRoute2NonzeroImage
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
universe u
variable {M : Type}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- A genuine global smooth test section of the original bundle realizes any
specified original fibre vector at one point. -/
theorem exists_nativeBundle_globalSection_value
    (B : NativeSU2Bundle.{u} M) (p : M) (v : B.Fiber p) :
    ∃ T : (x : M) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, T x⟩ : TotalSpace SU2Model B.Fiber)) ∧ T p = v := by
  let e := trivializationAt SU2Model B.Fiber p
  obtain ⟨b, hb, hbp, hbsupp, _⟩ :=
    exists_nativeBundlePatchBump B p ∅ isClosed_empty (notMem_empty p)
  let c := e.continuousLinearMapAt ℂ p v
  refine ⟨actualFrameConstantPatch B e (fun _ => 0) b c, ?_, ?_⟩
  · exact actualFrameConstantPatch_contMDiff B e (fun _ => 0) b
      (contMDiff_zeroSection ℝ B.Fiber) hb hbsupp c
  · change 0 + b p • e.symmL ℂ p (e.continuousLinearMapAt ℂ p v) = v
    rw [hbp, one_smul, zero_add,
      e.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt SU2Model B.Fiber p)]

/-- Continuity of the difference in the same original fibre, proved in native
bundle coordinates. This also applies to sections defined only on a closed set. -/
theorem nativeBundle_continuous_sub
    (B : NativeSU2Bundle.{u} M) {X : Type*} [TopologicalSpace X]
    (f : X → M) (s t : (q : X) → B.Fiber (f q))
    (hs : Continuous (fun q => (⟨f q, s q⟩ : TotalSpace SU2Model B.Fiber)))
    (ht : Continuous (fun q => (⟨f q, t q⟩ : TotalSpace SU2Model B.Fiber))) :
    Continuous (fun q => (⟨f q, s q - t q⟩ : TotalSpace SU2Model B.Fiber)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hs' := (FiberBundle.continuousAt_totalSpace SU2Model
    (fun r => (⟨f r, s r⟩ : TotalSpace SU2Model B.Fiber)) (x₀ := q)).mp hs.continuousAt
  have ht' := (FiberBundle.continuousAt_totalSpace SU2Model
    (fun r => (⟨f r, t r⟩ : TotalSpace SU2Model B.Fiber)) (x₀ := q)).mp ht.continuousAt
  apply (FiberBundle.continuousAt_totalSpace SU2Model
    (fun r => (⟨f r, s r - t r⟩ : TotalSpace SU2Model B.Fiber))).mpr
  refine ⟨hs'.1, ?_⟩
  let e := trivializationAt SU2Model B.Fiber (f q)
  have he : f ⁻¹' e.baseSet ∈ 𝓝 q := hs'.1.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt SU2Model B.Fiber (f q)))
  have heq : (fun r => (e ⟨f r, s r - t r⟩).2) =ᶠ[𝓝 q]
      (fun r => (e ⟨f r, s r⟩).2 - (e ⟨f r, t r⟩).2) := by
    filter_upwards [he] with r hr
    rw [← e.continuousLinearMapAt_apply_of_mem ℂ hr,
      ← e.continuousLinearMapAt_apply_of_mem ℂ hr,
      ← e.continuousLinearMapAt_apply_of_mem ℂ hr, map_sub]
  exact (hs'.2.sub ht'.2).congr_of_eventuallyEq heq

/-- The original smoothly varying Hermitian norm is continuous along every
continuous section, including sections defined on a compact/closed carrier. -/
theorem nativeBundle_continuous_norm
    (B : NativeSU2Bundle.{u} M) {X : Type*} [TopologicalSpace X]
    (f : X → M) (s : (q : X) → B.Fiber (f q))
    (hs : Continuous (fun q => (⟨f q, s q⟩ : TotalSpace SU2Model B.Fiber))) :
    Continuous (fun q => ‖s q‖) := by
  have hsq : Continuous (fun q => ‖s q‖ ^ 2) :=
    B.normSquare_smooth.continuous.comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm] using
    Real.continuous_sqrt.comp hsq

/-- Smooth approximation of an actual continuous, nowhere-zero section on a
closed subset of the original ambient bundle. No continuous extension of that
section to the ambient manifold is assumed. -/
theorem exists_smooth_nonzero_on_closed_of_continuous
    (B : NativeSU2Bundle.{u} M) (K : Set M) (hK : IsClosed K)
    (σ : (q : K) → B.Fiber q.val)
    (hσ : Continuous (fun q : K => (⟨q.val, σ q⟩ : TotalSpace SU2Model B.Fiber)))
    (hσnz : ∀ q : K, σ q ≠ 0) :
    ∃ s : (x : M) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, s x⟩ : TotalSpace SU2Model B.Fiber)) ∧
      (∀ q : K, ‖s q.val - σ q‖ < ‖σ q‖ / 2) ∧
      ∀ x ∈ K, s x ≠ 0 := by
  classical
  let C (x : M) : Set (B.Fiber x) :=
    if hx : x ∈ K then Metric.ball (σ ⟨x, hx⟩) (‖σ ⟨x, hx⟩‖ / 2) else univ
  have hconv : ∀ x, Convex ℝ (C x) := by
    intro x
    by_cases hx : x ∈ K
    · simpa only [C, dif_pos hx] using convex_ball (σ ⟨x, hx⟩) (‖σ ⟨x, hx⟩‖ / 2)
    · simpa only [C, dif_neg hx] using (convex_univ : Convex ℝ (univ : Set (B.Fiber x)))
  have hlocal : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ T : (y : M) → B.Fiber y,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (⟨y, T y⟩ : TotalSpace SU2Model B.Fiber)) U ∧
      ∀ y ∈ U, T y ∈ C y := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨T, hT, hTx⟩ := exists_nativeBundle_globalSection_value B x (σ ⟨x, hx⟩)
      have hcT : Continuous (fun q : K => (⟨q.val, T q.val⟩ : TotalSpace SU2Model B.Fiber)) :=
        hT.continuous.comp continuous_subtype_val
      have hdiff := nativeBundle_continuous_sub B (fun q : K => q.val)
        (fun q => T q.val) σ hcT hσ
      have hnd := nativeBundle_continuous_norm B (fun q : K => q.val)
        (fun q => T q.val - σ q) hdiff
      have hns := nativeBundle_continuous_norm B (fun q : K => q.val) σ hσ
      have hnear : ∀ᶠ q : K in 𝓝 (⟨x, hx⟩ : K), ‖T q.val - σ q‖ < ‖σ q‖ / 2 :=
        hnd.continuousAt.eventually_lt (hns.div_const 2).continuousAt (by
          rw [hTx, sub_self, norm_zero]
          exact half_pos (norm_pos_iff.mpr (hσnz ⟨x, hx⟩)))
      obtain ⟨U, hU, hUc⟩ := (mem_nhds_subtype K (⟨x, hx⟩ : K)
        {q : K | ‖T q.val - σ q‖ < ‖σ q‖ / 2}).mp hnear
      refine ⟨U, hU, T, hT.contMDiffOn, ?_⟩
      intro y hy
      by_cases hyK : y ∈ K
      · simpa only [C, dif_pos hyK, Metric.mem_ball, dist_eq_norm, Set.mem_setOf_eq] using hUc (show (⟨y, hyK⟩ : K) ∈ Subtype.val ⁻¹' U from hy)
      · simp only [C, dif_neg hyK, mem_univ]
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx, (fun _ => 0),
        (contMDiff_zeroSection ℝ B.Fiber).contMDiffOn, ?_⟩
      intro y hy
      simp only [C, dif_neg hy, mem_univ]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡 4) B.Fiber C hconv hlocal (n := (⊤ : ℕ∞))
  have happrox (q : K) : ‖s q.val - σ q‖ < ‖σ q‖ / 2 := by
    simpa only [C, dif_pos q.property, Metric.mem_ball, dist_eq_norm] using hs q.val
  refine ⟨s, s.contMDiff, happrox, ?_⟩
  intro x hx heq
  have ha := happrox (⟨x, hx⟩ : K)
  rw [heq, zero_sub, norm_neg] at ha
  have hn := norm_pos_iff.mpr (hσnz (⟨x, hx⟩ : K))
  linarith

#print axioms exists_smooth_nonzero_on_closed_of_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
