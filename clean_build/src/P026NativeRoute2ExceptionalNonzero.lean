import P026NativeRoute2NonzeroImages

/-! Nonvanishing on the literal exceptional spheres, using the original
north/south parameterizations on two compact disks. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2

universe u v

def sphereParameter (b : Bool) (q : Model 2) : BlowupSphere :=
  if b then southSphere (Complex.orthonormalBasisOneI.repr.symm q)
  else northSphere (Complex.orthonormalBasisOneI.repr.symm q)

theorem sphereParameter_smooth (b : Bool) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (sphereParameter b) := by
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (Complex.orthonormalBasisOneI.repr.symm : Model 2 → ℂ) :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff
  cases b
  · exact northSphere_smooth.comp he
  · exact southSphere_smooth.comp he

theorem northSlope_norm_le_one (s : BlowupSphere) (hs : 0 ≤ blowupHeight s) :
    ‖northSlope s‖ ≤ 1 := by
  have hr := blowupSphere_relation s
  rw [Complex.normSq_eq_norm_sq] at hr
  have hn : ‖blowupComplex s‖ ≤ 1 := by
    nlinarith [sq_nonneg (blowupHeight s), norm_nonneg (blowupComplex s)]
  have hd : 0 < 1 + blowupHeight s := by linarith
  change ‖blowupComplex s / ((1 + blowupHeight s : ℝ) : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  exact (div_le_one hd).mpr (hn.trans (by linarith))

theorem sphereParameter_compact_cover (s : BlowupSphere) :
    ∃ b : Bool, ∃ q ∈ Metric.closedBall (0 : Model 2) 1, sphereParameter b q = s := by
  by_cases hs : 0 ≤ blowupHeight s
  · refine ⟨false, Complex.orthonormalBasisOneI.repr (northSlope s), ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
        using northSlope_norm_le_one s hs
    · simp only [sphereParameter, Bool.false_eq_true, ↓reduceIte,
        LinearIsometryEquiv.symm_apply_apply]
      exact northSphere_northSlope s (by linarith)
  · have hflip : 0 ≤ blowupHeight (sphereFlip s) := by
      rw [sphereFlip_height]
      linarith
    refine ⟨true, Complex.orthonormalBasisOneI.repr (southSlope s), ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map,
        southSlope] using northSlope_norm_le_one (sphereFlip s) hflip
    · simp only [sphereParameter, ↓reduceIte, LinearIsometryEquiv.symm_apply_apply]
      exact southSphere_southSlope s (by linarith)

variable {ι : Type v} [Fintype ι] {M : Type}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- Arbitrary smooth images of finitely many literal BlowupSpheres. -/
theorem exists_nonzero_on_blowupSphere_images
    (B : NativeSU2Bundle.{u} M) (f : ι → BlowupSphere → M)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓡 4) ∞ (f i))
    (s : (x : M) → B.Fiber x)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model B.Fiber)))
    (D : Set M) (hD : IsClosed D) (hsD : ∀ x ∈ D, s x ≠ 0) :
    ∃ s' : (x : M) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, s' x⟩ : TotalSpace SU2Model B.Fiber)) ∧
      (∀ x ∈ D, s' x = s x) ∧ ∀ i, ∀ q : BlowupSphere, s' (f i q) ≠ 0 := by
  let g : (ι × Bool) → Model 2 → M := fun i q => f i.1 (sphereParameter i.2 q)
  have hg : ∀ i, ContMDiff (𝓡 2) (𝓡 4) ∞ (g i) :=
    fun i => (hf i.1).comp (sphereParameter_smooth i.2)
  obtain ⟨s', hs', hD', hnz⟩ := exists_nonzero_on_allCompactSmoothImages B g hg
    (fun _ => Metric.closedBall 0 1) (fun _ => isCompact_closedBall 0 1) s hs D hD hsD
  refine ⟨s', hs', hD', fun i q => ?_⟩
  obtain ⟨b, v, hv, hq⟩ := sphereParameter_compact_cover q
  have h : s' (f i (sphereParameter b v)) ≠ 0 := hnz (i,b) v hv
  rw [hq] at h
  exact h

#print axioms sphereParameter_compact_cover
#print axioms exists_nonzero_on_blowupSphere_images

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
