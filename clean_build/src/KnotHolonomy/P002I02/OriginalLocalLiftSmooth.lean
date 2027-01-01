import KnotHolonomy.P002I02.OriginalSmoothSectionValue
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! Smoothness of the original cover readout. All frames below are the
unitary frames supplied by the same original `S`; auxiliary smooth sections
are used only to detect the smoothness of this fixed frame readout. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalRankTwoSmoothBundle :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffVectorBundle ∞ ASDSectors.SU2Model S.bundle.Fiber (𝓡 4) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.bundle.bundle.normedFiber
  let := S.bundle.bundle.totalTopology
  let := S.bundle.bundle.fiberBundle
  let := S.bundle.bundle.realVectorBundle
  let := S.bundle.bundle.smoothVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4)
      (ASDGeometry.Complement S.completion) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback ASDSectors.SU2Model S.bundle.AmbientFiber (𝓡 4)
    inc

theorem exists_originalRankTwoSmoothSection_value
    (q : ASDGeometry.Complement S.completion) (a : S.bundle.Fiber q) :
    ∃ s : ASDAdjoint.OriginalSection S.bundle,
      ASDAdjoint.SmoothOriginalSection S.bundle s ∧ s q = a := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := originalRankTwoSmoothBundle S
  let : LocallyCompactSpace (ASDGeometry.Complement S.completion) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement S.completion)
  classical
  let t : ∀ y : ASDGeometry.Complement S.completion, Set (S.bundle.Fiber y) :=
    fun y => if h : y = q then {h.symm ▸ a} else univ
  have ht (y : ASDGeometry.Complement S.completion) : Convex ℝ (t y) := by
    dsimp [t]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
  have hloc : ∀ x : ASDGeometry.Complement S.completion,
      ∃ U ∈ 𝓝 x, ∃ s : ASDAdjoint.OriginalSection S.bundle,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun y => (⟨y, s y⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) U ∧
        ∀ y ∈ U, s y ∈ t y := by
    intro x
    by_cases hx : x = q
    · subst x
      obtain ⟨U, hU, hs⟩ := FiberBundle.exists_contMDiffOn_extend
        (k := ∞) (𝓡 4) ASDSectors.SU2Model a
      refine ⟨U, hU, FiberBundle.extend ASDSectors.SU2Model a, hs, ?_⟩
      intro y hy
      by_cases h : y = q
      · subst y
        simp [t]
      · simp [t, h]
    · refine ⟨{q}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hx),
        (fun _ => 0), (contMDiff_zeroSection ℝ S.bundle.Fiber).contMDiffOn, ?_⟩
      intro y hy
      have h : y ≠ q := by simpa using hy
      simp [t, h]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 4)
    (F_fiber := ASDSectors.SU2Model) (n := ⊤) S.bundle.Fiber t ht hloc
  refine ⟨s, s.contMDiff, ?_⟩
  simpa [t] using hs q

/-- The actual adjoint endomorphism acts smoothly on an actual rank-two
section, by the original end-bundle inclusion and the stock Hom-bundle API. -/
theorem originalAdjoint_action_smooth
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (s : ASDAdjoint.OriginalSection S.bundle)
    (hs : ASDAdjoint.SmoothOriginalSection S.bundle s) :
    ASDAdjoint.SmoothOriginalSection S.bundle
      (fun q => ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  exact (S.adjoint.inclusion_smooth.comp hT).clm_bundle_apply hs

/-- Finite-column assembly is only an auxiliary linear map in the original
rank-two model. It does not change the adjoint norm or fiber. -/
def originalRankTwoColumnAssembly :
    (Fin (Module.finrank ℝ ASDSectors.SU2Model) → ASDSectors.SU2Model) →L[ℝ]
      (ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) :=
  LinearMap.toContinuousLinearMap {
    toFun w := (stdOrthonormalBasis ℝ ASDSectors.SU2Model).toBasis.constrL w
    map_add' a b := by
      ext v
      simp only [Module.Basis.constrL_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib,
        add_apply]
    map_smul' r a := by
      ext v
      simp only [Module.Basis.constrL_apply, Pi.smul_apply, RingHom.id_apply,
        smul_apply]
      simp only [smul_comm (_ : ℝ) r, Finset.smul_sum] }

theorem originalRankTwoColumnAssembly_basis
    (w : Fin (Module.finrank ℝ ASDSectors.SU2Model) → ASDSectors.SU2Model)
    (i : Fin (Module.finrank ℝ ASDSectors.SU2Model)) :
    originalRankTwoColumnAssembly w ((stdOrthonormalBasis ℝ ASDSectors.SU2Model) i) = w i := by
  exact (stdOrthonormalBasis ℝ ASDSectors.SU2Model).toBasis.constrL_basis w i

/-- Recover a smooth operator from its values on a smoothly varying frame
which equals the fixed basis at the point. This is a local proof tool only. -/
theorem originalOperator_smooth_of_frame_values
    (U : TopologicalSpace.Opens (Model 4)) (z : U)
    (P Q L : U → ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model)
    (hP : ContMDiffAt 𝓘(ℝ, Model 4)
      𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞ P z)
    (hQ : ContMDiffAt 𝓘(ℝ, Model 4)
      𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞ Q z)
    (hPz : P z = ContinuousLinearMap.id ℝ ASDSectors.SU2Model)
    (hQP : ∀ y, Q y = (L y).comp (P y)) :
    ContMDiffAt 𝓘(ℝ, Model 4)
      𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞ L z := by
  have hinv : (P z).IsInvertible := by
    rw [hPz]
    exact ⟨ContinuousLinearEquiv.refl ℝ ASDSectors.SU2Model, rfl⟩
  have hPi := (hinv.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp z hP
  have heq : (fun y => (Q y).comp (P y).inverse) =ᶠ[𝓝 z] L := by
    filter_upwards [hP.continuousAt.eventually hinv.eventually_nhds] with y hy
    rw [hQP y, ContinuousLinearMap.comp_assoc, hy.self_comp_inverse,
      ContinuousLinearMap.comp_id]
  exact (hQ.clm_comp hPi).congr_of_eventuallyEq heq.symm

/-- The original adjoint lift is smooth on its actual off-axis source.
The proof uses the original frame-conjugation and frame-evaluation fields;
no extra regularity assumption on this lift is introduced. -/
theorem originalLocalLift_smooth
    (p : Completion.Surface d)
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T) :
    ContDiffOn ℝ ∞ (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T)
      (ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  classical
  intro x hx
  let C := S.atlas.charts p
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart, C.offAxis_open⟩
  let z : U := ⟨x, hx⟩
  let b := stdOrthonormalBasis ℝ ASDSectors.SU2Model
  choose s hs hvalue using fun i : Fin (Module.finrank ℝ ASDSectors.SU2Model) =>
    exists_originalRankTwoSmoothSection_value S (ASDAdjoint.coverPoint nu C.chart z)
      ((C.unitaryFrame z).symm (b i))
  let P : U → ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model := fun y =>
    originalRankTwoColumnAssembly
      (fun i => C.unitaryFrame y (s i (ASDAdjoint.coverPoint nu C.chart y)))
  let Q : U → ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model := fun y =>
    originalRankTwoColumnAssembly
      (fun i => C.unitaryFrame y (ASDAdjoint.AdjointFiber.toEnd _
        (T (ASDAdjoint.coverPoint nu C.chart y)) (s i (ASDAdjoint.coverPoint nu C.chart y))))
  let L : U → ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model := fun y =>
    ASDAdjoint.AdjointFiber.realEndInclusion ASDSectors.SU2Model
      (C.fiberIsometry y (T (ASDAdjoint.coverPoint nu C.chart y)))
  have hP : ContMDiff 𝓘(ℝ, Model 4)
      𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞ P :=
    originalRankTwoColumnAssembly.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr (fun i => C.frame_evaluation_smooth (s i) (hs i)))
  have hQ : ContMDiff 𝓘(ℝ, Model 4)
      𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞ Q :=
    originalRankTwoColumnAssembly.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr (fun i => C.frame_evaluation_smooth _
        (originalAdjoint_action_smooth S T hT (s i) (hs i))))
  have hPz : P z = ContinuousLinearMap.id ℝ ASDSectors.SU2Model := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    change originalRankTwoColumnAssembly _ (b i) = b i
    rw [originalRankTwoColumnAssembly_basis, hvalue i]
    exact (C.unitaryFrame z).apply_symm_apply (b i)
  have hQP : ∀ y, Q y = (L y).comp (P y) := by
    intro y
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    change originalRankTwoColumnAssembly _ (b i) =
      L y (originalRankTwoColumnAssembly _ (b i))
    rw [originalRankTwoColumnAssembly_basis, originalRankTwoColumnAssembly_basis]
    change C.unitaryFrame y
        (ASDAdjoint.AdjointFiber.toEnd _ (T (ASDAdjoint.coverPoint nu C.chart y))
          (s i (ASDAdjoint.coverPoint nu C.chart y))) =
      ASDAdjoint.AdjointFiber.toEnd _
        (C.fiberIsometry y (T (ASDAdjoint.coverPoint nu C.chart y)))
        (C.unitaryFrame y (s i (ASDAdjoint.coverPoint nu C.chart y)))
    rw [C.frame_conjugation]
    simp [ASDAdjoint.conjugateInFrame]
  have hL := originalOperator_smooth_of_frame_values U z P Q L (hP z) (hQ z) hPz hQP
  have hinj : Function.Injective
      (ASDAdjoint.AdjointFiber.realEndInclusion ASDSectors.SU2Model) := by
    intro a b hab
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun f : ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model => f v) hab
  obtain ⟨R, hR⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  have hRL := R.contDiff.contMDiff.contMDiffAt.comp z hL
  have heq : (fun y : U => R (L y)) =
      (fun y : U => ASDAdjoint.localLift S.bundle C T y.val) := by
    funext y
    rw [show R (L y) = C.fiberIsometry y (T (ASDAdjoint.coverPoint nu C.chart y))
      from hR _]
    simp [ASDAdjoint.localLift]
  simp only [Function.comp_def] at hRL
  rw [heq] at hRL
  exact (contMDiffAt_subtype_iff.mp hRL).contDiffAt.contDiffWithinAt

#print axioms originalRankTwoSmoothBundle
#print axioms exists_originalRankTwoSmoothSection_value
#print axioms originalAdjoint_action_smooth
#print axioms originalRankTwoColumnAssembly
#print axioms originalRankTwoColumnAssembly_basis
#print axioms originalOperator_smooth_of_frame_values
#print axioms originalLocalLift_smooth

end KnotHolonomy.P002I02
