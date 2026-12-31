import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! B66: fixed global specification for the actual selected bundle.
The constructor and its existence proof remain under development. -/
noncomputable section
open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.TrivialFramedSU2Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors

universe u

/-- Transport the Hermitian structure along down without replacing the norm. -/
private instance liftedHermitian : InnerProductSpace ℂ (ULift.{u} SU2Model) where
  __ := (inferInstance : NormedSpace ℂ (ULift.{u} SU2Model))
  inner v w := inner ℂ v.down w.down
  norm_sq_eq_re_inner v := by
    change ‖v.down‖ ^ 2 = RCLike.re (inner ℂ v.down v.down)
    exact norm_sq_eq_re_inner v.down
  conj_inner_symm v w := by
    change starRingEnd ℂ (inner ℂ w.down v.down) = inner ℂ v.down w.down
    exact inner_conj_symm v.down w.down
  add_left v w z := by
    change inner ℂ (v.down + w.down) z.down = _
    exact inner_add_left v.down w.down z.down
  smul_left v w c := by
    change inner ℂ (c • v.down) w.down = _
    exact inner_smul_left v.down w.down c
run_cmd do let err ← IO.getStderr; err.putStrLn "B66_BOUNDARY:BEGIN:NOT_PASS"; err.flush

section GlobalBundle
variable (M : Type) [TopologicalSpace M]

private abbrev LiftFiber (_ : M) := ULift.{u} SU2Model

private def totalEquiv : TotalSpace SU2Model (LiftFiber.{u} M) ≃ M × SU2Model where
  toFun p := (p.proj, p.snd.down)
  invFun p := ⟨p.1, ULift.up p.2⟩
  left_inv p := by cases p with | mk q v => cases v; rfl
  right_inv p := by cases p; rfl

private instance totalTopology : TopologicalSpace (TotalSpace SU2Model (LiftFiber.{u} M)) :=
  TopologicalSpace.induced (totalEquiv M) inferInstance

private def totalHomeomorph : TotalSpace SU2Model (LiftFiber.{u} M) ≃ₜ M × SU2Model :=
  (totalEquiv M).toHomeomorphOfIsInducing ⟨rfl⟩

private def globalTriv : Trivialization SU2Model (π SU2Model (LiftFiber.{u} M)) where
  toOpenPartialHomeomorph := (totalHomeomorph M).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

private instance globalLinearComplex : (globalTriv.{u} M).IsLinear ℂ where
  linear _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private instance globalLinearReal : (globalTriv.{u} M).IsLinear ℝ where
  linear _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "B66_BOUNDARY:TOTAL_TRIV:NOT_PASS"; err.flush

private instance globalFiberBundle : FiberBundle SU2Model (LiftFiber.{u} M) where
  totalSpaceMk_isInducing' q := by
    have h : IsInducing (fun v : ULift.{u} SU2Model => (q, v.down)) :=
      isInducing_const_prod.mpr (LinearIsometryEquiv.ulift ℂ SU2Model).toHomeomorph.isInducing
    convert (totalHomeomorph M).symm.isInducing.comp h using 1
    funext v
    cases v
    rfl
  trivializationAtlas' := {globalTriv M}
  trivializationAt' _ := globalTriv M
  mem_baseSet_trivializationAt' _ := mem_univ _
  trivialization_mem_atlas' _ := mem_singleton _

private theorem atlas_eq (e : Trivialization SU2Model (π SU2Model (LiftFiber.{u} M)))
    [h : MemTrivializationAtlas e] : e = globalTriv M := h.out

private theorem globalCoordChange (𝕜 : Type) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 SU2Model] [NormedSpace 𝕜 (ULift.{u} SU2Model)]
    [(globalTriv.{u} M).IsLinear 𝕜] (q : M) :
    (globalTriv M).coordChangeL 𝕜 (globalTriv M) q = ContinuousLinearMap.id 𝕜 SU2Model := by
  apply ContinuousLinearMap.ext
  intro v
  change (globalTriv M).coordChangeL 𝕜 (globalTriv M) q v = v
  rw [Trivialization.coordChangeL_apply _ _ ⟨mem_univ _, mem_univ _⟩]
  exact congrArg Prod.snd ((globalTriv M).apply_mk_symm (mem_univ q) v)

private instance globalVectorComplex : VectorBundle ℂ SU2Model (LiftFiber.{u} M) where
  trivialization_linear' e _ := by rw [atlas_eq M e]; infer_instance
  continuousOn_coordChange' e e' _ _ := by
    obtain rfl := atlas_eq M e
    obtain rfl := atlas_eq M e'
    simp only [globalCoordChange]
    exact continuous_const.continuousOn

private instance globalVectorReal : VectorBundle ℝ SU2Model (LiftFiber.{u} M) where
  trivialization_linear' e _ := by rw [atlas_eq M e]; infer_instance
  continuousOn_coordChange' e e' _ _ := by
    obtain rfl := atlas_eq M e
    obtain rfl := atlas_eq M e'
    simp only [globalCoordChange]
    exact continuous_const.continuousOn

variable [ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M]

private instance globalSmooth : ContMDiffVectorBundle ∞ SU2Model (LiftFiber.{u} M) (𝓡 4) where
  contMDiffOn_coordChangeL e e' _ _ := by
    obtain rfl := atlas_eq M e
    obtain rfl := atlas_eq M e'
    simp only [globalCoordChange]
    exact contMDiffOn_const

end GlobalBundle
run_cmd do let err ← IO.getStderr; err.putStrLn "B66_BOUNDARY:BUNDLES:NOT_PASS"; err.flush

section Determinant

private def coordinates : ULift.{u} SU2Model →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := fun i => v.down i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def detAlt : (ULift.{u} SU2Model) [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating : (Fin 2 → ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ).compLinearMap coordinates

private theorem detAlt_pair (v w : ULift.{u} SU2Model) :
    detAlt ![v, w] = v.down 0 * w.down 1 - v.down 1 * w.down 0 := by
  change Matrix.det (fun i j => (![v, w] i).down j) = _
  rw [Matrix.det_fin_two]
  rfl

private theorem detGram (v w : ULift.{u} SU2Model) :
    ‖detAlt ![v, w]‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2 := by
  rw [detAlt_pair]
  change ‖v.down 0 * w.down 1 - v.down 1 * w.down 0‖ ^ 2 =
    ‖v.down‖ ^ 2 * ‖w.down‖ ^ 2 - ‖inner ℂ v.down w.down‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply', Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem detBoundPair (v w : ULift.{u} SU2Model) :
    ‖detAlt ![v, w]‖ ≤ ‖v‖ * ‖w‖ := by
  have h := detGram v w
  have hn : 0 ≤ ‖inner ℂ v w‖ ^ 2 := sq_nonneg _
  have hv := norm_nonneg v
  have hw := norm_nonneg w
  have hd := norm_nonneg (detAlt ![v, w])
  have hs : ‖detAlt ![v, w]‖ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    calc
      ‖detAlt ![v, w]‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by linarith
      _ = (‖v‖ * ‖w‖) ^ 2 := by ring
  exact (sq_le_sq₀ hd (mul_nonneg hv hw)).mp hs

private theorem detBound (m : Fin 2 → ULift.{u} SU2Model) :
    ‖detAlt m‖ ≤ 1 * ∏ i, ‖m i‖ := by
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm]
  simpa [Fin.prod_univ_two] using detBoundPair (m 0) (m 1)

private def determinant : (ULift.{u} SU2Model) [⋀^Fin 2]→L[ℂ] ℂ :=
  detAlt.mkContinuous 1 detBound

private theorem determinant_pair (v w : ULift.{u} SU2Model) :
    determinant ![v, w] = v.down 0 * w.down 1 - v.down 1 * w.down 0 := by
  exact detAlt_pair v w

private theorem determinant_nonzero : determinant.{u} ≠ 0 := by
  intro h
  let v : ULift.{u} SU2Model := ULift.up (WithLp.toLp 2 ![(1 : ℂ), 0])
  let w : ULift.{u} SU2Model := ULift.up (WithLp.toLp 2 ![(0 : ℂ), 1])
  have hv := congrArg (fun f : (ULift.{u} SU2Model) [⋀^Fin 2]→L[ℂ] ℂ => f ![v, w]) h
  simp [determinant_pair, v, w] at hv

end Determinant
run_cmd do let err ← IO.getStderr; err.putStrLn "B66_BOUNDARY:DET_GRAM:NOT_PASS"; err.flush

section Regularity
variable (M : Type) [TopologicalSpace M]
variable [ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) M]

private theorem globalSnd_smooth :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p : TotalSpace SU2Model (LiftFiber.{u} M) => p.snd.down) := by
  intro p
  have h := ((Bundle.contMDiffAt_totalSpace (f := id) (x₀ := p)).mp
    (contMDiffAt_id : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ id p)).2
  change ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
    (fun p : TotalSpace SU2Model (LiftFiber.{u} M) => p.snd.down) p at h
  exact h

private theorem globalNorm_smooth :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℝ) ∞
      (fun p : TotalSpace SU2Model (LiftFiber.{u} M) => ‖p.snd‖ ^ 2) := by
  change ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℝ) ∞
    (fun p : TotalSpace SU2Model (LiftFiber.{u} M) => ‖p.snd.down‖ ^ 2)
  exact (contDiff_norm_sq ℂ).comp_contMDiff (globalSnd_smooth M)

private theorem sectionCoordinates_smooth (σ : ∀ q, LiftFiber.{u} M q)
    (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model (LiftFiber.{u} M)))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => (σ q).down) := by
  exact (globalSnd_smooth M).comp hσ

private theorem globalDet_smooth (σ τ : ∀ q, LiftFiber.{u} M q)
    (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model (LiftFiber.{u} M))))
    (hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, τ q⟩ : TotalSpace SU2Model (LiftFiber.{u} M)))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => determinant ![σ q, τ q]) := by
  have hs := sectionCoordinates_smooth M σ hσ
  have ht := sectionCoordinates_smooth M τ hτ
  have hσ0 := ((EuclideanSpace.proj 0).restrictScalars ℝ).contMDiff.comp hs
  have hσ1 := ((EuclideanSpace.proj 1).restrictScalars ℝ).contMDiff.comp hs
  have hτ0 := ((EuclideanSpace.proj 0).restrictScalars ℝ).contMDiff.comp ht
  have hτ1 := ((EuclideanSpace.proj 1).restrictScalars ℝ).contMDiff.comp ht
  change ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => (σ q).down 0) at hσ0
  change ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => (σ q).down 1) at hσ1
  change ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => (τ q).down 0) at hτ0
  change ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => (τ q).down 1) at hτ1
  have hmul : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := contDiff_mul
  have hp₁ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q => ((σ q).down 0, (τ q).down 1)) :=
    (contMDiff_prod_module_iff _).mpr ⟨hσ0, hτ1⟩
  have hp₂ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q => ((σ q).down 1, (τ q).down 0)) :=
    (contMDiff_prod_module_iff _).mpr ⟨hσ1, hτ0⟩
  have h₁ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => (σ q).down 0 * (τ q).down 1) := by
    simpa only [Function.comp_def] using hmul.comp_contMDiff hp₁
  have h₂ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => (σ q).down 1 * (τ q).down 0) := by
    simpa only [Function.comp_def] using hmul.comp_contMDiff hp₂
  have hsub : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hp : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q => ((σ q).down 0 * (τ q).down 1, (σ q).down 1 * (τ q).down 0)) :=
    (contMDiff_prod_module_iff _).mpr ⟨h₁, h₂⟩
  simpa only [determinant_pair, Function.comp_def] using hsub.comp_contMDiff hp

private def actualNative : NativeSU2Bundle.{u} M where
  Fiber := LiftFiber M
  normedFiber := fun _ => inferInstance
  hermitianFiber := fun _ => liftedHermitian
  realNormedFiber := fun _ => inferInstance
  scalarTower := fun _ => inferInstance
  totalTopology := totalTopology M
  fiberBundle := globalFiberBundle M
  complexVectorBundle := globalVectorComplex M
  realVectorBundle := globalVectorReal M
  smoothVectorBundle := globalSmooth M
  normSquare_smooth := globalNorm_smooth M
  determinant := fun _ => determinant
  determinant_nonzero := fun _ => determinant_nonzero
  determinant_normalized := fun _ v w => detGram v w
  determinant_smooth := globalDet_smooth M

end Regularity
run_cmd do let err ← IO.getStderr; err.putStrLn "B66_BOUNDARY:NATIVE:NOT_PASS"; err.flush

/-- The fiber, the two literal framings and their global unitary and determinant
values, all stated using the original bundle's own dictionaries. -/
def TrivialFramedBundleSpec {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact E.bundle.Fiber = (fun _ : Completion.Ambient d => ULift.{u} SU2Model) ∧
    E.outer.baseSet = Set.univ ∧ E.inner = E.outer ∧
    (∀ (q : Completion.Ambient d) (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) ∧
    (∀ (q : Completion.Ambient d) (v w : SU2Model),
      E.bundle.determinant q ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] =
        v 0 * w 1 - v 1 * w 0)

private theorem globalSymmL (M : Type) [TopologicalSpace M] (q : M) (v : SU2Model) :
    (globalTriv.{u} M).symmL ℂ q v = ULift.up v := by
  rw [Trivialization.symmL_apply _ (mem_univ _) ]
  simpa [globalTriv, totalHomeomorph, totalEquiv] using
    (globalTriv M).symm_apply_apply_mk (mem_univ q) (ULift.up v)

private def actualFramed {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) : FramedSU2Bundle.{u} d G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let M := Completion.Ambient d
  refine
    { bundle := actualNative M
      outer := globalTriv M
      inner := globalTriv M
      outerLinear := globalLinearComplex M
      innerLinear := globalLinearComplex M
      outerAtlas := ⟨mem_singleton _⟩
      innerAtlas := ⟨mem_singleton _⟩
      outer_end := ?_
      inner_end := ?_
      outer_unitary := ?_
      inner_unitary := ?_
      outer_determinant := ?_
      inner_determinant := ?_ }
  · simp [globalTriv]
  · simp [globalTriv]
  · intro p v w
    change inner ℂ ((globalTriv M).symmL ℂ _ v) ((globalTriv M).symmL ℂ _ w) = inner ℂ v w
    rw [globalSymmL, globalSymmL]
    rfl
  · intro p v w
    change inner ℂ ((globalTriv M).symmL ℂ _ v) ((globalTriv M).symmL ℂ _ w) = inner ℂ v w
    rw [globalSymmL, globalSymmL]
    rfl
  · intro p v w
    change determinant ![(globalTriv M).symmL ℂ _ v, (globalTriv M).symmL ℂ _ w] = _
    rw [globalSymmL, globalSymmL]
    exact determinant_pair (ULift.up v) (ULift.up w)
  · intro p v w
    change determinant ![(globalTriv M).symmL ℂ _ v, (globalTriv M).symmL ℂ _ w] = _
    rw [globalSymmL, globalSymmL]
    exact determinant_pair (ULift.up v) (ULift.up w)

private theorem actualFramed_spec {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) : TrivialFramedBundleSpec (d := d) (G := G) (actualFramed.{u} G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro q v w
    change inner ℂ ((globalTriv (Completion.Ambient d)).symmL ℂ q v)
      ((globalTriv (Completion.Ambient d)).symmL ℂ q w) = inner ℂ v w
    rw [globalSymmL, globalSymmL]
    rfl
  · intro q v w
    change determinant ![(globalTriv (Completion.Ambient d)).symmL ℂ q v,
      (globalTriv (Completion.Ambient d)).symmL ℂ q w] = _
    rw [globalSymmL, globalSymmL]
    exact determinant_pair (ULift.up v) (ULift.up w)

run_cmd do let err ← IO.getStderr; err.putStrLn "B66_BOUNDARY:FRAMED_SPEC:NOT_PASS"; err.flush

/-- Existence with the complete global specification, on the original base. -/
theorem trivialFramedBundleExists : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), ∃ E : FramedSU2Bundle.{u} d G, TrivialFramedBundleSpec (d := d) (G := G) E := by
  intro K d G
  exact ⟨actualFramed G, actualFramed_spec G⟩

/-- The chosen bundle retains the complete specification of its witness. -/
def trivialFramedBundle : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), FramedSU2Bundle.{u} d G := by
  intro K d G
  exact Classical.choose (trivialFramedBundleExists.{u} G)

theorem trivialFramedBundle_spec : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), TrivialFramedBundleSpec (d := d) (G := G) (trivialFramedBundle G) := by
  intro K d G
  exact Classical.choose_spec (trivialFramedBundleExists G)

theorem trivialFramedBundle_full_value : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), trivialFramedBundle G = Classical.choose (trivialFramedBundleExists G) := by
  intro K d G
  rfl

private theorem explicitUniverseAPI : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), TrivialFramedBundleSpec.{u} (d := d) (G := G) (trivialFramedBundle.{u} G) ∧ trivialFramedBundle.{u} G = Classical.choose (trivialFramedBundleExists.{u} G) := by
  intro K d G
  exact ⟨trivialFramedBundle_spec.{u} G, trivialFramedBundle_full_value.{u} G⟩
run_cmd do let err ← IO.getStderr; err.putStrLn "B66_BOUNDARY:PUBLIC_WHOLE_DATA:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B66_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.TrivialFramedSU2Bundle






