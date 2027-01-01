import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Actual adapted charts for the given completed embedded surface. The chart is
built from the given smooth embedding's immersion charts, then restricted using
the same topological embedding. Thus zero normal coordinates characterize the
whole actual surface image in the chart, not merely the chosen local sheet.

This supplies adapted charts only. It does not supply a positive orthogonal
normal atlas, a common tubular radius, normal connection, cone metric, angular
support, bundle reduction or a joint Raw construction.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts.coordinateSplit,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts.coordinateSplit_normal_zero_iff,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts.surfaceImmersion_model2,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts.exists_adapted_normal_chart,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts.givenNormalCharts,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts.givenNormalCharts_cover
  ] do
    if env.contains name then
      throwError "Given-geometry adapted-chart declaration already exists: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts

variable {K : Representative} {d : ImmersedDisk K}

/-- The literal ordered four coordinates split into the first and last two.
The product has its own norm; only a continuous linear equivalence is asserted. -/
def coordinateSplit : Model 4 ≃L[ℝ] Model 2 × Model 2 :=
  ({ toFun := fun z => (WithLp.toLp 2 ![z 0,z 1], WithLp.toLp 2 ![z 2,z 3])
     invFun := fun p => WithLp.toLp 2 ![p.1 0,p.1 1,p.2 0,p.2 1]
     left_inv := by
       intro z
       apply PiLp.ext
       intro i
       fin_cases i <;> rfl
     right_inv := by
       rintro ⟨v,w⟩
       apply Prod.ext
       · apply PiLp.ext
         intro i
         fin_cases i <;> rfl
       · apply PiLp.ext
         intro i
         fin_cases i <;> rfl
     map_add' := by
       intro z w
       apply Prod.ext
       · apply PiLp.ext
         intro i
         fin_cases i <;> rfl
       · apply PiLp.ext
         intro i
         fin_cases i <;> rfl
     map_smul' := by
       intro c z
       apply Prod.ext
       · apply PiLp.ext
         intro i
         fin_cases i <;> rfl
       · apply PiLp.ext
         intro i
         fin_cases i <;> rfl } : Model 4 ≃ₗ[ℝ] Model 2 × Model 2).toContinuousLinearEquiv

theorem coordinateSplit_normal_zero_iff (z : Model 4) :
    (coordinateSplit z).2 = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun v : Model 2 => v 0) h,
      congrArg (fun v : Model 2 => v 1) h⟩
  · rintro ⟨h2,h3⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h2
    · exact h3

/-- The actual immersion has a genuine two-dimensional complement. This uses
dimension of its actual continuous linear model equivalence. -/
theorem surfaceImmersion_model2 (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    IsImmersionAtOfComplement (Model 2) (𝓡 2) (𝓡 4) ∞
      (Completion.surfaceMap d) p := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  let h := G.surfaceEmbedding.isImmersion.isImmersionAt p
  let F := h.complement
  let e : (Model 2 × F) ≃L[ℝ] Model 4 := h.equiv
  letI : FiniteDimensional ℝ F :=
    FiniteDimensional.of_injective
      (e.toLinearMap.comp (LinearMap.inr ℝ (Model 2) F))
      (by intro x y hxy; exact congrArg Prod.snd (e.injective hxy))
  have hdim : Module.finrank ℝ F = 2 := by
    have he := e.toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ (Model 2) = 2 := finrank_euclideanSpace_fin
    have h4 : Module.finrank ℝ (Model 4) = 4 := finrank_euclideanSpace_fin
    rw [Module.finrank_prod,h2,h4] at he
    omega
  let c : F ≃L[ℝ] Model 2 :=
    (LinearEquiv.ofFinrankEq F (Model 2)
      (hdim.trans finrank_euclideanSpace_fin.symm)).toContinuousLinearEquiv
  exact h.isImmersionAtOfComplement_complement.trans_F c

/-- Every point of the same actual completed surface is covered by an adapted
normal chart with both smooth directions and exact whole-surface preimage. -/
theorem exists_adapted_normal_chart (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    ∃ C : ASDGeometry.AdaptedNormalChart G,
      Completion.surfaceMap d p ∈ C.chart.target := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let f := Completion.surfaceMap d
  let h := surfaceImmersion_model2 G p
  let φ := h.domChart
  let ψ := h.codChart
  let L : Model 4 ≃L[ℝ] Model 4 := coordinateSplit.trans h.equiv
  let C0 : OpenPartialHomeomorph (Model 4) (Completion.Ambient d) :=
    L.toHomeomorph.transOpenPartialHomeomorph ψ.symm
  have hpφ : p ∈ φ.source := h.mem_domChart_source
  have hfpψ : f p ∈ ψ.source := h.mem_codChart_source
  have hw : EqOn (fun x => ψ (f (φ.symm x)))
      (fun x => h.equiv (x,0)) φ.target := by
    simpa [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      OpenPartialHomeomorph.extend_target', Function.comp_def] using h.writtenInCharts
  obtain ⟨A,hA,hpre⟩ :=
    G.surfaceEmbedding.isEmbedding.isInducing.isOpen_iff.mp φ.open_source
  have hpA : f p ∈ A := by
    change p ∈ f ⁻¹' A
    rw [hpre]
    exact hpφ
  have hC0 : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ C0 C0.source := by
    exact (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
      L.contDiff.contMDiff.contMDiffOn (fun z hz => hz)
  have hC0inv : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ C0.symm C0.target := by
    exact L.symm.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  let U : Set (Model 4) :=
    (C0.source ∩ C0 ⁻¹' A) ∩ (fun z => (coordinateSplit z).1) ⁻¹' φ.target
  have hU : IsOpen U :=
    (C0.isOpen_inter_preimage hA).inter
      (φ.open_target.preimage (continuous_fst.comp coordinateSplit.continuous))
  let C := C0.restrOpen U hU
  have hCsource : C.source ⊆ C0.source := fun _ hz => hz.1
  have hCtarget : C.target ⊆ C0.target := fun _ hz => hz.1
  have hCsurface : ∀ z ∈ C.source,
      C z ∈ range f ↔ z 2 = 0 ∧ z 3 = 0 := by
    intro z hz
    have hz0 : z ∈ C0.source := hz.1
    have hzA : C0 z ∈ A := hz.2.1.2
    have hzφ : (coordinateSplit z).1 ∈ φ.target := hz.2.2
    have hzψ : L z ∈ ψ.target := hz0
    have hψC : ψ (C0 z) = L z := ψ.right_inv hzψ
    constructor
    · rintro ⟨q,hq⟩
      change f q = C0 z at hq
      have hqA : f q ∈ A := by rw [hq]; exact hzA
      have hqφ : q ∈ φ.source := by
        rw [← hpre]
        exact hqA
      have hqw : ψ (f q) = h.equiv (φ q,0) := by
        simpa only [φ.left_inv hqφ] using hw (φ.map_source hqφ)
      have hs : coordinateSplit z = (φ q,0) := by
        apply h.equiv.injective
        change L z = h.equiv (φ q,0)
        exact hψC.symm.trans (by simpa only [hq] using hqw)
      apply (coordinateSplit_normal_zero_iff z).mp
      exact congrArg Prod.snd hs
    · intro hn
      have hzN := (coordinateSplit_normal_zero_iff z).mpr hn
      let q := φ.symm (coordinateSplit z).1
      have hqφ : q ∈ φ.source := φ.map_target hzφ
      have hqψ : f q ∈ ψ.source := h.source_subset_preimage_source hqφ
      have hqw : ψ (f q) = L z := by
        have he := hw hzφ
        change ψ (f q) = h.equiv (coordinateSplit z)
        simpa only [← hzN, Prod.mk.eta] using he
      refine ⟨q,?_⟩
      exact ψ.injOn hqψ (ψ.map_target hzψ) (hqw.trans hψC.symm)
  have hpoint : f p ∈ C.target := by
    have hfpC0 : f p ∈ C0.target := hfpψ
    let z := C0.symm (f p)
    have hz0 : z ∈ C0.source := C0.map_target hfpC0
    have hC0z : C0 z = f p := C0.right_inv hfpC0
    have hpw : ψ (f p) = h.equiv (φ p,0) := by
      simpa only [φ.left_inv hpφ] using hw (φ.map_source hpφ)
    have hsplitz : coordinateSplit z = (φ p,0) := by
      apply h.equiv.injective
      change L (C0.symm (f p)) = h.equiv (φ p,0)
      exact (L.apply_symm_apply (ψ (f p))).trans hpw
    have hzU : z ∈ U := by
      refine ⟨⟨hz0,?_⟩,?_⟩
      · change C0 z ∈ A
        rw [hC0z]
        exact hpA
      · change (coordinateSplit z).1 ∈ φ.target
        rw [hsplitz]
        exact φ.map_source hpφ
    have hm := C.map_source (show z ∈ C.source from ⟨hz0,hzU⟩)
    change C0 z ∈ C.target at hm
    rwa [hC0z] at hm
  let result : ASDGeometry.AdaptedNormalChart G := {
    chart := C
    smooth := hC0.mono hCsource
    smooth_inverse := hC0inv.mono hCtarget
    surface_iff := hCsurface
  }
  exact ⟨result,hpoint⟩

/-- One actual adapted chart at every point of the given completed surface. -/
def givenNormalCharts (G : Completion.Geometry d) :
    Completion.Surface d → ASDGeometry.AdaptedNormalChart G :=
  fun p => Classical.choose (exists_adapted_normal_chart G p)

theorem givenNormalCharts_cover (G : Completion.Geometry d) (p : Completion.Surface d) :
    Completion.surfaceMap d p ∈ (givenNormalCharts G p).chart.target :=
  Classical.choose_spec (exists_adapted_normal_chart G p)

end KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
