import KnotHolonomy.FullContracts20261013.ASDAdjoint
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Bundle
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "ADJOINT_LOCAL:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.AdjointConnectionLocalRegularity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Global regularity of the same actual connection supplies its local predicate. -/
theorem covariantDerivative_contMDiffOn_of_global
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := ASDAdjoint.AdjointModel) ∞ D.toFun U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro D hD U hU
  refine ⟨?_⟩
  intro σ hσ
  intro q hq
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ∀ x : ASDGeometry.Complement G, ASDAdjoint.Fiber E x := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
        (E := ASDAdjoint.Fiber E) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  have hτon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) (∞ + 1)
      (fun x => (⟨x, τ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) Set.univ := by
    simpa using hτ.contMDiffOn
  have hDτ := hD.contMDiff.contMDiff hτon
  have hDτq := (hDτ q (Set.mem_univ q)).contMDiffAt (Filter.univ_mem)
  obtain ⟨V, hVsub, hVo, hqV⟩ := mem_nhds_iff.mp χ.eventuallyEq_one
  have hVe : ∀ y ∈ V, χ y = 1 := by
    intro y hy
    exact hVsub hy
  have hVU : V ⊆ U := by
    intro y hy
    apply hχU
    apply subset_closure
    simp [Function.mem_support, hVe y hy]
  have heq : ∀ᶠ y in 𝓝 q, D σ y = D τ y := by
    filter_upwards [hVo.mem_nhds hqV] with y hy
    apply D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hσ y (hVU hy)).contMDiffAt (hU.mem_nhds (hVU hy))).mdifferentiableAt (by simp))
      (hτ.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem
    filter_upwards [hVo.mem_nhds hy] with z hz
    simp [τ, hVe z hz]
  apply ContMDiffAt.contMDiffWithinAt
  apply hDτq.congr_of_eventuallyEq
  filter_upwards [heq] with y hy
  simp only [hy]

run_cmd Lean.logInfo "ADJOINT_LOCAL:GLOBAL_TO_LOCAL_NOT_PASS"

/-- The actual adjoint connection provides the local predicate with its own value. -/
theorem nativeAdjointConnection_contMDiffOn
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A),
      ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := ASDAdjoint.AdjointModel) ∞ D.val.toFun U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A D U hU
  exact covariantDerivative_contMDiffOn_of_global E J D.val D.property.1 U hU

run_cmd Lean.logInfo "ADJOINT_LOCAL:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.AdjointConnectionLocalRegularity


