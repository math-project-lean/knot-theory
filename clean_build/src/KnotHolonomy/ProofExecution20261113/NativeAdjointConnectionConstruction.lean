import KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import KnotHolonomy.FullContracts20261013.ASDConfiguration
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.GaugeGeometry InnerProductSpace
local instance : NormedAddCommGroup ASDAdjoint.EndModel :=
  inferInstanceAs (NormedAddCommGroup (SU2Model →L[ℂ] SU2Model))
local instance : NormedSpace ℝ ASDAdjoint.EndModel :=
  inferInstanceAs (NormedSpace ℝ (SU2Model →L[ℂ] SU2Model))
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
private theorem originalConnection_contMDiffOn_of_global
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (D : CovariantDerivative (𝓡 4) SU2Model (E.Fiber)),
      CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := SU2Model) ∞ D.toFun U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro D hD U hU
  refine ⟨?_⟩
  intro σ hσ
  intro q hq
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ∀ x : ASDGeometry.Complement G, E.Fiber x := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.Fiber))) := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.Fiber))) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  have hτon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (∞ + 1)
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.Fiber))) Set.univ := by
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:ORIGINAL_LOCALITY_DRAFT:NOT_PASS"; err.flush
private def recoverAdjoint : ASDAdjoint.EndModel →L[ℝ] ASDAdjoint.AdjointModel :=
  (ASDAdjoint.adjointSubmodule SU2Model).orthogonalProjectionOnto.comp
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap.restrictScalars ℝ)

private theorem recoverAdjoint_endInclusion (z : ASDAdjoint.AdjointModel) :
    recoverAdjoint (ASDAdjoint.AdjointFiber.endInclusion SU2Model z) = z := by
  change (ASDAdjoint.adjointSubmodule SU2Model).orthogonalProjectionOnto z.val = z
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z

/-- The original Frobenius inclusion and literal underlying endomorphism
have exactly the same value; their norms remain those of their original spaces. -/
private theorem model_endInclusion_value (z : ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointFiber.endInclusion SU2Model z = ASDAdjoint.AdjointFiber.toEnd SU2Model z := by
  change (ASDAdjoint.FrobeniusEnd.operatorLinearEquiv SU2Model) z.val = z.val
  rfl

/-- The commutator of an arbitrary skew-Hermitian coefficient with an
actual adjoint value remains in the same skew-traceless fiber. No trace
condition on the coefficient is used. -/
private theorem commutator_mem (g : ASDAdjoint.EndModel)
    (hg : star g = -g) (t : ASDAdjoint.AdjointModel) :
    (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
      (g * ASDAdjoint.AdjointFiber.toEnd SU2Model t -
        ASDAdjoint.AdjointFiber.toEnd SU2Model t * g) ∈ ASDAdjoint.adjointSubmodule SU2Model := by
  have ht : star (ASDAdjoint.AdjointFiber.toEnd SU2Model t) =
      -ASDAdjoint.AdjointFiber.toEnd SU2Model t := skewAdjoint.mem_iff.mp t.property.1
  constructor
  · change star (g * ASDAdjoint.AdjointFiber.toEnd SU2Model t -
        ASDAdjoint.AdjointFiber.toEnd SU2Model t * g) =
      -(g * ASDAdjoint.AdjointFiber.toEnd SU2Model t -
        ASDAdjoint.AdjointFiber.toEnd SU2Model t * g)
    have hg' : g.adjoint = -g := by simpa only [ContinuousLinearMap.star_eq_adjoint] using hg
    have ht' : (ASDAdjoint.AdjointFiber.toEnd SU2Model t).adjoint =
        -ASDAdjoint.AdjointFiber.toEnd SU2Model t := by
      simpa only [ContinuousLinearMap.star_eq_adjoint] using ht
    change (g * ASDAdjoint.AdjointFiber.toEnd SU2Model t -
      ASDAdjoint.AdjointFiber.toEnd SU2Model t * g).adjoint = _
    simp only [map_sub, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      hg', ht', ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg]
    abel
  · change LinearMap.trace ℂ SU2Model
      ((g * ASDAdjoint.AdjointFiber.toEnd SU2Model t -
        ASDAdjoint.AdjointFiber.toEnd SU2Model t * g).toLinearMap) = 0
    change LinearMap.trace ℂ SU2Model
      (g.toLinearMap * (ASDAdjoint.AdjointFiber.toEnd SU2Model t).toLinearMap -
        (ASDAdjoint.AdjointFiber.toEnd SU2Model t).toLinearMap * g.toLinearMap) = 0
    rw [map_sub, LinearMap.trace_mul_comm, sub_self]

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:COMMUTATOR_CLOSURE_DRAFT:NOT_PASS"; err.flush
/-- A locally smooth original section has a globally smooth representative
with the same germ at each point of an open domain. -/
private theorem globalize_original_section
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
      ∀ (σ : ASDAdjoint.OriginalSection E),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) U →
        ∀ q ∈ U, ∃ τ : ASDAdjoint.OriginalSection E,
          ASDAdjoint.SmoothOriginalSection E τ ∧ (∀ᶠ x in 𝓝 q, τ x = σ x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU σ hσ q hq
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ASDAdjoint.OriginalSection E := fun x => χ x • σ x
  have hτ : ASDAdjoint.SmoothOriginalSection E τ := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [τ, hx]

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:GLOBALIZE_DRAFT:NOT_PASS"; err.flush
/-- A globally defined bilinear coefficient action. Projection supplies a
value even outside a chart; on the actual skew locus it is the literal
commutator in the original endomorphism space. -/
private theorem end_real_smul_mul (r : ℝ) (g h : ASDAdjoint.EndModel) :
    (r • g) * h = r • (g * h) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

private theorem end_mul_real_smul (r : ℝ) (g h : ASDAdjoint.EndModel) :
    g * (r • h) = r • (g * h) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (g.restrictScalars ℝ).map_smul r (h x)

private def bracketValue (g : ASDAdjoint.EndModel) (t : ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointModel :=
  recoverAdjoint (g * ASDAdjoint.AdjointFiber.endInclusion SU2Model t -
    ASDAdjoint.AdjointFiber.endInclusion SU2Model t * g)

private def bracketOperator (g : ASDAdjoint.EndModel) :
    ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel :=
  LinearMap.toContinuousLinearMap {
    toFun := bracketValue g
    map_add' := by
      intro t s
      simp [bracketValue, mul_add, add_mul, sub_add_sub_comm]
    map_smul' := by
      intro r t
      simp [bracketValue, end_mul_real_smul, end_real_smul_mul, smul_sub] }

private def bracketFirst (t : ASDAdjoint.AdjointModel) :
    ASDAdjoint.EndModel →L[ℝ] ASDAdjoint.AdjointModel :=
  LinearMap.toContinuousLinearMap {
    toFun := fun g => bracketValue g t
    map_add' := by
      intro g h
      simp [bracketValue, add_mul, mul_add, add_sub_add_comm]
    map_smul' := by
      intro r g
      simp [bracketValue, end_mul_real_smul, end_real_smul_mul, smul_sub] }
private def bracketBilinear : ASDAdjoint.EndModel →L[ℝ]
    ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel :=
  LinearMap.toContinuousLinearMap {
    toFun := bracketOperator
    map_add' := by
      intro g h
      ext t
      simp [bracketOperator, bracketValue, add_mul, mul_add, add_sub_add_comm]
    map_smul' := by
      intro r g
      ext t
      simp [bracketOperator, bracketValue, end_mul_real_smul, end_real_smul_mul, smul_sub] }
private theorem bracketValue_end (g : ASDAdjoint.EndModel) (hg : star g = -g)
    (t : ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointFiber.toEnd SU2Model (bracketValue g t) =
      g * ASDAdjoint.AdjointFiber.toEnd SU2Model t -
        ASDAdjoint.AdjointFiber.toEnd SU2Model t * g := by
  let z : ASDAdjoint.AdjointModel := ⟨(ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
    (g * ASDAdjoint.AdjointFiber.toEnd SU2Model t - ASDAdjoint.AdjointFiber.toEnd SU2Model t * g),
    commutator_mem g hg t⟩
  have hz : bracketValue g t = z := by
    change recoverAdjoint (ASDAdjoint.AdjointFiber.endInclusion SU2Model z) = z
    exact recoverAdjoint_endInclusion z
  rw [hz]
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:BRACKET_DRAFT:NOT_PASS"; err.flush
private theorem globalize_complex_function
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
      ∀ (f : ASDGeometry.Complement G → ℂ),
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f U →
        ∀ q ∈ U, ∃ g : ASDGeometry.Complement G → ℂ,
          ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g ∧ (g =ᶠ[𝓝 q] f) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU f hf q hq
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let g : ASDGeometry.Complement G → ℂ := fun x => χ x • f x
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hfx := (hf x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      exact χ.contMDiffAt.smul hfx
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [g, hy]
  refine ⟨g, hg, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [g, hx]

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:GLOBAL_COMPLEX_DRAFT:NOT_PASS"; err.flush
private theorem complex_smul_section_at (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (f : ASDGeometry.Complement G → ℂ) (σ : ASDAdjoint.OriginalSection E)
      (q : ASDGeometry.Complement G),
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, f x • σ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f σ q hf hσ
  rw [Bundle.contMDiffAt_section] at hσ ⊢
  let e := trivializationAt SU2Model E.Fiber q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.Fiber q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun x => f x • (e ⟨x, σ x⟩).2) q := by
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := SU2Model)).contMDiff.contMDiffAt.comp q
      (hf.prodMk_space hσ)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact ((e.linear ℂ hx).2 (f x) (σ x))

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:COMPLEX_SECTION_DRAFT:NOT_PASS"; err.flush
/-- Local complex Leibniz law, derived from the original globally quantified
law using actual bump-globalized inputs and locality of the same connection. -/
private theorem complexLeibniz_local (E : FramedSU2Bundle.{u} d G)
    (A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
      ∀ (f : ASDGeometry.Complement G → ℂ) (σ : ASDAdjoint.OriginalSection E),
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f U →
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) U →
        ∀ (q : ASDGeometry.Complement G), q ∈ U →
          ∀ v : TangentSpace (𝓡 4) q,
            A.val.val (fun x => f x • σ x) q v =
              f q • A.val.val σ q v + (mvfderiv (𝓡 4) f q v) • σ q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU f σ hf hσ q hq v
  obtain ⟨g, hg, hgf⟩ := globalize_complex_function E U hU f hf q hq
  obtain ⟨τ, hτ, hτσ⟩ := globalize_original_section E U hU σ hσ q hq
  have hfat := (hf q hq).contMDiffAt (hU.mem_nhds hq)
  have hσat := (hσ q hq).contMDiffAt (hU.mem_nhds hq)
  have hproduct := complex_smul_section_at E f σ q hfat hσat
  have hglobal := complex_smul_section_at E g τ q hg.contMDiffAt hτ.contMDiffAt
  have hsection : ∀ᶠ x in 𝓝 q, g x • τ x = f x • σ x := by
    filter_upwards [hgf, hτσ] with x hx hy
    rw [hx, hy]
  have hD := A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hglobal.mdifferentiableAt (by simp)) (hproduct.mdifferentiableAt (by simp))
    Filter.univ_mem hsection
  have hDσ := A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hτ.contMDiffAt.mdifferentiableAt (by simp)) (hσat.mdifferentiableAt (by simp))
    Filter.univ_mem hτσ
  have hder : mvfderiv (𝓡 4) g q = mvfderiv (𝓡 4) f q := by
    unfold mvfderiv
    rw [hgf.mfderiv_eq]
    ext v
    rfl
  have hlaw := A.property.1 g τ hg hτ q v
  rw [hD, hDσ, hgf.self_of_nhds, hτσ.self_of_nhds, hder] at hlaw
  exact hlaw

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:COMPLEX_LEIBNIZ_DRAFT:NOT_PASS"; err.flush
/-- Reconstruct a complex endomorphism from its two actual complex columns. -/
private def operatorFromColumns : (Fin 2 → SU2Model) →L[ℝ] ASDAdjoint.EndModel :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => LinearMap.toContinuousLinearMap
      (((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.constr ℂ) c)
    map_add' := by
      intro c d
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
      intro i
      simp
    map_smul' := by
      intro r c
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
      intro i
      simp }

private theorem operatorFromColumns_basis (c : Fin 2 → SU2Model) (i : Fin 2) :
    operatorFromColumns c (EuclideanSpace.basisFun (Fin 2) ℂ i) = c i := by
  simp [operatorFromColumns]

private def columnOperator (i : Fin 2) : SU2Model →L[ℝ] ASDAdjoint.EndModel :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.coord i).toContinuousLinearMap.smulRight z
    map_add' := by
      intro z w
      ext x
      simp [smul_add]
    map_smul' := by
      intro r z
      apply ContinuousLinearMap.ext
      intro x
      change ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.coord i x) • (r • z) =
        r • (((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.coord i x) • z)
      exact smul_comm _ _ _ }

private theorem operatorFromColumns_two (c : Fin 2 → SU2Model) :
    operatorFromColumns c = columnOperator 0 (c 0) + columnOperator 1 (c 1) := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
  intro i
  change operatorFromColumns c (EuclideanSpace.basisFun (Fin 2) ℂ i) = _
  rw [operatorFromColumns_basis]
  fin_cases i <;> simp [columnOperator]
run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:COLUMNS_DRAFT:NOT_PASS"; err.flush
private def modelAdjointAction : ASDAdjoint.AdjointModel →L[ℝ] SU2Model →L[ℝ] SU2Model :=
  ASDAdjoint.AdjointFiber.realEndInclusion SU2Model

/-- The actual restricted bundle inherits smoothness from the original
ambient bundle along the original open-subtype inclusion. -/
private def originalFiberSmooth :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G),
      letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) := by
  intro K d G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f

section ActualFrame
variable (E : FramedSU2Bundle.{u} d G)

private theorem chart_differentiable_of_mdifferentiable :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ASDGeometry.Complement G → F)
    (q : ASDGeometry.Complement G) (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) f q),
    DifferentiableAt ℝ (fun x => f ((extChartAt (𝓡 4) q).symm x)) (extChartAt (𝓡 4) q q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ f q hf
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, Function.comp_def, id_eq, ModelWithCorners.range_eq_univ,
    differentiableWithinAt_univ] using hf.differentiableWithinAt_writtenInExtChartAt

private theorem manifold_derivative_eq_chart :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ASDGeometry.Complement G → F)
    (q : ASDGeometry.Complement G) (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) f q),
    mvfderiv (𝓡 4) f q =
      fderiv ℝ (fun x => f ((extChartAt (𝓡 4) q).symm x)) (extChartAt (𝓡 4) q q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ f q hf
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, Function.comp_def, id_eq, ModelWithCorners.range_eq_univ,
    fderivWithin_univ] using hf.mvfderiv

private theorem model_action_mvfderiv :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (Z : ASDGeometry.Complement G → ASDAdjoint.AdjointModel)
    (u : ASDGeometry.Complement G → SU2Model) (q : ASDGeometry.Complement G)
    (v : TangentSpace (𝓡 4) q)
    (hZ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) Z q)
    (hu : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) u q),
    mvfderiv (𝓡 4) (fun x => modelAdjointAction (Z x) (u x)) q v =
      modelAdjointAction (mvfderiv (𝓡 4) Z q v) (u q) +
        modelAdjointAction (Z q) (mvfderiv (𝓡 4) u q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Z u q v hZ hu
  have hprod : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model)
      (fun x => modelAdjointAction (Z x) (u x)) q :=
    (modelAdjointAction.differentiable.comp_mdifferentiableAt hZ).clm_apply hu
  rw [manifold_derivative_eq_chart _ q hprod, manifold_derivative_eq_chart _ q hZ,
    manifold_derivative_eq_chart _ q hu]
  have hc := modelAdjointAction.fderiv_of_bilinear
    (chart_differentiable_of_mdifferentiable Z q hZ)
    (chart_differentiable_of_mdifferentiable u q hu)
  have he := congrArg (fun L : Model 4 →L[ℝ] SU2Model => L v) hc
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, extChartAt_to_inv, add_comm] at he
  convert he using 1

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:MODEL_ACTION_DERIVATIVE_DRAFT:NOT_PASS"; err.flush
private def frameSet :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G),
    Set (ASDGeometry.Complement G) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a
  exact (
    Subtype.val ⁻¹' HermitianLocalUnitaryFrame.frameDomain E a.val
  )
private theorem frameSet_open :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G),
    IsOpen (frameSet E a) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a
  exact (
    (HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val).1.preimage continuous_subtype_val
  )
private theorem frameSet_self :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G),
    a ∈ frameSet E a := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a
  exact (
    (HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val).2.1
  )
private def actualFrame :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G),
    E.Fiber q ≃ₗᵢ[ℂ] SU2Model := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a q
  exact (
    HermitianLocalUnitaryFrame.localUnitaryFrame E a.val q.val
  )
private def adjointCoordinates :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G),
    ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a q
  exact (
    AdjointUnitaryConjugation.adjointConjugation E q (actualFrame E a q)
  )
private def frameColumn :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G) (i : Fin 2)
    (q : ASDGeometry.Complement G),
    E.Fiber q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a i q
  exact (
    (actualFrame E a q).symm (EuclideanSpace.basisFun (Fin 2) ℂ i)
  )
private theorem frameColumn_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G) (i : Fin 2),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, frameColumn E a i q⟩ : TotalSpace SU2Model E.Fiber))
      (frameSet E a) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a i
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e, inferInstance, rfl⟩⟩
  have he : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
  have hspec := HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val
  have hpoint : (q.val, EuclideanSpace.basisFun (Fin 2) ℂ i) ∈
      HermitianLocalUnitaryFrame.frameDomain E a.val ×ˢ Set.univ := ⟨hq, Set.mem_univ _⟩
  have htemp := (hspec.2.2.2 _ hpoint).contMDiffAt
    ((hspec.1.prod isOpen_univ).mem_nhds hpoint)
  have hambient := htemp.comp q.val
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := EuclideanSpace.basisFun (Fin 2) ℂ i)))
  have hcoord := (e.contMDiffAt_section_iff (IB := 𝓡 4) he).mp hambient
  have hsub := hcoord.comp q (contMDiff_subtype_val.contMDiffAt)
  apply ((e.pullback (FramedLine.complementInclusion G)).contMDiffAt_section_iff
    (IB := 𝓡 4) he).mpr
  exact hsub

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:FRAME_COLUMN_DRAFT:NOT_PASS"; err.flush
/-- The B57 forward map acts smoothly on an actual pullback section, on its
own frame domain. The lift uses the original pullback trivialization. -/
private theorem frameForwardTotal_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G),
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : TotalSpace SU2Model E.Fiber => (p.proj, actualFrame E a p.proj p.snd))
      ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.Fiber → ASDGeometry.Complement G) ⁻¹' frameSet E a) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model E.AmbientFiber p.proj.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e, inferInstance, rfl⟩⟩
  let ep := e.pullback (FramedLine.complementInclusion G)
  have he : p.proj.val ∈ e.baseSet :=
    mem_baseSet_trivializationAt SU2Model E.AmbientFiber p.proj.val
  have hep : p ∈ ep.source := ep.mem_source.mpr he
  have hcoord := (ep.contMDiffOn (IB := 𝓡 4) (n := ∞) p hep).contMDiffAt
    (ep.open_source.mem_nhds hep)
  have hproj : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (𝓡 4) ∞
      (fun t : TotalSpace SU2Model E.Fiber => t.proj.val) p :=
    contMDiff_subtype_val.contMDiffAt.comp p (Bundle.contMDiffAt_proj E.Fiber)
  have hlift : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun t : TotalSpace SU2Model E.Fiber =>
        (⟨t.proj.val, t.snd⟩ : TotalSpace SU2Model E.AmbientFiber)) p := by
    apply (e.contMDiffAt_iff (e.mem_source.mpr he)).mpr
    exact ⟨hproj, hcoord.snd⟩
  have hspec := HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber →
      Completion.Ambient d) ⁻¹' HermitianLocalUnitaryFrame.frameDomain E a.val) :=
    hspec.1.preimage (FiberBundle.continuous_proj SU2Model E.AmbientFiber)
  have hp' : (⟨p.proj.val, p.snd⟩ : TotalSpace SU2Model E.AmbientFiber) ∈
      (Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        HermitianLocalUnitaryFrame.frameDomain E a.val := hp
  have hf := (hspec.2.2.1 _ hp').contMDiffAt (hopen.mem_nhds hp')
  have hvalue := (hf.comp p hlift).snd
  exact (Bundle.contMDiffAt_proj E.Fiber).prodMk hvalue

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:FORWARD_TOTAL_DRAFT:NOT_PASS"; err.flush
private theorem frameForward_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G)
    (hq : q ∈ frameSet E a) (σ : ASDAdjoint.OriginalSection E) (n : ℕ∞ω)
    (hn : n ≤ ∞)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) n
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q),
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) n (fun x => actualFrame E a x (σ x)) q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a q hq σ n hn hσ
  letI : ContMDiffVectorBundle n SU2Model E.Fiber (𝓡 4) := ContMDiffVectorBundle.of_le hn
  letI : ContMDiffVectorBundle n SU2Model E.AmbientFiber (𝓡 4) := ContMDiffVectorBundle.of_le hn
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e, inferInstance, rfl⟩⟩
  have he : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
  have hcoord := ((e.pullback (FramedLine.complementInclusion G)).contMDiffAt_section_iff
    (IB := 𝓡 4) he).mp hσ
  have hlift : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) n
      (fun (x : ASDGeometry.Complement G) => (⟨x.val, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)) q := by
    apply (e.contMDiffAt_iff (e.mem_source.mpr he)).mpr
    exact ⟨contMDiff_subtype_val.contMDiffAt, hcoord⟩
  have hspec := HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber →
      Completion.Ambient d) ⁻¹' HermitianLocalUnitaryFrame.frameDomain E a.val) :=
    hspec.1.preimage (FiberBundle.continuous_proj SU2Model E.AmbientFiber)
  have hp' : (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber) ∈
      (Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        HermitianLocalUnitaryFrame.frameDomain E a.val := hq
  have hforward := ((hspec.2.2.1 _ hp').contMDiffAt (hopen.mem_nhds hp')).of_le hn
  have hresult := hforward.comp q hlift
  exact hresult.snd

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:FORWARD_PULLBACK_DRAFT:NOT_PASS"; err.flush
private theorem frameForward_differentiableAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G)
    (hq : q ∈ frameSet E a) (σ : ASDAdjoint.OriginalSection E)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q),
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (fun x => actualFrame E a x (σ x)) q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a q hq σ hσ
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e, inferInstance, rfl⟩⟩
  have he : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
  have hcoord := ((e.pullback (FramedLine.complementInclusion G)).mdifferentiableAt_section_iff
    (IB := 𝓡 4) σ he).mp hσ
  have hlift : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun (x : ASDGeometry.Complement G) => (⟨x.val, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)) q := by
    apply (e.mdifferentiableAt_totalSpace_iff (IB := 𝓡 4)
      (fun (x : ASDGeometry.Complement G) => (⟨x.val, σ x⟩ : TotalSpace SU2Model E.AmbientFiber))
      (e.mem_source.mpr he)).mpr
    exact ⟨(contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp), hcoord⟩
  have hspec := HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber →
      Completion.Ambient d) ⁻¹' HermitianLocalUnitaryFrame.frameDomain E a.val) :=
    hspec.1.preimage (FiberBundle.continuous_proj SU2Model E.AmbientFiber)
  have hp' : (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber) ∈
      (Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        HermitianLocalUnitaryFrame.frameDomain E a.val := hq
  have hforward := ((hspec.2.2.1 _ hp').contMDiffAt (hopen.mem_nhds hp')).mdifferentiableAt (by simp)
  exact (hforward.comp q hlift).snd

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:FORWARD_MDIFF_DRAFT:NOT_PASS"; err.flush
private def frameVector :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G) (z : SU2Model)
    (q : ASDGeometry.Complement G),
    E.Fiber q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a z q
  exact (
    (actualFrame E a q).symm z
  )
private theorem frameVector_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G) (z : SU2Model),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, frameVector E a z q⟩ : TotalSpace SU2Model E.Fiber))
      (frameSet E a) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a z
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e, inferInstance, rfl⟩⟩
  have he : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
  have hspec := HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val
  have hpoint : (q.val, z) ∈
      HermitianLocalUnitaryFrame.frameDomain E a.val ×ˢ Set.univ := ⟨hq, Set.mem_univ _⟩
  have htemp := (hspec.2.2.2 _ hpoint).contMDiffAt
    ((hspec.1.prod isOpen_univ).mem_nhds hpoint)
  have hambient := htemp.comp q.val
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := z)))
  have hcoord := (e.contMDiffAt_section_iff (IB := 𝓡 4) he).mp hambient
  have hsub := hcoord.comp q (contMDiff_subtype_val.contMDiffAt)
  apply ((e.pullback (FramedLine.complementInclusion G)).contMDiffAt_section_iff
    (IB := 𝓡 4) he).mpr
  exact hsub

private theorem smoothOriginalSection_surjective_at :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (q : ASDGeometry.Complement G)
    (w : E.Fiber q),
    ∃ s : ASDAdjoint.OriginalSection E,
    ASDAdjoint.SmoothOriginalSection E s ∧ s q = w := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro q w
  obtain ⟨s, hs, heq⟩ := globalize_original_section E (frameSet E q)
    (frameSet_open E q) (frameVector E q (actualFrame E q q w))
    (frameVector_smoothOn E q (actualFrame E q q w)) q (frameSet_self E q)
  refine ⟨s, hs, ?_⟩
  simpa [frameVector] using heq.self_of_nhds

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:SPANNING_SECTION_DRAFT:NOT_PASS"; err.flush
private theorem frame_decomposition :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G) (w : E.Fiber q),
    w = ∑ i : Fin 2, (actualFrame E a q w) i • frameColumn E a i q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a q w
  have hv : (∑ i : Fin 2, (actualFrame E a q w) i •
      EuclideanSpace.basisFun (Fin 2) ℂ i) = actualFrame E a q w := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr (actualFrame E a q w)
  calc
    w = (actualFrame E a q).symm (actualFrame E a q w) := by simp
    _ = (actualFrame E a q).symm
        (∑ i : Fin 2, (actualFrame E a q w) i • EuclideanSpace.basisFun (Fin 2) ℂ i) := by rw [hv]
    _ = ∑ i : Fin 2, (actualFrame E a q w) i • frameColumn E a i q := by
      simp [frameColumn]

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:FRAME_DECOMPOSITION_DRAFT:NOT_PASS"; err.flush
/-- The two columns use the supplied original connection on the actual
localized frame sections. Properties of this coefficient are asserted only
on frameSet; its pointwise definition itself is harmless outside that set. -/
private def gamma :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
    ASDAdjoint.EndModel := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q v
  exact (
    LinearMap.toContinuousLinearMap
        (((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.constr ℂ)
          (fun i => actualFrame E a q (A.val.val (frameColumn E a i) q v)))
  )
private theorem gamma_basis :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) (i : Fin 2),
    gamma E A a q v (EuclideanSpace.basisFun (Fin 2) ℂ i) =
      actualFrame E a q (A.val.val (frameColumn E a i) q v) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q v i
  simp [gamma]
private theorem gamma_apply :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) (z : SU2Model),
    gamma E A a q v z = ∑ i : Fin 2, z i •
      actualFrame E a q (A.val.val (frameColumn E a i) q v) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q v z
  have hz : (∑ i : Fin 2, z i • EuclideanSpace.basisFun (Fin 2) ℂ i) = z := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr z
  conv_lhs => rw [← hz]
  simp only [map_sum, map_smul, gamma_basis]

private theorem frameCoordinate_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a : ASDGeometry.Complement G)
    (σ : ASDAdjoint.OriginalSection E)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a)) (i : Fin 2),
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => actualFrame E a x (σ x) i)
      (frameSet E a) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a σ hσ i
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hs := (hσ q hq).contMDiffAt ((frameSet_open E a).mem_nhds hq)
  have hf := frameForward_smoothAt E a q hq σ ∞ le_rfl hs
  exact (((EuclideanSpace.proj i : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp q hf

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:COORDINATE_EXPANSION_DRAFT:NOT_PASS"; err.flush
private theorem constantCLM_mvfderiv :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] H) (f : ASDGeometry.Complement G → F) (q : ASDGeometry.Complement G)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) f q),
    mvfderiv (𝓡 4) (fun x => L (f x)) q = L.comp (mvfderiv (𝓡 4) f q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F H _ _ _ _ L f q hf
  have hL : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, H) L (f q) :=
    L.differentiableAt.mdifferentiableAt
  change mvfderiv (𝓡 4) (L ∘ f) q = _
  rw [mvfderiv_comp q hL hf, mvfderiv_eq_fderiv, L.fderiv]
  rfl

private theorem coordinate_mvfderiv :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (q : ASDGeometry.Complement G)
    (f : ASDGeometry.Complement G → SU2Model)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) f q)
    (i : Fin 2) (v : TangentSpace (𝓡 4) q),
    mvfderiv (𝓡 4) (fun x => f x i) q v = (mvfderiv (𝓡 4) f q v) i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q f hf i v
  have h := constantCLM_mvfderiv
    ((EuclideanSpace.proj i : SU2Model →L[ℂ] ℂ).restrictScalars ℝ) f q hf
  exact congrFun (congrArg DFunLike.coe h) v
run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:COORDINATE_DERIVATIVE_DRAFT:NOT_PASS"; err.flush
private def gammaForm :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a q : ASDGeometry.Complement G),
    TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.EndModel := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q
  exact (
    LinearMap.toContinuousLinearMap {
        toFun := gamma E A a q
        map_add' := by
          intro v w
          apply ContinuousLinearMap.coe_injective
          apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
          intro i
          change gamma E A a q (v + w) (EuclideanSpace.basisFun (Fin 2) ℂ i) =
            gamma E A a q v (EuclideanSpace.basisFun (Fin 2) ℂ i) +
              gamma E A a q w (EuclideanSpace.basisFun (Fin 2) ℂ i)
          simp only [gamma_basis, map_add]
        map_smul' := by
          intro r v
          apply ContinuousLinearMap.coe_injective
          apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
          intro i
          change gamma E A a q (r • v) (EuclideanSpace.basisFun (Fin 2) ℂ i) =
            r • gamma E A a q v (EuclideanSpace.basisFun (Fin 2) ℂ i)
          simp only [gamma_basis, map_smul]
          exact ((actualFrame E a q).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul r _ }
  )

/-- The original connection in the B57 frame. Both complex Leibniz
applications are the actual original law, localized by bump functions. -/
private theorem original_connection_frame_formula :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a q : ASDGeometry.Complement G)
    (hq : q ∈ frameSet E a) (σ : ASDAdjoint.OriginalSection E)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a))
    (v : TangentSpace (𝓡 4) q),
    actualFrame E a q (A.val.val σ q v) =
      mvfderiv (𝓡 4) (fun x => actualFrame E a x (σ x)) q v +
        gamma E A a q v (actualFrame E a q (σ q)) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q hq σ hσ v
  let c : Fin 2 → ASDGeometry.Complement G → ℂ := fun i x => actualFrame E a x (σ x) i
  let s : Fin 2 → ASDAdjoint.OriginalSection E := fun i x => c i x • frameColumn E a i x
  have hc (i : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (c i) (frameSet E a) :=
    frameCoordinate_smoothOn E a σ hσ i
  have hs (i : Fin 2) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s i x⟩ : TotalSpace SU2Model E.Fiber)) q := by
    exact complex_smul_section_at E (c i) (frameColumn E a i) q
      ((hc i q hq).contMDiffAt ((frameSet_open E a).mem_nhds hq))
      ((frameColumn_smoothOn E a i q hq).contMDiffAt ((frameSet_open E a).mem_nhds hq))
  have hdecomp : σ = s 0 + s 1 := by
    funext x
    simpa [s, c, Fin.sum_univ_two] using frame_decomposition E a x (σ x)
  have hadd := A.val.val.isCovariantDerivativeOnUniv.add
    ((hs 0).mdifferentiableAt (by simp)) ((hs 1).mdifferentiableAt (by simp)) (Set.mem_univ q)
  have h0 := complexLeibniz_local E A (frameSet E a) (frameSet_open E a)
    (c 0) (frameColumn E a 0) (hc 0) (frameColumn_smoothOn E a 0) q hq v
  have h1 := complexLeibniz_local E A (frameSet E a) (frameSet_open E a)
    (c 1) (frameColumn E a 1) (hc 1) (frameColumn_smoothOn E a 1) q hq v
  have hA : A.val.val σ q v =
      (c 0 q • A.val.val (frameColumn E a 0) q v +
        (mvfderiv (𝓡 4) (c 0) q v) • frameColumn E a 0 q) +
      (c 1 q • A.val.val (frameColumn E a 1) q v +
        (mvfderiv (𝓡 4) (c 1) q v) • frameColumn E a 1 q) := by
    rw [hdecomp, hadd]
    simp only [ContinuousLinearMap.add_apply]
    rw [h0, h1]
  have hf := frameForward_smoothAt E a q hq σ ∞ le_rfl
    ((hσ q hq).contMDiffAt ((frameSet_open E a).mem_nhds hq))
  have hd0 := coordinate_mvfderiv q (fun x => actualFrame E a x (σ x))
    (hf.mdifferentiableAt (by simp)) 0 v
  have hd1 := coordinate_mvfderiv q (fun x => actualFrame E a x (σ x))
    (hf.mdifferentiableAt (by simp)) 1 v
  have hb : (∑ i : Fin 2, (mvfderiv (𝓡 4)
      (fun x => actualFrame E a x (σ x)) q v) i •
        EuclideanSpace.basisFun (Fin 2) ℂ i) =
      mvfderiv (𝓡 4) (fun x => actualFrame E a x (σ x)) q v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr
        (mvfderiv (𝓡 4) (fun x => actualFrame E a x (σ x)) q v)
  rw [hA, gamma_apply]
  simp only [Fin.sum_univ_two, map_add, map_smul, frameColumn,
    LinearIsometryEquiv.apply_symm_apply, hd0, hd1, c]
  conv_rhs => rw [← hb]
  simp only [Fin.sum_univ_two]
  abel

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:ORIGINAL_FORMULA_DRAFT:NOT_PASS"; err.flush
private theorem gamma_evaluation_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G),
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => gamma E A a z.proj z.snd)
      ((π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' frameSet E a) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a
  have hA := originalConnection_contMDiffOn_of_global E A.val.val A.val.property
    (frameSet E a) (frameSet_open E a)
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  have hcolumns : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Fin 2 → SU2Model) ∞
      (fun t i => actualFrame E a t.proj (A.val.val (frameColumn E a i) t.proj t.snd)) z := by
    apply contMDiffAt_pi_space.mpr
    intro i
    have hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (∞ + 1)
        (fun x => (⟨x, frameColumn E a i x⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a) := by
      simpa using frameColumn_smoothOn E a i
    have hform := (hA.contMDiff hσ z.proj hz).contMDiffAt ((frameSet_open E a).mem_nhds hz)
    have hp : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
        (fun t : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => t.proj) z :=
      Bundle.contMDiffAt_proj (TangentSpace (𝓡 4))
    have happ := (hform.comp z hp).clm_bundle_apply contMDiffAt_id
    have hpt : (⟨z.proj, A.val.val (frameColumn E a i) z.proj z.snd⟩ :
        TotalSpace SU2Model E.Fiber) ∈
        (Bundle.TotalSpace.proj : TotalSpace SU2Model E.Fiber → ASDGeometry.Complement G) ⁻¹'
          frameSet E a := hz
    have hF := (frameForwardTotal_smoothOn E a _ hpt).contMDiffAt
      (((frameSet_open E a).preimage (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds hpt)
    exact (hF.comp z happ).snd
  have hr := operatorFromColumns.contMDiff.contMDiffAt.comp z hcolumns
  apply hr.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
  intro i
  change gamma E A a t.proj t.snd (EuclideanSpace.basisFun (Fin 2) ℂ i) =
    operatorFromColumns (fun j => actualFrame E a t.proj
      (A.val.val (frameColumn E a j) t.proj t.snd)) (EuclideanSpace.basisFun (Fin 2) ℂ i)
  rw [gamma_basis, operatorFromColumns_basis]

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:GAMMA_REGULARITY_DRAFT:NOT_PASS"; err.flush
private theorem gamma_inner_skew :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a q : ASDGeometry.Complement G) (hq : q ∈ frameSet E a)
    (v : TangentSpace (𝓡 4) q) (i j : Fin 2),
    inner ℂ (gamma E A a q v (EuclideanSpace.basisFun (Fin 2) ℂ i))
        (EuclideanSpace.basisFun (Fin 2) ℂ j) +
      inner ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)
        (gamma E A a q v (EuclideanSpace.basisFun (Fin 2) ℂ j)) = 0 := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q hq v i j
  obtain ⟨si, hsi, heqi⟩ := globalize_original_section E (frameSet E a)
    (frameSet_open E a) (frameColumn E a i) (frameColumn_smoothOn E a i) q hq
  obtain ⟨sj, hsj, heqj⟩ := globalize_original_section E (frameSet E a)
    (frameSet_open E a) (frameColumn E a j) (frameColumn_smoothOn E a j) q hq
  have hi := ((frameColumn_smoothOn E a i q hq).contMDiffAt
    ((frameSet_open E a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hj := ((frameColumn_smoothOn E a j q hq).contMDiffAt
    ((frameSet_open E a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hsi' := (hsi.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hsj' := (hsj.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hAi : A.val.val si q = A.val.val (frameColumn E a i) q :=
    A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsi' hi Filter.univ_mem heqi
  have hAj : A.val.val sj q = A.val.val (frameColumn E a j) q :=
    A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsj' hj Filter.univ_mem heqj
  have hinner : (fun x => E.Hermitian x (si x) (sj x)) =ᶠ[𝓝 q]
      (fun _ => inner ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)
        (EuclideanSpace.basisFun (Fin 2) ℂ j)) := by
    filter_upwards [heqi, heqj] with x hix hjx
    rw [hix, hjx]
    exact (actualFrame E a x).symm.inner_map_map _ _
  have hzero : mvfderiv (𝓡 4) (fun x => E.Hermitian x (si x) (sj x)) q v = 0 := by
    have hder := hinner.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ))
    simp [mvfderiv, hder]
  have hcompat := A.property.2.1 si sj hsi hsj q v
  rw [hzero, hAi, hAj, heqi.self_of_nhds, heqj.self_of_nhds] at hcompat
  have hleft := (actualFrame E a q).inner_map_map
    (A.val.val (frameColumn E a i) q v) (frameColumn E a j q)
  have hright := (actualFrame E a q).inner_map_map
    (frameColumn E a i q) (A.val.val (frameColumn E a j) q v)
  simp only [frameColumn, LinearIsometryEquiv.apply_symm_apply] at hleft hright
  rw [gamma_basis, gamma_basis, hleft, hright]
  simpa [ASDSectors.FramedSU2Bundle.Hermitian, frameColumn] using hcompat.symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:HERMITIAN_DRAFT:NOT_PASS"; err.flush
private theorem gamma_skew :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a q : ASDGeometry.Complement G) (hq : q ∈ frameSet E a)
    (v : TangentSpace (𝓡 4) q),
    star (gamma E A a q v) = -gamma E A a q v := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q hq v
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
  intro i
  apply ext_inner_right_basis (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  intro j
  change inner ℂ ((gamma E A a q v).adjoint (EuclideanSpace.basisFun (Fin 2) ℂ i))
      (EuclideanSpace.basisFun (Fin 2) ℂ j) =
    inner ℂ (-(gamma E A a q v (EuclideanSpace.basisFun (Fin 2) ℂ i)))
      (EuclideanSpace.basisFun (Fin 2) ℂ j)
  rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left]
  have h := gamma_inner_skew E A a q hq v i j
  exact eq_neg_of_add_eq_zero_right h

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:GAMMA_SKEW_DRAFT:NOT_PASS"; err.flush
/-- Actual arbitrary J-section regularity in the chosen B57 frame. The two
columns are obtained by evaluating J's real-Hom inclusion on the actual
local frame, then reconstructing the original complex endomorphism. -/
private theorem adjointCoordinates_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (a q : ASDGeometry.Complement G) (hq : q ∈ frameSet E a)
    (T : ASDAdjoint.Section E) (n : ℕ∞ω) (hn : n ≤ ∞),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) n
      (fun x => (⟨x, T x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) n
      (fun x => adjointCoordinates E a x (T x)) q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J a q hq T n hn
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT
  have hincl := (J.inclusion_smooth.of_le hn).contMDiffAt.comp q hT
  have hcolumns : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → SU2Model) n
      (fun x i => actualFrame E a x
        (ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (frameColumn E a i x))) q := by
    apply contMDiffAt_pi_space.mpr
    intro i
    have hi := ((frameColumn_smoothOn E a i q hq).contMDiffAt
      ((frameSet_open E a).mem_nhds hq)).of_le hn
    have heval := hincl.clm_bundle_apply hi
    exact frameForward_smoothAt E a q hq _ n hn heval
  have hresult := recoverAdjoint.contMDiff.contMDiffAt.comp q
    (operatorFromColumns.contMDiff.contMDiffAt.comp q hcolumns)
  apply hresult.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  have heq : operatorFromColumns (fun i => actualFrame E a x
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (frameColumn E a i x))) =
      ASDAdjoint.AdjointFiber.endInclusion SU2Model (adjointCoordinates E a x (T x)) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro i
    change operatorFromColumns (fun j => actualFrame E a x
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (frameColumn E a j x)))
      (EuclideanSpace.basisFun (Fin 2) ℂ i) = _
    rw [operatorFromColumns_basis, model_endInclusion_value]
    have hv := congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E x
      (actualFrame E a x)) (T x)
    simpa [adjointCoordinates, frameColumn, ASDAdjoint.conjugateInFrame] using
      (congrFun (congrArg DFunLike.coe hv) (EuclideanSpace.basisFun (Fin 2) ℂ i)).symm
  simp only [Function.comp_apply]
  rw [heq, recoverAdjoint_endInclusion]

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:ADJOINT_COORDINATES_DRAFT:NOT_PASS"; err.flush
private theorem adjoint_apply_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (q : ASDGeometry.Complement G) (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E)
    (n : ℕ∞ω) (hn : n ≤ ∞),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) n
      (fun x => (⟨x, T x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) n
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) n
      (fun x => (⟨x, ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (σ x)⟩ :
        TotalSpace SU2Model E.Fiber)) q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J q T σ n hn
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT hσ
  have hincl := (J.inclusion_smooth.of_le hn).contMDiffAt.comp q hT
  exact hincl.clm_bundle_apply hσ

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:ADJOINT_APPLICATION_DRAFT:NOT_PASS"; err.flush
private theorem adjointCoordinates_recover :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a x : ASDGeometry.Complement G)
    (T : ASDAdjoint.Section E),
    recoverAdjoint (operatorFromColumns (fun i => actualFrame E a x
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (frameColumn E a i x)))) =
      adjointCoordinates E a x (T x) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a x T
  have heq : operatorFromColumns (fun i => actualFrame E a x
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (frameColumn E a i x))) =
      ASDAdjoint.AdjointFiber.endInclusion SU2Model (adjointCoordinates E a x (T x)) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro i
    change operatorFromColumns (fun j => actualFrame E a x
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (frameColumn E a j x)))
      (EuclideanSpace.basisFun (Fin 2) ℂ i) = _
    rw [operatorFromColumns_basis, model_endInclusion_value]
    have hv := congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E x
      (actualFrame E a x)) (T x)
    simpa [adjointCoordinates, frameColumn, ASDAdjoint.conjugateInFrame] using
      (congrFun (congrArg DFunLike.coe hv) (EuclideanSpace.basisFun (Fin 2) ℂ i)).symm
  rw [heq, recoverAdjoint_endInclusion]

private theorem adjointCoordinates_differentiableAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (a q : ASDGeometry.Complement G) (hq : q ∈ frameSet E a)
    (T : ASDAdjoint.Section E),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, T x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel)
      (fun x => adjointCoordinates E a x (T x)) q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J a q hq T
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT
  have hincl := J.inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp) |>.comp q hT
  let col := fun (i : Fin 2) x => actualFrame E a x
    (ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (frameColumn E a i x))
  have hcol (i : Fin 2) : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (col i) q := by
    have hi := ((frameColumn_smoothOn E a i q hq).contMDiffAt
      ((frameSet_open E a).mem_nhds hq)).mdifferentiableAt (by simp)
    have heval := hincl.clm_bundle_apply hi
    exact frameForward_differentiableAt E a q hq _ heval
  have h0 := (columnOperator 0).differentiableAt.mdifferentiableAt.comp q (hcol 0)
  have h1 := (columnOperator 1).differentiableAt.mdifferentiableAt.comp q (hcol 1)
  have hsum := h0.add h1
  have hresult := recoverAdjoint.differentiableAt.mdifferentiableAt.comp q hsum
  apply hresult.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  simp only [Function.comp_apply, Pi.add_apply]
  rw [← operatorFromColumns_two (fun i => col i x)]
  exact (adjointCoordinates_recover E a x T).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:ADJOINT_COORDINATES_MDIFF_DRAFT:NOT_PASS"; err.flush
private theorem coordinate_action :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G)
    (T : ASDAdjoint.Fiber E q) (w : E.Fiber q),
    actualFrame E a q (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) T w) =
      modelAdjointAction (adjointCoordinates E a q T) (actualFrame E a q w) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a q T w
  have hv := congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q
    (actualFrame E a q)) T
  have hw := congrArg (fun L : ASDAdjoint.EndModel => L (actualFrame E a q w)) hv
  simpa [adjointCoordinates, modelAdjointAction, ASDAdjoint.AdjointFiber.realEndInclusion,
    ASDAdjoint.conjugateInFrame] using hw.symm

private theorem coordinate_inverse_action :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G)
    (T : ASDAdjoint.AdjointModel) (w : E.Fiber q),
    actualFrame E a q
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) ((adjointCoordinates E a q).symm T) w) =
      modelAdjointAction T (actualFrame E a q w) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a q T w
  have h := coordinate_action E a q ((adjointCoordinates E a q).symm T) w
  simpa using h

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:CONJUGATE_ACTION_DRAFT:NOT_PASS"; err.flush
private def localAdjointD :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (T : ASDAdjoint.Section E)
    (q : ASDGeometry.Complement G),
    TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a T q
  exact (
    (adjointCoordinates E a q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mvfderiv (𝓡 4) (fun x => adjointCoordinates E a x (T x)) q +
          (bracketFirst (adjointCoordinates E a q (T q))).comp (gammaForm E A a q))
  )
private def localModelD :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (T : ASDAdjoint.Section E)
    (z : TangentBundle (𝓡 4) (ASDGeometry.Complement G)),
    ASDAdjoint.AdjointModel := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a T z
  exact (
    mvfderiv (𝓡 4) (fun x => adjointCoordinates E a x (T x)) z.proj z.snd +
        bracketValue (gamma E A a z.proj z.snd) (adjointCoordinates E a z.proj (T z.proj))
  )
private theorem localModelD_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (A : ASDConfiguration.SmoothSU2Connection E) (a : ASDGeometry.Complement G)
    (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞ (localModelD E A a T)
      ((π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' frameSet E a) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J A a T hT
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hZ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
      (fun x => adjointCoordinates E a x (T x)) (frameSet E a) := by
    intro x hx
    exact (adjointCoordinates_smoothAt E J a x hx T ∞ le_rfl hT.contMDiffAt).contMDiffWithinAt
  have hder := LocalTangentCalculus.local_mvfderiv_evaluation_contMDiffOn
    (frameSet E a) (frameSet_open E a) (fun x => adjointCoordinates E a x (T x)) hZ
  have hgam := gamma_evaluation_smoothOn E A a
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 4))
  have hZp := hZ.comp hp.contMDiffOn (fun z hz => hz)
  have hb := (bracketBilinear.contDiff.contMDiff.comp_contMDiffOn hgam).clm_apply hZp
  exact hder.add hb

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:LOCAL_MODEL_SMOOTH_DRAFT:NOT_PASS"; err.flush
private theorem localAdjointD_add_of_coordinates_differentiable :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a q : ASDGeometry.Complement G)
    (T S : ASDAdjoint.Section E)
    (hT : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel)
      (fun x => adjointCoordinates E a x (T x)) q)
    (hS : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel)
      (fun x => adjointCoordinates E a x (S x)) q),
    localAdjointD E A a (T + S) q = localAdjointD E A a T q + localAdjointD E A a S q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q T S hT hS
  have hcoordinate : (fun x => adjointCoordinates E a x ((T + S) x)) =
      (fun x => adjointCoordinates E a x (T x)) +
      (fun x => adjointCoordinates E a x (S x)) := by
    funext x
    simp
  unfold localAdjointD
  rw [hcoordinate, mvfderiv_add hT hS]
  ext v
  simp [bracketFirst, bracketValue, add_mul, mul_add, add_sub_add_comm] <;> abel

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:LOCAL_D_ADD_DRAFT:NOT_PASS"; err.flush
set_option synthInstance.maxHeartbeats 100000 in
private theorem localAdjointD_leibniz_of_coordinates_differentiable :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a q : ASDGeometry.Complement G)
    (f : ASDGeometry.Complement G → ℝ) (T : ASDAdjoint.Section E)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f q)
    (hT : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel)
      (fun x => adjointCoordinates E a x (T x)) q),
    localAdjointD E A a (f • T) q = f q • localAdjointD E A a T q +
      (mvfderiv (𝓡 4) f q).smulRight (T q) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A a q f T hf hT
  have hcoordinate : (fun x => adjointCoordinates E a x ((f • T) x)) =
      f • (fun x => adjointCoordinates E a x (T x)) := by
    funext x
    simp
  unfold localAdjointD
  rw [hcoordinate, mvfderiv_smul hf hT]
  apply ContinuousLinearMap.ext
  intro v
  simp [bracketFirst, bracketValue, end_mul_real_smul, end_real_smul_mul, smul_sub] <;> abel

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:LOCAL_D_LEIBNIZ_DRAFT:NOT_PASS"; err.flush
private theorem localAdjointD_derivativeAction :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (A : ASDConfiguration.SmoothSU2Connection E) (a q : ASDGeometry.Complement G)
    (hq : q ∈ frameSet E a) (T : ASDAdjoint.Section E) (σ : ASDAdjoint.OriginalSection E),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
    ∀ v : TangentSpace (𝓡 4) q,
      ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (localAdjointD E A a T q v) (σ q) =
        ASDAdjoint.derivativeAction E A.val.val T σ q v := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J A a q hq T σ
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT hσ v
  let τ : ASDAdjoint.OriginalSection E := fun x =>
    ASDAdjoint.AdjointFiber.toEnd (E.Fiber x) (T x) (σ x)
  have hτ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a) := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    exact adjoint_apply_smoothAt E J x T σ ∞ le_rfl hT.contMDiffAt hσ.contMDiffAt
  have hσon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a) := hσ.contMDiffOn
  have hZ := (adjointCoordinates_smoothAt E J a q hq T ∞ le_rfl hT.contMDiffAt).mdifferentiableAt (by simp)
  have hu := (frameForward_smoothAt E a q hq σ ∞ le_rfl hσ.contMDiffAt).mdifferentiableAt (by simp)
  have hproduct := model_action_mvfderiv (fun x => adjointCoordinates E a x (T x))
    (fun x => actualFrame E a x (σ x)) q v hZ hu
  have haction : (fun x => actualFrame E a x (τ x)) =
      (fun x => modelAdjointAction (adjointCoordinates E a x (T x)) (actualFrame E a x (σ x))) := by
    funext x
    exact coordinate_action E a x (T x) (σ x)
  have hτformula := original_connection_frame_formula E A a q hq τ hτ v
  have hσformula := original_connection_frame_formula E A a q hq σ hσon v
  rw [haction, hproduct] at hτformula
  apply (actualFrame E a q).injective
  change actualFrame E a q
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) ((adjointCoordinates E a q).symm
        (mvfderiv (𝓡 4) (fun x => adjointCoordinates E a x (T x)) q v +
          bracketValue (gamma E A a q v) (adjointCoordinates E a q (T q)))) (σ q)) = _
  rw [coordinate_inverse_action]
  simp only [ASDAdjoint.derivativeAction, map_sub]
  change _ = actualFrame E a q (A.val.val τ q v) -
    actualFrame E a q (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (T q) (A.val.val σ q v))
  rw [coordinate_action, hτformula, hσformula]
  have hb := bracketValue_end (gamma E A a q v) (gamma_skew E A a q hq v)
    (adjointCoordinates E a q (T q))
  have hsum (X Y : ASDAdjoint.AdjointModel) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (X + Y) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model X + ASDAdjoint.AdjointFiber.toEnd SU2Model Y := rfl
  have hτq : actualFrame E a q (τ q) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (adjointCoordinates E a q (T q))
        (actualFrame E a q (σ q)) := by
    simpa [τ, modelAdjointAction, ASDAdjoint.AdjointFiber.realEndInclusion] using
      coordinate_action E a q (T q) (σ q)
  change ASDAdjoint.AdjointFiber.toEnd SU2Model _ (actualFrame E a q (σ q)) = _
  rw [hsum, hb, hτq]
  simp [modelAdjointAction, ASDAdjoint.AdjointFiber.realEndInclusion,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] <;> abel

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:DERIVATIVE_ACTION_DRAFT:NOT_PASS"; err.flush
private theorem localAdjointD_frame_independent :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (A : ASDConfiguration.SmoothSU2Connection E) (a b q : ASDGeometry.Complement G)
    (ha : q ∈ frameSet E a) (hb : q ∈ frameSet E b) (T : ASDAdjoint.Section E),
    ASDAdjoint.SmoothSection E J T → localAdjointD E A a T q = localAdjointD E A b T q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J A a b q ha hb T
  intro hT
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨σ, hσ, hw⟩ := smoothOriginalSection_surjective_at E q w
  change ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (localAdjointD E A a T q v) w =
    ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (localAdjointD E A b T q v) w
  rw [← hw, localAdjointD_derivativeAction E J A a q ha T σ hT hσ,
    localAdjointD_derivativeAction E J A b q hb T σ hT hσ]

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:FRAME_INDEPENDENCE_DRAFT:NOT_PASS"; err.flush
/-- Only the self-frame is selected globally; q belongs to its own frame set. -/
private def selectedAdjointD :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (T : ASDAdjoint.Section E) (q : ASDGeometry.Complement G),
    TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro A T q
  exact (
    localAdjointD E A q T q
  )
run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:LOCAL_D_DRAFT:NOT_PASS"; err.flush
private def transitionToFrame :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (a b q : ASDGeometry.Complement G),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J a b q
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact (adjointCoordinates E a q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b).symmL ℝ q)

/-- The fixed actual J chart and the B57 chart give an actual continuous
linear equivalence at every point of their overlap. -/
private def transitionEquiv :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (a b q : ASDGeometry.Complement G),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b).baseSet →
      ASDAdjoint.AdjointModel ≃L[ℝ] ASDAdjoint.AdjointModel := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J a b q
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hq
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b).continuousLinearEquivAt ℝ q hq).symm.trans
    (adjointCoordinates E a q).toContinuousLinearEquiv

private theorem transitionEquiv_value :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (a b q : ASDGeometry.Complement G),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hq : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b).baseSet),
      (transitionEquiv E J a b q hq : ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) =
        transitionToFrame E J a b q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J a b q
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hq
  ext z
  simp [transitionEquiv, transitionToFrame, Bundle.Trivialization.symmL_apply, hq]

private theorem transitionInverse_apply :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (a b q : ASDGeometry.Complement G),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hq : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b).baseSet)
      (z : ASDAdjoint.AdjointModel),
      (transitionToFrame E J a b q).inverse z =
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b).continuousLinearMapAt ℝ q
          ((adjointCoordinates E a q).symm z) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J a b q
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hq z
  rw [← transitionEquiv_value E J a b q hq, ContinuousLinearMap.inverse_equiv]
  simp [transitionEquiv, hq]
private theorem transitionToFrame_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (a b q : ASDGeometry.Complement G) (ha : q ∈ frameSet E a),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b).baseSet →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
      (transitionToFrame E J a b) q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J a b q ha
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hb
  apply contMDiffAt_clm_apply_iff.mpr
  intro z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b
  have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      e.toOpenPartialHomeomorph.symm (q, z) :=
    (e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.mpr hb))
  have hs := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := z)))
  have hsection : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, e.symmL ℝ x z⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
    apply hs.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hb] with x hx
    rw [e.symmL_apply hx]
    simpa only [Function.comp_apply, id_eq] using e.mk_symm hx z
  have hc := adjointCoordinates_smoothAt E J a q ha (fun x => e.symmL ℝ x z) ∞ le_rfl hsection
  simpa [transitionToFrame, e] using hc

private theorem transitionInverse_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (a b q : ASDGeometry.Complement G) (ha : q ∈ frameSet E a),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) b).baseSet →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
      (fun x => (transitionToFrame E J a b x).inverse) q := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J a b q ha
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hb
  have hc := transitionToFrame_smoothAt E J a b q ha hb
  have hi := (contDiffAt_map_inverse (n := ∞) (transitionEquiv E J a b q hb)).contMDiffAt
  rw [transitionEquiv_value E J a b q hb] at hi
  exact hi.comp q hc
run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:ACTUAL_J_TRANSITION_DRAFT:NOT_PASS"; err.flush
private def selectedCovariantDerivative :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (A : ASDConfiguration.SmoothSU2Connection E),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J A
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  refine ⟨selectedAdjointD E A, ?_⟩
  constructor
  · intro T S q hT hS hq
    exact localAdjointD_add_of_coordinates_differentiable E A q q T S
      (adjointCoordinates_differentiableAt E J q q (frameSet_self E q) T hT)
      (adjointCoordinates_differentiableAt E J q q (frameSet_self E q) S hS)
  · intro T f q hT hf hq
    exact localAdjointD_leibniz_of_coordinates_differentiable E A q q f T hf
      (adjointCoordinates_differentiableAt E J q q (frameSet_self E q) T hT)

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:NATIVE_COV_DRAFT:NOT_PASS"; err.flush
private theorem selectedCovariantDerivative_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDAdjoint.Geometry E)
    (A : ASDConfiguration.SmoothSU2Connection E),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    CovariantDerivative.ContMDiffCovariantDerivative (selectedCovariantDerivative E J A) ∞ := by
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
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro J A
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  constructor
  constructor
  intro T hT
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] ASDAdjoint.AdjointModel) ∞
    (fun x => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4))
      ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q x q x
      (selectedAdjointD E A T x)) q
  apply contMDiffAt_clm_apply_iff.mpr
  intro w
  let et := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := ASDGeometry.Complement G)) q
  let ej := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hqt : q ∈ et.baseSet := mem_baseSet_trivializationAt _ _ q
  have hqj : q ∈ ej.baseSet := mem_baseSet_trivializationAt _ _ q
  have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Model 4)) (𝓡 4).tangent ∞
      et.toOpenPartialHomeomorph.symm (q, w) :=
    (et.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
      (et.open_target.mem_nhds (et.mem_target.mpr hqt))
  have hframe := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
  have hframe' : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, et.symmL ℝ x w⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    apply hframe.congr_of_eventuallyEq
    filter_upwards [et.open_baseSet.mem_nhds hqt] with x hx
    rw [et.symmL_apply hx]
    simpa only [Function.comp_apply, id_eq] using et.mk_symm hx w
  have hmem : (⟨q, et.symmL ℝ q w⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)) ∈
      (π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' frameSet E q := frameSet_self E q
  have hopen : IsOpen ((π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' frameSet E q) :=
    (frameSet_open E q).preimage (FiberBundle.continuous_proj (Model 4) (TangentSpace (𝓡 4)))
  have hT' : ASDAdjoint.SmoothSection E J T := by
    simpa [ASDAdjoint.SmoothSection, contMDiffOn_univ] using hT
  have hmodel := ((localModelD_smoothOn E J A q T hT' _ hmem).contMDiffAt
    (hopen.mem_nhds hmem)).comp q hframe'
  have hinv := transitionInverse_smoothAt E J q q q (frameSet_self E q) hqj
  have hresult := hinv.clm_apply hmodel
  apply hresult.congr_of_eventuallyEq
  filter_upwards [et.open_baseSet.mem_nhds hqt, ej.open_baseSet.mem_nhds hqj,
    (frameSet_open E q).mem_nhds (frameSet_self E q)] with x hxt hxj hxa
  have hchoice : selectedAdjointD E A T x = localAdjointD E A q T x := by
    exact localAdjointD_frame_independent E J A x q x (frameSet_self E x) hxa T hT'
  rw [hchoice, transitionInverse_apply E J q q x hxj]
  simp [ContinuousLinearMap.inCoordinates, localAdjointD, localModelD, gammaForm,
    bracketFirst, bracketValue, et, ej, hxt, hxj, (ej.linear ℝ hxj).map_add]

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:GLOBAL_SMOOTH_DRAFT:NOT_PASS"; err.flush
end ActualFrame
run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:FRAME_DRAFT:NOT_PASS"; err.flush
theorem inducedConnectionGoal :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (A : ASDConfiguration.SmoothSU2Connection E), ASDAdjoint.InducedConnectionGoal E J A.val.val := by
  intro K d G E J A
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
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  refine ⟨⟨selectedCovariantDerivative E J A, selectedCovariantDerivative_smooth E J A, ?_⟩⟩
  intro T σ hT hσ q v
  exact localAdjointD_derivativeAction E J A q q (frameSet_self E q) T σ hT hσ v

noncomputable def nativeAdjointConnection :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (A : ASDConfiguration.SmoothSU2Connection E), ASDAdjoint.NativeAdjointConnection E J A.val.val :=
  fun E J A => Classical.choice (inducedConnectionGoal E J A)

theorem nativeAdjointConnection_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (A : ASDConfiguration.SmoothSU2Connection E), nativeAdjointConnection E J A = Classical.choice (inducedConnectionGoal E J A) := by
  intro K d G E J A
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:WHOLE_DRAFT_NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B62_BOUNDARY:SOURCE_EOF_NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction