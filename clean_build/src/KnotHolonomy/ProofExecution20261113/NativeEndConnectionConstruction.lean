import KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import KnotHolonomy.FullContracts20261013.ASDWeightedGauge
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.GaugeGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
/-- These aliases pin the existing operator and Frobenius dictionaries. -/
local instance endModelNormedAddGroup : NormedAddCommGroup ASDAdjoint.EndModel := inferInstance
local instance endModelNormedSpace : NormedSpace ℝ ASDAdjoint.EndModel := inferInstance
local instance frobeniusModelNormedAddGroup : NormedAddCommGroup ASDWeightedGauge.EndModel := inferInstance
local instance frobeniusModelNormedSpace : NormedSpace ℝ ASDWeightedGauge.EndModel := inferInstance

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

private theorem originalConnection_contMDiffOn_of_global
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    ∀ (D : CovariantDerivative (𝓡 4) SU2Model (E.Fiber)),
      CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := SU2Model) ∞ D.toFun U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:ORIGINAL_LOCALITY_DRAFT:NOT_PASS"; err.flush
private theorem globalize_original_section
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U →
      ∀ (σ : ASDAdjoint.OriginalSection E),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) U →
        ∀ q ∈ U, ∃ τ : ASDAdjoint.OriginalSection E,
          ASDAdjoint.SmoothOriginalSection E τ ∧ (∀ᶠ x in 𝓝 q, τ x = σ x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:GLOBALIZE_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:GLOBAL_COMPLEX_DRAFT:NOT_PASS"; err.flush
private theorem complex_smul_section_at (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    ∀ (f : ASDGeometry.Complement G → ℂ) (σ : ASDAdjoint.OriginalSection E)
      (q : ASDGeometry.Complement G),
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, f x • σ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:COMPLEX_SECTION_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:COMPLEX_LEIBNIZ_DRAFT:NOT_PASS"; err.flush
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
run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:COLUMNS_DRAFT:NOT_PASS"; err.flush
private def complexCompReal : ASDAdjoint.EndModel →L[ℝ]
    ASDAdjoint.EndModel →L[ℝ] ASDAdjoint.EndModel :=
  (ContinuousLinearMap.compL ℂ SU2Model SU2Model SU2Model).bilinearRestrictScalars ℝ

private theorem complexCompReal_apply (A B : ASDAdjoint.EndModel) :
    complexCompReal A B = A.comp B := rfl


/-- Both directions preserve the fixed Frobenius and operator topologies. -/
private def modelToEnd : ASDWeightedGauge.EndModel →L[ℝ] ASDAdjoint.EndModel :=
  (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap.restrictScalars ℝ

private def recoverFull : ASDAdjoint.EndModel →L[ℝ] ASDWeightedGauge.EndModel :=
  (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap.restrictScalars ℝ

private theorem recoverFull_endInclusion (z : ASDWeightedGauge.EndModel) :
    recoverFull (modelToEnd z) = z := by
  exact (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm_apply_apply z


/-- The coefficient uses the operator norm and the end value keeps the
original normalized-trace norm. The only bridge is the fixed equivalence. -/
private def fullBracketValue (g : ASDAdjoint.EndModel) (z : ASDWeightedGauge.EndModel) :
    ASDWeightedGauge.EndModel :=
  recoverFull (g.comp (modelToEnd z) - (modelToEnd z).comp g)

private def fullBracketOperator (g : ASDAdjoint.EndModel) :
    ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel :=
  LinearMap.toContinuousLinearMap {
    toFun := fullBracketValue g
    map_add' := by
      intro z w
      simp [fullBracketValue, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, sub_add_sub_comm]
    map_smul' := by
      intro r z
      simp [fullBracketValue, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_sub] }

private def fullBracketBilinear : ASDAdjoint.EndModel →L[ℝ]
    ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel :=
  LinearMap.toContinuousLinearMap {
    toFun := fullBracketOperator
    map_add' := by
      intro g h
      ext z
      simp [fullBracketOperator, fullBracketValue, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.add_comp, add_sub_add_comm]
    map_smul' := by
      intro r g
      ext z
      simp [fullBracketOperator, fullBracketValue, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.smul_comp, smul_sub] }

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:FULL_BRACKET_DRAFT:NOT_PASS"; err.flush

private def modelEndAction : ASDWeightedGauge.EndModel →L[ℝ] SU2Model →L[ℝ] SU2Model :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (modelToEnd z).restrictScalars ℝ
    map_add' := by intro z w; ext v; simp
    map_smul' := by intro r z; ext v; simp }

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
    ∀ (Z : ASDGeometry.Complement G → ASDWeightedGauge.EndModel)
    (u : ASDGeometry.Complement G → SU2Model) (q : ASDGeometry.Complement G)
    (v : TangentSpace (𝓡 4) q)
    (hZ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel) Z q)
    (hu : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) u q),
    mvfderiv (𝓡 4) (fun x => modelEndAction (Z x) (u x)) q v =
      modelEndAction (mvfderiv (𝓡 4) Z q v) (u q) +
        modelEndAction (Z q) (mvfderiv (𝓡 4) u q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Z u q v hZ hu
  have hprod : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model)
      (fun x => modelEndAction (Z x) (u x)) q :=
    (modelEndAction.differentiable.comp_mdifferentiableAt hZ).clm_apply hu
  rw [manifold_derivative_eq_chart _ q hprod, manifold_derivative_eq_chart _ q hZ,
    manifold_derivative_eq_chart _ q hu]
  have hc := modelEndAction.fderiv_of_bilinear
    (chart_differentiable_of_mdifferentiable Z q hZ)
    (chart_differentiable_of_mdifferentiable u q hu)
  have he := congrArg (fun L : Model 4 →L[ℝ] SU2Model => L v) hc
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, extChartAt_to_inv, add_comm] at he
  convert he using 1

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:MODEL_ACTION_DERIVATIVE_DRAFT:NOT_PASS"; err.flush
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
private def coordinateLinear (a q : ASDGeometry.Complement G) :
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
    ASDWeightedGauge.EndFiber E q ≃ₗ[ℝ] ASDWeightedGauge.EndModel := by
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
  let U := actualFrame E a q
  exact {
    toFun := fun T => U.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd _ T)
    invFun := fun T => U.symm.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd _ T)
    left_inv := by
      intro T
      exact U.conjStarAlgEquiv.symm_apply_apply T
    right_inv := by
      intro T
      exact U.conjStarAlgEquiv.apply_symm_apply T
    map_add' := by
      intro A B
      exact map_add U.conjStarAlgEquiv A B
    map_smul' := by
      intro r A
      change U.conjStarAlgEquiv (r • A) = r • U.conjStarAlgEquiv A
      rw [← IsScalarTower.algebraMap_smul ℂ r A, map_smul]
      exact IsScalarTower.algebraMap_smul ℂ r _
  }

private def coordinate (a q : ASDGeometry.Complement G) :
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
    ASDWeightedGauge.EndFiber E q ≃L[ℝ] ASDWeightedGauge.EndModel := by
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
  exact (coordinateLinear E a q).toContinuousLinearEquiv

private theorem coordinate_end (a q : ASDGeometry.Complement G)
    (T : ASDWeightedGauge.EndFiber E q) :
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
    ASDAdjoint.FrobeniusEnd.toEnd SU2Model (coordinate E a q T) =
      (actualFrame E a q).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd _ T) := by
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
  rfl

private theorem coordinate_inverse_end (a q : ASDGeometry.Complement G)
    (T : ASDWeightedGauge.EndModel) :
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
    ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) ((coordinate E a q).symm T) =
      (actualFrame E a q).symm.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd _ T) := by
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
  rfl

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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:FRAME_COLUMN_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:FORWARD_TOTAL_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:FORWARD_PULLBACK_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:FORWARD_MDIFF_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:SPANNING_SECTION_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:FRAME_DECOMPOSITION_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:COORDINATE_EXPANSION_DRAFT:NOT_PASS"; err.flush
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
run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:COORDINATE_DERIVATIVE_DRAFT:NOT_PASS"; err.flush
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:ORIGINAL_FORMULA_DRAFT:NOT_PASS"; err.flush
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
      (Bundle.contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt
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
    operatorFromColumns (fun i => actualFrame E a t.proj
      (A.val.val (frameColumn E a i) t.proj t.snd)) (EuclideanSpace.basisFun (Fin 2) ℂ i)
  rw [gamma_basis, operatorFromColumns_basis]

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:GAMMA_REGULARITY_DRAFT:NOT_PASS"; err.flush

private theorem coordinate_action :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G)
    (T : ASDWeightedGauge.EndFiber E q) (w : E.Fiber q),
    actualFrame E a q (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) T w) =
      modelEndAction (coordinate E a q T) (actualFrame E a q w) := by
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
  change actualFrame E a q (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) T w) =
    (actualFrame E a q).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) T)
      (actualFrame E a q w)
  simp

private theorem coordinate_inverse_action :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a q : ASDGeometry.Complement G)
    (T : ASDWeightedGauge.EndModel) (w : E.Fiber q),
    actualFrame E a q
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) ((coordinate E a q).symm T) w) =
      modelEndAction T (actualFrame E a q w) := by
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
  have h := coordinate_action E a q ((coordinate E a q).symm T) w
  simpa using h

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:CONJUGATE_ACTION_DRAFT:NOT_PASS"; err.flush

private def localEndD :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (T : ASDWeightedGauge.EndSection E)
    (q : ASDGeometry.Complement G),
    TangentSpace (𝓡 4) q →L[ℝ] ASDWeightedGauge.EndFiber E q := by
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
    (coordinate E a q).symm.toContinuousLinearMap.comp
        (mvfderiv (𝓡 4) (fun x => coordinate E a x (T x)) q +
          (fullBracketBilinear.flip (coordinate E a q (T q))).comp (gammaForm E A a q))
  )
private def localModelD :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (T : ASDWeightedGauge.EndSection E)
    (z : TangentBundle (𝓡 4) (ASDGeometry.Complement G)),
    ASDWeightedGauge.EndModel := by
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
    mvfderiv (𝓡 4) (fun x => coordinate E a x (T x)) z.proj z.snd +
        fullBracketValue (gamma E A a z.proj z.snd) (coordinate E a z.proj (T z.proj))
  )

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:LOCAL_FORMULA_DRAFT:NOT_PASS"; err.flush

private theorem endCoordinates_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (a q : ASDGeometry.Complement G) (hq : q ∈ frameSet E a)
    (T : ASDWeightedGauge.EndSection E) (n : ℕ∞ω) (hn : n ≤ ∞),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) n
      (fun x => (⟨x, T x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel) n
      (fun x => coordinate E a x (T x)) q := by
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
        (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (frameColumn E a i x))) q := by
    apply contMDiffAt_pi_space.mpr
    intro i
    have hi := ((frameColumn_smoothOn E a i q hq).contMDiffAt
      ((frameSet_open E a).mem_nhds hq)).of_le hn
    have heval := hincl.clm_bundle_apply hi
    exact frameForward_smoothAt E a q hq _ n hn heval
  have hresult := recoverFull.contMDiff.contMDiffAt.comp q
    (operatorFromColumns.contMDiff.contMDiffAt.comp q hcolumns)
  apply hresult.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  have heq : operatorFromColumns (fun i => actualFrame E a x
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (frameColumn E a i x))) =
      modelToEnd (coordinate E a x (T x)) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro i
    change operatorFromColumns (fun i => actualFrame E a x
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (frameColumn E a i x)))
      (EuclideanSpace.basisFun (Fin 2) ℂ i) = _
    rw [operatorFromColumns_basis]
    have hv := coordinate_action E a x (T x) (frameColumn E a i x)
    simpa [frameColumn, modelEndAction, modelToEnd] using hv
  change coordinate E a x (T x) = recoverFull (operatorFromColumns (fun i => actualFrame E a x
    (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (frameColumn E a i x))))
  rw [heq, recoverFull_endInclusion]

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:END_COORDINATES_DRAFT:NOT_PASS"; err.flush
private theorem end_apply_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (q : ASDGeometry.Complement G) (T : ASDWeightedGauge.EndSection E) (σ : ASDAdjoint.OriginalSection E)
    (n : ℕ∞ω) (hn : n ≤ ∞),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) n
      (fun x => (⟨x, T x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) n
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) n
      (fun x => (⟨x, ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (σ x)⟩ :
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:END_APPLICATION_DRAFT:NOT_PASS"; err.flush

private theorem endCoordinates_recover :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (a x : ASDGeometry.Complement G)
    (T : ASDWeightedGauge.EndSection E),
    recoverFull (operatorFromColumns (fun i => actualFrame E a x
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (frameColumn E a i x)))) =
      coordinate E a x (T x) := by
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
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (frameColumn E a i x))) =
      modelToEnd (coordinate E a x (T x)) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro i
    change operatorFromColumns (fun i => actualFrame E a x
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (frameColumn E a i x)))
      (EuclideanSpace.basisFun (Fin 2) ℂ i) = _
    rw [operatorFromColumns_basis]
    have hv := coordinate_action E a x (T x) (frameColumn E a i x)
    simpa [frameColumn, modelEndAction, modelToEnd] using hv
  rw [heq, recoverFull_endInclusion]

private theorem endCoordinates_differentiableAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (a q : ASDGeometry.Complement G) (hq : q ∈ frameSet E a)
    (T : ASDWeightedGauge.EndSection E),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      (fun x => (⟨x, T x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel)
      (fun x => coordinate E a x (T x)) q := by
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
    (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (frameColumn E a i x))
  have hcol (i : Fin 2) : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (col i) q := by
    have hi := ((frameColumn_smoothOn E a i q hq).contMDiffAt
      ((frameSet_open E a).mem_nhds hq)).mdifferentiableAt (by simp)
    have heval := hincl.clm_bundle_apply hi
    exact frameForward_differentiableAt E a q hq _ heval
  have h0 := (columnOperator 0).differentiableAt.mdifferentiableAt.comp q (hcol 0)
  have h1 := (columnOperator 1).differentiableAt.mdifferentiableAt.comp q (hcol 1)
  have hsum := h0.add h1
  have hresult := recoverFull.differentiableAt.mdifferentiableAt.comp q hsum
  apply hresult.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  change coordinate E a x (T x) = recoverFull
    (columnOperator 0 (col 0 x) + columnOperator 1 (col 1 x))
  rw [← operatorFromColumns_two (fun i => col i x)]
  exact (endCoordinates_recover E a x T).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:END_COORDINATES_MDIFF_DRAFT:NOT_PASS"; err.flush

private theorem localEndD_add_of_coordinates_differentiable :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a q : ASDGeometry.Complement G)
    (T S : ASDWeightedGauge.EndSection E)
    (hT : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel)
      (fun x => coordinate E a x (T x)) q)
    (hS : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel)
      (fun x => coordinate E a x (S x)) q),
    localEndD E A a (T + S) q = localEndD E A a T q + localEndD E A a S q := by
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
  have hcoordinate : (fun x => coordinate E a x ((T + S) x)) =
      (fun x => coordinate E a x (T x)) +
      (fun x => coordinate E a x (S x)) := by
    funext x
    simp
  unfold localEndD
  rw [hcoordinate, mvfderiv_add hT hS]
  ext v
  simp [fullBracketBilinear, fullBracketOperator, fullBracketValue, add_mul, mul_add, add_sub_add_comm] <;> abel

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:LOCAL_D_ADD_DRAFT:NOT_PASS"; err.flush
private theorem localEndD_leibniz_of_coordinates_differentiable :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a q : ASDGeometry.Complement G)
    (f : ASDGeometry.Complement G → ℝ) (T : ASDWeightedGauge.EndSection E)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f q)
    (hT : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel)
      (fun x => coordinate E a x (T x)) q),
    localEndD E A a (f • T) q = f q • localEndD E A a T q +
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
  have hcoordinate : (fun x => coordinate E a x ((f • T) x)) =
      f • (fun x => coordinate E a x (T x)) := by
    funext x
    simp
  unfold localEndD
  rw [hcoordinate, mvfderiv_smul hf hT]
  ext v
  simp [fullBracketBilinear, fullBracketOperator, fullBracketValue, mul_smul_comm, smul_mul_assoc] <;> abel

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:LOCAL_D_LEIBNIZ_DRAFT:NOT_PASS"; err.flush

private theorem localEndD_derivativeAction :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (A : ASDConfiguration.SmoothSU2Connection E) (a q : ASDGeometry.Complement G)
    (hq : q ∈ frameSet E a) (T : ASDWeightedGauge.EndSection E) (σ : ASDAdjoint.OriginalSection E),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ASDWeightedGauge.SmoothEndSection E J T → ASDAdjoint.SmoothOriginalSection E σ →
    ∀ v : TangentSpace (𝓡 4) q,
      ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (localEndD E A a T q v) (σ q) =
        A.val.val (fun x => ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (σ x)) q v - ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (T q) (A.val.val σ q v) := by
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
    ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber x) (T x) (σ x)
  have hτ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a) := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    exact end_apply_smoothAt E J x T σ ∞ le_rfl hT.contMDiffAt hσ.contMDiffAt
  have hσon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a) := hσ.contMDiffOn
  have hZ := (endCoordinates_smoothAt E J a q hq T ∞ le_rfl hT.contMDiffAt).mdifferentiableAt (by simp)
  have hu := (frameForward_smoothAt E a q hq σ ∞ le_rfl hσ.contMDiffAt).mdifferentiableAt (by simp)
  have hproduct := model_action_mvfderiv (fun x => coordinate E a x (T x))
    (fun x => actualFrame E a x (σ x)) q v hZ hu
  have haction : (fun x => actualFrame E a x (τ x)) =
      (fun x => modelEndAction (coordinate E a x (T x)) (actualFrame E a x (σ x))) := by
    funext x
    exact coordinate_action E a x (T x) (σ x)
  have hτformula := original_connection_frame_formula E A a q hq τ hτ v
  have hσformula := original_connection_frame_formula E A a q hq σ hσon v
  rw [haction, hproduct] at hτformula
  apply (actualFrame E a q).injective
  change actualFrame E a q
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) ((coordinate E a q).symm
        (mvfderiv (𝓡 4) (fun x => coordinate E a x (T x)) q v +
          fullBracketValue (gamma E A a q v) (coordinate E a q (T q)))) (σ q)) = _
  rw [coordinate_inverse_action]
  rw [map_sub]
  change _ = actualFrame E a q (A.val.val τ q v) -
    actualFrame E a q (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (T q) (A.val.val σ q v))
  rw [coordinate_action, hτformula, hσformula]
  have hτq : actualFrame E a q (τ q) =
      modelEndAction (coordinate E a q (T q)) (actualFrame E a q (σ q)) :=
    coordinate_action E a q (T q) (σ q)
  rw [hτq]
  simp [modelEndAction, fullBracketValue, modelToEnd, recoverFull,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
  abel

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:DERIVATIVE_ACTION_DRAFT:NOT_PASS"; err.flush
private theorem localEndD_frame_independent :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (A : ASDConfiguration.SmoothSU2Connection E) (a b q : ASDGeometry.Complement G)
    (ha : q ∈ frameSet E a) (hb : q ∈ frameSet E b) (T : ASDWeightedGauge.EndSection E),
    ASDWeightedGauge.SmoothEndSection E J T → localEndD E A a T q = localEndD E A b T q := by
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
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨σ, hσ, hw⟩ := smoothOriginalSection_surjective_at E q w
  change ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (localEndD E A a T q v) w =
    ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (localEndD E A b T q v) w
  rw [← hw, localEndD_derivativeAction E J A a q ha T σ hT hσ,
    localEndD_derivativeAction E J A b q hb T σ hT hσ]

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:FRAME_INDEPENDENCE_DRAFT:NOT_PASS"; err.flush
/-- Only the self-frame is selected globally; q belongs to its own frame set. -/

private theorem localModelD_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (A : ASDConfiguration.SmoothSU2Connection E) (a : ASDGeometry.Complement G)
    (T : ASDWeightedGauge.EndSection E) (hT : ASDWeightedGauge.SmoothEndSection E J T),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ASDWeightedGauge.EndModel) ∞ (localModelD E A a T)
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
  have hZ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel) ∞
      (fun x => coordinate E a x (T x)) (frameSet E a) := by
    intro x hx
    exact (endCoordinates_smoothAt E J a x hx T ∞ le_rfl hT.contMDiffAt).contMDiffWithinAt
  have hder := LocalTangentCalculus.local_mvfderiv_evaluation_contMDiffOn
    (frameSet E a) (frameSet_open E a) (fun x => coordinate E a x (T x)) hZ
  have hgam := gamma_evaluation_smoothOn E A a
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (π (Model 4) (TangentSpace (𝓡 4) (M := ASDGeometry.Complement G))) :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 4))
  have hZp := hZ.comp hp.contMDiffOn (fun z hz => hz)
  have hb := (fullBracketBilinear.contDiff.contMDiff.comp_contMDiffOn hgam).clm_apply hZp
  exact hder.add hb

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:LOCAL_MODEL_SMOOTH_DRAFT:NOT_PASS"; err.flush

private def selectedEndD :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (T : ASDWeightedGauge.EndSection E) (q : ASDGeometry.Complement G),
    TangentSpace (𝓡 4) q →L[ℝ] ASDWeightedGauge.EndFiber E q := by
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
    localEndD E A q T q
  )
run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:LOCAL_D_DRAFT:NOT_PASS"; err.flush
private def transitionToFrame :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (a b q : ASDGeometry.Complement G),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel := by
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
  exact (coordinate E a q).toContinuousLinearMap.comp
    ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).symmL ℝ q)

/-- The fixed actual J chart and the B57 chart give an actual continuous
linear equivalence at every point of their overlap. -/
private def transitionEquiv :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (a b q : ASDGeometry.Complement G),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).baseSet →
      ASDWeightedGauge.EndModel ≃L[ℝ] ASDWeightedGauge.EndModel := by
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
  exact ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).continuousLinearEquivAt ℝ q hq).symm.trans
    (coordinate E a q)

private theorem transitionEquiv_value :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (a b q : ASDGeometry.Complement G),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hq : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).baseSet),
      (transitionEquiv E J a b q hq : ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel) =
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
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (a b q : ASDGeometry.Complement G),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hq : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).baseSet)
      (z : ASDWeightedGauge.EndModel),
      (transitionToFrame E J a b q).inverse z =
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).continuousLinearMapAt ℝ q
          ((coordinate E a q).symm z) := by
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
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (a b q : ASDGeometry.Complement G) (ha : q ∈ frameSet E a),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).baseSet →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel) ∞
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
  let e := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b
  have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel))
      ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      e.toOpenPartialHomeomorph.symm (q, z) :=
    (e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.mpr hb))
  have hs := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := z)))
  have hsection : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, e.symmL ℝ x z⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) q := by
    apply hs.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hb] with x hx
    rw [e.symmL_apply hx]
    simpa only [Function.comp_apply, id_eq] using e.mk_symm hx z
  have hc := endCoordinates_smoothAt E J a q ha (fun x => e.symmL ℝ x z) ∞ le_rfl hsection
  simpa [transitionToFrame, e] using hc

private theorem transitionInverse_smoothAt :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (a b q : ASDGeometry.Complement G) (ha : q ∈ frameSet E a),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).baseSet →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel) ∞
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
run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:ACTUAL_J_TRANSITION_DRAFT:NOT_PASS"; err.flush
private def selectedCovariantDerivative :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
    (A : ASDConfiguration.SmoothSU2Connection E),
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    CovariantDerivative (𝓡 4) ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) := by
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
  refine ⟨selectedEndD E A, ?_⟩
  constructor
  · intro T S q hT hS hq
    exact localEndD_add_of_coordinates_differentiable E A q q T S
      (endCoordinates_differentiableAt E J q q (frameSet_self E q) T hT)
      (endCoordinates_differentiableAt E J q q (frameSet_self E q) S hS)
  · intro T f q hT hf hq
    exact localEndD_leibniz_of_coordinates_differentiable E A q q f T hf
      (endCoordinates_differentiableAt E J q q (frameSet_self E q) T hT)

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:NATIVE_COV_DRAFT:NOT_PASS"; err.flush
private theorem selectedCovariantDerivative_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle; letI := originalFiberSmooth E;
    ∀ (J : ASDWeightedGauge.EndGeometry E)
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
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] ASDWeightedGauge.EndModel) ∞
    (fun x => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4))
      ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q x q x
      (selectedEndD E A T x)) q
  apply contMDiffAt_clm_apply_iff.mpr
  intro w
  let et := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := ASDGeometry.Complement G)) q
  let ej := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) q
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
  have hT' : ASDWeightedGauge.SmoothEndSection E J T := by
    simpa [ASDWeightedGauge.SmoothEndSection, contMDiffOn_univ] using hT
  have hmodel := ((localModelD_smoothOn E J A q T hT' _ hmem).contMDiffAt
    (hopen.mem_nhds hmem)).comp q hframe'
  have hinv := transitionInverse_smoothAt E J q q q (frameSet_self E q) hqj
  have hresult := hinv.clm_apply hmodel
  apply hresult.congr_of_eventuallyEq
  filter_upwards [et.open_baseSet.mem_nhds hqt, ej.open_baseSet.mem_nhds hqj,
    (frameSet_open E q).mem_nhds (frameSet_self E q)] with x hxt hxj hxa
  have hchoice : selectedEndD E A T x = localEndD E A q T x := by
    exact localEndD_frame_independent E J A x q x (frameSet_self E x) hxa T hT'
  rw [hchoice, transitionInverse_apply E J q q x hxj]
  simp [ContinuousLinearMap.inCoordinates, localEndD, localModelD, gammaForm,
    fullBracketBilinear, fullBracketOperator, fullBracketValue, et, ej, hxt, hxj,
    (ej.linear ℝ hxj).map_add]

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:GLOBAL_SMOOTH_DRAFT:NOT_PASS"; err.flush

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:BODY_DRAFT_NOT_PASS"; err.flush
end ActualFrame
theorem nativeEndConnectionGoal : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) (A : ASDConfiguration.SmoothSU2Connection E), ASDWeightedGauge.NativeEndConnectionGoal E H A.val.val := by
  intro K d G E H A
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
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  refine ⟨⟨selectedCovariantDerivative E H A, selectedCovariantDerivative_smooth E H A, ?_⟩⟩
  intro T σ hT hσ q v
  exact localEndD_derivativeAction E H A q q (frameSet_self E q) T σ hT hσ v


noncomputable def nativeEndConnection : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) (A : ASDConfiguration.SmoothSU2Connection E), ASDWeightedGauge.NativeEndConnection E H A.val.val :=
  fun E H A => Classical.choice (nativeEndConnectionGoal E H A)

theorem nativeEndConnection_full_value : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) (A : ASDConfiguration.SmoothSU2Connection E), nativeEndConnection E H A = Classical.choice (nativeEndConnectionGoal E H A) := by
  intro K d G E H A
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:WHOLE_DRAFT_NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B64_BOUNDARY:SOURCE_EOF_NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
