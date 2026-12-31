import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates
import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivativeSmooth
import KnotHolonomy.ProofExecution20261113.S4NativeSpinHermitianCompatibility
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
open Set Function Filter Bundle Manifold Module InnerProductSpace
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise TensorProduct InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDSectors
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedCovariantDerivative
universe u
local instance : InnerProductSpace ℂ H4 := PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
variable (E : ASDSectors.NativeSU2Bundle.{u} S4)
run_cmd do let e ← IO.getStderr; e.putStrLn "B160:SOURCE_BEGIN:NOT_PASS"; e.flush

/-- Ordinary real smoothness of the fixed complex operations. -/
local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_mul).contMDiff.comp h

local instance : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model where
  contMDiff_smul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ × SU2Model) ∞
        (@id (ℂ × SU2Model)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × SU2Model => p.1 • p.2) from contDiff_smul).contMDiff.comp h

local instance : ContMDiffConstSMul 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model where
  contMDiff_const_smul c := (contDiff_const_smul (𝕜 := ℝ) (F := SU2Model) c).contMDiff

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ x hx := (contDiffAt_inv ℝ hx).contMDiffAt

/-- The actual squared fiber norm, pulled back by the actual inverse bundle chart.
The chart target records the exact domain where this expression is smooth. -/
private theorem chart_normSquare_smooth :
    letI := E.normedFiber
    letI := E.hermitianFiber
    letI := E.realNormedFiber
    letI := E.scalarTower
    letI := E.totalTopology
    letI := E.fiberBundle
    letI := E.complexVectorBundle
    letI := E.realVectorBundle
    letI := E.smoothVectorBundle
    ∀ (a : S4),
      let e := trivializationAt SU2Model E.Fiber a
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℝ) ∞
        (fun p => ‖(e.toOpenPartialHomeomorph.symm p).snd‖ ^ 2) e.target := by
  letI := E.normedFiber
  letI := E.hermitianFiber
  letI := E.realNormedFiber
  letI := E.scalarTower
  letI := E.totalTopology
  letI := E.fiberBundle
  letI := E.complexVectorBundle
  letI := E.realVectorBundle
  letI := E.smoothVectorBundle
  try dsimp only
  intro a
  let e := trivializationAt SU2Model E.Fiber a
  have he := e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)
  simpa only [Function.comp_def] using E.normSquare_smooth.comp_contMDiffOn he

run_cmd do let err ← IO.getStderr; err.putStrLn "B160_BOUNDARY:CHART_NORM_DRAFT:NOT_PASS"; err.flush

/-- Pullback along a smooth model-coordinate section, on the same chart base. -/
private theorem chart_normSquare_section_smooth :
    letI := E.normedFiber
    letI := E.hermitianFiber
    letI := E.realNormedFiber
    letI := E.scalarTower
    letI := E.totalTopology
    letI := E.fiberBundle
    letI := E.complexVectorBundle
    letI := E.realVectorBundle
    letI := E.smoothVectorBundle
    ∀ (a : S4) (z : S4 → SU2Model),
      let e := trivializationAt SU2Model E.Fiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖(e.toOpenPartialHomeomorph.symm (q, z q)).snd‖ ^ 2) e.baseSet := by
  letI := E.normedFiber
  letI := E.hermitianFiber
  letI := E.realNormedFiber
  letI := E.scalarTower
  letI := E.totalTopology
  letI := E.fiberBundle
  letI := E.complexVectorBundle
  letI := E.realVectorBundle
  letI := E.smoothVectorBundle
  try dsimp only
  intro a z hz
  let e := trivializationAt SU2Model E.Fiber a
  have hz' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (q, z q)) e.baseSet := contMDiffOn_id.prodMk hz
  have hm : MapsTo (fun q => (q, z q)) e.baseSet e.target := by
    intro q hq
    exact e.mem_target.mpr hq
  simpa only [Function.comp_def] using (chart_normSquare_smooth E a).comp hz' hm

run_cmd do let err ← IO.getStderr; err.putStrLn "B160_BOUNDARY:SECTION_NORM_DRAFT:NOT_PASS"; err.flush
/-- The same smooth squared norm expressed through the complex-linear inverse. -/
private theorem chart_symmL_normSquare_section_smooth :
    letI := E.normedFiber
    letI := E.hermitianFiber
    letI := E.realNormedFiber
    letI := E.scalarTower
    letI := E.totalTopology
    letI := E.fiberBundle
    letI := E.complexVectorBundle
    letI := E.realVectorBundle
    letI := E.smoothVectorBundle
    ∀ (a : S4) (z : S4 → SU2Model),
      let e := trivializationAt SU2Model E.Fiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖e.symmL ℂ q (z q)‖ ^ 2) e.baseSet := by
  letI := E.normedFiber
  letI := E.hermitianFiber
  letI := E.realNormedFiber
  letI := E.scalarTower
  letI := E.totalTopology
  letI := E.fiberBundle
  letI := E.complexVectorBundle
  letI := E.realVectorBundle
  letI := E.smoothVectorBundle
  try dsimp only
  intro a z hz
  let e := trivializationAt SU2Model E.Fiber a
  apply (chart_normSquare_section_smooth E a z hz).congr
  intro q hq
  have hpair : (⟨q, e.symmL ℂ q (z q)⟩ : TotalSpace SU2Model E.Fiber) =
      e.toOpenPartialHomeomorph.symm (q, z q) := by
    rw [e.symmL_apply hq]
    exact e.mk_symm hq (z q)
  exact congrArg (fun p : TotalSpace SU2Model E.Fiber => ‖p.snd‖ ^ 2) hpair

run_cmd do let err ← IO.getStderr; err.putStrLn "B160_BOUNDARY:SYMM_L_NORM_DRAFT:NOT_PASS"; err.flush
/-- Complex polarization after pulling the model coordinates into the actual fiber. -/
private theorem chart_inner_polarization :
    letI := E.normedFiber
    letI := E.hermitianFiber
    letI := E.realNormedFiber
    letI := E.scalarTower
    letI := E.totalTopology
    letI := E.fiberBundle
    letI := E.complexVectorBundle
    letI := E.realVectorBundle
    letI := E.smoothVectorBundle
    ∀ (a q : S4) (z w : SU2Model),
      let e := trivializationAt SU2Model E.Fiber a
      inner ℂ (e.symmL ℂ q z) (e.symmL ℂ q w) =
        (((‖e.symmL ℂ q (z + w)‖ : ℂ) ^ 2 -
            (‖e.symmL ℂ q (z - w)‖ : ℂ) ^ 2) +
          ((‖e.symmL ℂ q (z - Complex.I • w)‖ : ℂ) ^ 2 -
            (‖e.symmL ℂ q (z + Complex.I • w)‖ : ℂ) ^ 2) * Complex.I) / 4 := by
  letI := E.normedFiber
  letI := E.hermitianFiber
  letI := E.realNormedFiber
  letI := E.scalarTower
  letI := E.totalTopology
  letI := E.fiberBundle
  letI := E.complexVectorBundle
  letI := E.realVectorBundle
  letI := E.smoothVectorBundle
  try dsimp only
  intro a q z w
  let e := trivializationAt SU2Model E.Fiber a
  have hI : (RCLike.I : ℂ) = Complex.I := rfl
  simpa only [e, map_add, map_sub, map_smul, hI] using!
    (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (e.symmL ℂ q z) (e.symmL ℂ q w))

run_cmd do let err ← IO.getStderr; err.putStrLn "B160_BOUNDARY:POLARIZATION_DRAFT:NOT_PASS"; err.flush
/-- A complex-valued version of the pulled-back squared norm. -/
private theorem chart_symmL_normSquare_complex_smooth :
    letI := E.normedFiber
    letI := E.hermitianFiber
    letI := E.realNormedFiber
    letI := E.scalarTower
    letI := E.totalTopology
    letI := E.fiberBundle
    letI := E.complexVectorBundle
    letI := E.realVectorBundle
    letI := E.smoothVectorBundle
    ∀ (a : S4) (z : S4 → SU2Model),
      let e := trivializationAt SU2Model E.Fiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun q => ((‖e.symmL ℂ q (z q)‖ ^ 2 : ℝ) : ℂ)) e.baseSet := by
  letI := E.normedFiber
  letI := E.hermitianFiber
  letI := E.realNormedFiber
  letI := E.scalarTower
  letI := E.totalTopology
  letI := E.fiberBundle
  letI := E.complexVectorBundle
  letI := E.realVectorBundle
  letI := E.smoothVectorBundle
  try dsimp only
  intro a z hz
  have h := Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
    (chart_symmL_normSquare_section_smooth E a z hz)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h

run_cmd do let err ← IO.getStderr; err.putStrLn "B160_BOUNDARY:COMPLEX_NORM_DRAFT:NOT_PASS"; err.flush
/-- The Hermitian pairing of two smooth model-coordinate sections is smooth.
No independent smoothness assumption on the fiber inner products is used. -/
private theorem chart_inner_section_smooth :
    letI := E.normedFiber
    letI := E.hermitianFiber
    letI := E.realNormedFiber
    letI := E.scalarTower
    letI := E.totalTopology
    letI := E.fiberBundle
    letI := E.complexVectorBundle
    letI := E.realVectorBundle
    letI := E.smoothVectorBundle
    ∀ (a : S4) (z w : S4 → SU2Model),
      let e := trivializationAt SU2Model E.Fiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ w e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun q => inner ℂ (e.symmL ℂ q (z q)) (e.symmL ℂ q (w q))) e.baseSet := by
  letI := E.normedFiber
  letI := E.hermitianFiber
  letI := E.realNormedFiber
  letI := E.scalarTower
  letI := E.totalTopology
  letI := E.fiberBundle
  letI := E.complexVectorBundle
  letI := E.realVectorBundle
  letI := E.smoothVectorBundle
  try dsimp only
  intro a z w hz hw
  let e := trivializationAt SU2Model E.Fiber a
  have hplus : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => z q + w q) e.baseSet := by exact hz.add hw
  have hminus : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => z q - w q) e.baseSet := by exact hz.sub hw
  have himinus : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => z q - Complex.I • w q) e.baseSet := by exact hz.sub (hw.const_smul Complex.I)
  have hiplus : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => z q + Complex.I • w q) e.baseSet := by exact hz.add (hw.const_smul Complex.I)
  have h1 := chart_symmL_normSquare_complex_smooth E a (fun q => z q + w q) hplus
  have h2 := chart_symmL_normSquare_complex_smooth E a (fun q => z q - w q) hminus
  have h3 := chart_symmL_normSquare_complex_smooth E a (fun q => z q - Complex.I • w q) himinus
  have h4 := chart_symmL_normSquare_complex_smooth E a (fun q => z q + Complex.I • w q) hiplus
  have hp : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => (((‖e.symmL ℂ q (z q + w q)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ q (z q - w q)‖ ^ 2 : ℝ) : ℂ) +
        (((‖e.symmL ℂ q (z q - Complex.I • w q)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ q (z q + Complex.I • w q)‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4)
      e.baseSet := by
    exact ((h1.sub h2).add ((h3.sub h4).mul contMDiffOn_const)).div_const 4
  apply hp.congr
  intro q hq
  rw [chart_inner_polarization E a q (z q) (w q)]
  push_cast <;> rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B160_BOUNDARY:INNER_SECTION_DRAFT:NOT_PASS"; err.flush

private theorem globalize_original_section
    :
    ∀ (U : Set (S4)), IsOpen U →
      ∀ (σ : ((q : S4) → E.Fiber q)),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) U →
        ∀ q ∈ U, ∃ τ : ((q : S4) → E.Fiber q),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) ∧ (∀ᶠ x in 𝓝 q, τ x = σ x) := by
  intro U hU σ hσ q hq
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ((q : S4) → E.Fiber q) := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) := by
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B160:GLOBALIZE_DRAFT:NOT_PASS"; err.flush
private theorem original_local_metric
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) :
    ∀ (U : Set S4), IsOpen U → ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) U →
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) U →
      ∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v) := by
  intro U hU s t hs ht p hp v
  obtain ⟨S, hS, hSs⟩ := globalize_original_section E U hU s hs p hp
  obtain ⟨T, hT, hTt⟩ := globalize_original_section E U hU t ht p hp
  have hAs := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hS.contMDiffAt.mdifferentiableAt (by simp))
    ((hs p hp).contMDiffAt (hU.mem_nhds hp) |>.mdifferentiableAt (by simp))
    Filter.univ_mem hSs
  have hAt := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hT.contMDiffAt.mdifferentiableAt (by simp))
    ((ht p hp).contMDiffAt (hU.mem_nhds hp) |>.mdifferentiableAt (by simp))
    Filter.univ_mem hTt
  have hinner : (fun q => inner ℂ (S q) (T q)) =ᶠ[𝓝 p]
      (fun q => inner ℂ (s q) (t q)) := by
    filter_upwards [hSs, hTt] with q hqS hqT
    rw [hqS, hqT]
  have hder : mvfderiv (𝓡 4) (fun q => inner ℂ (S q) (T q)) p =
      mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p := by
    unfold mvfderiv
    rw [hinner.mfderiv_eq]
    rw [hSs.self_of_nhds, hTt.self_of_nhds]
    ext w
    rfl
  have hh := hH S T hS hT p v
  rw [hder, hAs, hAt, hSs.self_of_nhds, hTt.self_of_nhds] at hh
  exact hh

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:LOCAL_METRIC_DRAFT:NOT_PASS"; e.flush

private theorem complex_smul_section_at :
    ∀ (f : S4 → ℂ) (σ : ((q : S4) → E.Fiber q))
      (q : S4),
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, f x • σ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B160:COMPLEX_SECTION_DRAFT:NOT_PASS"; err.flush
/-- Original norm-square smoothness implies smooth fiber pairing on every open set. -/
private theorem original_inner_local_smooth
    (U : Set S4) (hU : IsOpen U) (s t : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) U) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => inner ℂ (s q) (t q)) U := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  have hsp := (hs p hp).contMDiffAt (hU.mem_nhds hp)
  have htp := (ht p hp).contMDiffAt (hU.mem_nhds hp)
  have hit := complex_smul_section_at E (fun _ => Complex.I) t p contMDiffAt_const htp
  have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => ((‖s q + t q‖ ^ 2 : ℝ) : ℂ)) p := by
    exact Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p
      (E.normSquare_smooth.contMDiffAt.comp p (hsp.add_section htp))
  have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => ((‖s q - t q‖ ^ 2 : ℝ) : ℂ)) p := by
    exact Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p
      (E.normSquare_smooth.contMDiffAt.comp p (hsp.sub_section htp))
  have h3 : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => ((‖s q - Complex.I • t q‖ ^ 2 : ℝ) : ℂ)) p := by
    exact Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p
      (E.normSquare_smooth.contMDiffAt.comp p (hsp.sub_section hit))
  have h4 : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => ((‖s q + Complex.I • t q‖ ^ 2 : ℝ) : ℂ)) p := by
    exact Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p
      (E.normSquare_smooth.contMDiffAt.comp p (hsp.add_section hit))
  have hpol : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞
      (fun q => (((‖s q + t q‖ ^ 2 : ℝ) : ℂ) - ((‖s q - t q‖ ^ 2 : ℝ) : ℂ) +
        (((‖s q - Complex.I • t q‖ ^ 2 : ℝ) : ℂ) -
          ((‖s q + Complex.I • t q‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4) p := by
    exact ((h1.sub h2).add ((h3.sub h4).mul contMDiffAt_const)).div_const 4
  apply hpol.congr_of_eventuallyEq
  filter_upwards with q
  have hI : (RCLike.I : ℂ) = Complex.I := rfl
  have h := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (s q) (t q)
  rw [hI] at h
  push_cast at h ⊢
  exact h

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:INNER_LOCAL_DRAFT:NOT_PASS"; e.flush

attribute [local instance] S4TwistedClifford.importSafePlusNormedSpaceReal
  S4TwistedClifford.importSafeMinusNormedSpaceReal
  S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

private theorem nativePlus_connection_local_smooth :
    ∀ (D : CovariantDerivative (𝓡 4) H2 NativePlus),
      CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ (U : Set (S4)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := H2) ∞ D.toFun U := by
  intro D hD U hU
  refine ⟨?_⟩
  intro σ hσ
  intro q hq
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ∀ x : S4, NativePlus x := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace H2 NativePlus)) := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace H2 NativePlus)) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := H2)
        (E := NativePlus) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  have hτon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun x => (⟨x, τ x⟩ : TotalSpace H2 NativePlus)) Set.univ := by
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B160:ORIGINAL_LOCALITY_DRAFT:NOT_PASS"; err.flush

private theorem nativeMinus_connection_local_smooth :
    ∀ (D : CovariantDerivative (𝓡 4) H2 NativeMinus),
      CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ (U : Set (S4)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := H2) ∞ D.toFun U := by
  intro D hD U hU
  refine ⟨?_⟩
  intro σ hσ
  intro q hq
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ∀ x : S4, NativeMinus x := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace H2 NativeMinus)) := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace H2 NativeMinus)) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := H2)
        (E := NativeMinus) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  have hτon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun x => (⟨x, τ x⟩ : TotalSpace H2 NativeMinus)) Set.univ := by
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

run_cmd do let err ← IO.getStderr; err.putStrLn "B160:ORIGINAL_LOCALITY_DRAFT:NOT_PASS"; err.flush

private def columnsLinear : (Fin 4 → TensorModel) →ₗ[ℝ]
    (S4StereographicMetric.E4 →L[ℝ] TensorModel) where
  toFun c := ∑ i : Fin 4, (EuclideanSpace.proj i : S4StereographicMetric.E4 →L[ℝ] ℝ).smulRight (c i)
  map_add' c d := by
    ext x
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    ext x
    simp only [Pi.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_comm]
    rfl

private def columnsToOperator : (Fin 4 → TensorModel) →L[ℝ]
    (S4StereographicMetric.E4 →L[ℝ] TensorModel) :=
  columnsLinear.toContinuousLinearMap

private theorem columnsToOperator_apply (c : Fin 4 → TensorModel) (x : S4StereographicMetric.E4) :
    columnsToOperator c x = ∑ i : Fin 4, x i • c i := by
  simp [columnsToOperator, columnsLinear]

private theorem columnsToOperator_reconstruct (L : S4StereographicMetric.E4 →L[ℝ] TensorModel) :
    columnsToOperator (fun i => L ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) = L := by
  ext x
  rw [columnsToOperator_apply]
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  simp only [EuclideanSpace.basisFun_repr] at h
  simpa only [map_sum, map_smul] using congrArg L h

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:COLUMNS_DRAFT:NOT_PASS"; e.flush

private theorem plus_frame_column_smooth (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q
        ((plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (plusChart a).baseSet := by
  let e := plusChart a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' H2 x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem minus_frame_column_smooth (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q
        ((minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (minusChart a).baseSet := by
  let e := minusChart a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' H2 x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_FRAME_DRAFT:NOT_PASS"; e.flush


def plusSpinGamma (a p : S4) (v : TangentSpace (𝓡 4) p) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((plusChart a).continuousLinearMapAt ℂ p
    (S4NativeSpinCovariantDerivative.spinConnectionPlus
      (fun q : S4 => (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) i

private theorem plus_spin_gamma_smooth (a : S4) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun t : TangentBundle (𝓡 4) S4 => plusSpinGamma a t.proj t.snd)
      ((fun t : TangentBundle (𝓡 4) S4 => t.proj) ⁻¹'
        (plusChart a).baseSet) := by
  let e := plusChart a
  let frame : Fin 2 → (q : S4) → NativePlus q := fun j q =>
    e.symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
  have hlocal := nativePlus_connection_local_smooth S4NativeSpinCovariantDerivative.spinConnectionPlus S4NativeSpinCovariantDerivativeSmooth.native_spin_covariant_smooth.1 e.baseSet e.open_baseSet
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  have hframe : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' H2 q (frame j q)) e.baseSet := by
    simpa [frame, e] using plus_frame_column_smooth a j
  have hform := (hlocal.contMDiff hframe z.proj hz).contMDiffAt (e.open_baseSet.mem_nhds hz)
  have hp : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
      (fun t : TangentBundle (𝓡 4) S4 => t.proj) z :=
    (Bundle.contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt
  have happ := (hform.comp z hp).clm_bundle_apply contMDiffAt_id
  have hpoint : (⟨z.proj, S4NativeSpinCovariantDerivative.spinConnectionPlus (frame j) z.proj z.snd⟩ : TotalSpace H2 NativePlus) ∈ e.source :=
    e.mem_source.mpr hz
  have hchart := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hcoord := (hchart.comp z happ).snd
  have hi := (((EuclideanSpace.proj i : H2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp z hcoord
  apply hi.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt (e.open_baseSet.mem_nhds hz)] with t ht
  change (e.continuousLinearMapAt ℂ t.proj (S4NativeSpinCovariantDerivative.spinConnectionPlus (frame j) t.proj t.snd)) i =
    (e ⟨t.proj, S4NativeSpinCovariantDerivative.spinConnectionPlus (frame j) t.proj t.snd⟩).2 i
  exact congrArg (fun w : H2 => w i)
    (e.continuousLinearMapAt_apply_of_mem ℂ ht (S4NativeSpinCovariantDerivative.spinConnectionPlus (frame j) t.proj t.snd))

def minusSpinGamma (a p : S4) (v : TangentSpace (𝓡 4) p) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((minusChart a).continuousLinearMapAt ℂ p
    (S4NativeSpinCovariantDerivative.spinConnectionMinus
      (fun q : S4 => (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) i

private theorem minus_spin_gamma_smooth (a : S4) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun t : TangentBundle (𝓡 4) S4 => minusSpinGamma a t.proj t.snd)
      ((fun t : TangentBundle (𝓡 4) S4 => t.proj) ⁻¹'
        (minusChart a).baseSet) := by
  let e := minusChart a
  let frame : Fin 2 → (q : S4) → NativeMinus q := fun j q =>
    e.symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
  have hlocal := nativeMinus_connection_local_smooth S4NativeSpinCovariantDerivative.spinConnectionMinus S4NativeSpinCovariantDerivativeSmooth.native_spin_covariant_smooth.2 e.baseSet e.open_baseSet
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  have hframe : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' H2 q (frame j q)) e.baseSet := by
    simpa [frame, e] using minus_frame_column_smooth a j
  have hform := (hlocal.contMDiff hframe z.proj hz).contMDiffAt (e.open_baseSet.mem_nhds hz)
  have hp : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
      (fun t : TangentBundle (𝓡 4) S4 => t.proj) z :=
    (Bundle.contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt
  have happ := (hform.comp z hp).clm_bundle_apply contMDiffAt_id
  have hpoint : (⟨z.proj, S4NativeSpinCovariantDerivative.spinConnectionMinus (frame j) z.proj z.snd⟩ : TotalSpace H2 NativeMinus) ∈ e.source :=
    e.mem_source.mpr hz
  have hchart := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hcoord := (hchart.comp z happ).snd
  have hi := (((EuclideanSpace.proj i : H2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp z hcoord
  apply hi.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt (e.open_baseSet.mem_nhds hz)] with t ht
  change (e.continuousLinearMapAt ℂ t.proj (S4NativeSpinCovariantDerivative.spinConnectionMinus (frame j) t.proj t.snd)) i =
    (e ⟨t.proj, S4NativeSpinCovariantDerivative.spinConnectionMinus (frame j) t.proj t.snd⟩).2 i
  exact congrArg (fun w : H2 => w i)
    (e.continuousLinearMapAt_apply_of_mem ℂ ht (S4NativeSpinCovariantDerivative.spinConnectionMinus (frame j) t.proj t.snd))

set_option maxSynthPendingDepth 4 in
/-- The fixed tensor map is smoothly bilinear in the two actual matrix coefficients. -/
private theorem tensor_gamma_model_smooth
    (U : Set (TangentBundle (𝓡 4) S4))
    (g h : TangentBundle (𝓡 4) S4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hg : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ g U)
    (hh : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ h U) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, TensorModel →L[ℂ] TensorModel) ∞
      (fun z => TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (g z))
            (ContinuousLinearMap.id ℂ SU2Model) +
        TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
          (S4NativeSpinBundles.matrixActionComplex (h z))) U := by
  have hg' := (S4NativeSpinBundles.matrixActionComplex.restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn hg
  have hh' := (S4NativeSpinBundles.matrixActionComplex.restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn hh
  have hmap := (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := H2 →L[ℂ] H2)
    (F := (H2 →L[ℂ] H2) →L[ℝ] (TensorModel →L[ℂ] TensorModel)) (n := ∞)
    S4TwistedTransitionSmoothness.tensorMapBilinearReal)
  have ha := hmap.comp_contMDiffOn hg'
  have hid : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, H2 →L[ℂ] H2) ∞
      (fun _ : TangentBundle (𝓡 4) S4 => ContinuousLinearMap.id ℂ H2) U := contMDiffOn_const
  have hb := (hmap.comp_contMDiffOn hid).clm_apply hh'
  have hc := ha.clm_apply hid
  convert hc.add hb using 1
  funext z
  simp only [Pi.add_apply, Function.comp_def]
  change TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (g z))
      (ContinuousLinearMap.id ℂ SU2Model) +
    TensorProduct.mapL (ContinuousLinearMap.id ℂ H2) (S4NativeSpinBundles.matrixActionComplex (h z)) =
    S4TwistedTransitionSmoothness.tensorMapBilinearReal
      (S4NativeSpinBundles.matrixActionComplex (g z)) (ContinuousLinearMap.id ℂ H2) +
    S4TwistedTransitionSmoothness.tensorMapBilinearReal (ContinuousLinearMap.id ℂ H2)
      (S4NativeSpinBundles.matrixActionComplex (h z))
  rw [congrFun (congrFun S4TwistedTransitionSmoothness.tensorMapBilinear_values.2
    (S4NativeSpinBundles.matrixActionComplex (g z))) (ContinuousLinearMap.id ℂ H2),
    congrFun (congrFun S4TwistedTransitionSmoothness.tensorMapBilinear_values.2
      (ContinuousLinearMap.id ℂ H2)) (S4NativeSpinBundles.matrixActionComplex (h z))]

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:TENSOR_GAMMA_MODEL_DRAFT:NOT_PASS"; e.flush

theorem plus_tensor_gamma_smooth
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (a b : S4) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, TensorModel →L[ℂ] TensorModel) ∞
      (fun z : TangentBundle (𝓡 4) S4 =>
        TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (plusSpinGamma a z.proj z.snd))
          (ContinuousLinearMap.id ℂ SU2Model) +
        TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
          (S4NativeSpinBundles.matrixActionComplex
            (S4FundamentalConnectionCoordinates.fundamentalGamma E A b z.proj z.snd)))
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹'
        ((plusChart a).baseSet ∩ (S4LocalTwistedCharts.fundamentalChart E b).baseSet)) := by
  apply tensor_gamma_model_smooth
  · exact (plus_spin_gamma_smooth a).mono (fun _ hz => hz.1)
  · exact (S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA b).mono (fun _ hz => hz.2)

theorem minus_tensor_gamma_smooth
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (a b : S4) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, TensorModel →L[ℂ] TensorModel) ∞
      (fun z : TangentBundle (𝓡 4) S4 =>
        TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (minusSpinGamma a z.proj z.snd))
          (ContinuousLinearMap.id ℂ SU2Model) +
        TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
          (S4NativeSpinBundles.matrixActionComplex
            (S4FundamentalConnectionCoordinates.fundamentalGamma E A b z.proj z.snd)))
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹'
        ((minusChart a).baseSet ∩ (S4LocalTwistedCharts.fundamentalChart E b).baseSet)) := by
  apply tensor_gamma_model_smooth
  · exact (minus_spin_gamma_smooth a).mono (fun _ hz => hz.1)
  · exact (S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA b).mono (fun _ hz => hz.2)

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:ACTUAL_GAMMA_DRAFT:NOT_PASS"; e.flush

def tensorDerivativeCoords (f : S4 → TensorModel) (p₀ q : S4) :
    S4StereographicMetric.E4 →L[ℝ] TensorModel :=
  inTangentCoordinates (𝓡 4) 𝓘(ℝ,TensorModel) id f
    (mfderiv (𝓡 4) 𝓘(ℝ,TensorModel) f) p₀ q

theorem tensorDerivativeCoords_smooth_at (f : S4 → TensorModel) (p₀ : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞ f p₀) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,S4StereographicMetric.E4 →L[ℝ] TensorModel) ∞
      (tensorDerivativeCoords f p₀) p₀ := by
  exact hf.mfderiv_const (by simp)

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:COORD_DERIVATIVE_DRAFT:NOT_PASS"; e.flush

theorem plus_coordinate_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ : (q : S4) → TwistedPlus E q) (p : S4),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q => ((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ p hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  rw [Bundle.contMDiffAt_section] at hσ
  exact hσ

theorem minus_coordinate_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ : (q : S4) → TwistedMinus E q) (p : S4),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q => ((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ p hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  rw [Bundle.contMDiffAt_section] at hσ
  exact hσ

/-- Fixed tangent-chart basis fields, smooth on their actual chart base. -/
private theorem tangent_frame_column_smooth (p₀ : S4) (i : Fin 4) :
    let e := trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => Bundle.TotalSpace.mk' S4StereographicMetric.E4 q
        (e.symmL ℝ q ((EuclideanSpace.basisFun (Fin 4) ℝ) i))) e.baseSet := by
  dsimp only
  let e := trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,S4StereographicMetric.E4)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 x
        ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4)
      (c := (EuclideanSpace.basisFun (Fin 4) ℝ) i) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:TANGENT_FRAME_DRAFT:NOT_PASS"; e.flush

/-- Algebraic four-term identity using the original tensor-product inner product. -/
private theorem tensor_inner_four_terms
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (a da b db : V) (x dx y dy : W) :
    inner ℂ (da ⊗ₜ[ℂ] x + a ⊗ₜ[ℂ] dx) (b ⊗ₜ[ℂ] y) +
      inner ℂ (a ⊗ₜ[ℂ] x) (db ⊗ₜ[ℂ] y + b ⊗ₜ[ℂ] dy) =
      (inner ℂ da b + inner ℂ a db) * inner ℂ x y +
      inner ℂ a b * (inner ℂ dx y + inner ℂ x dy) := by
  simp only [inner_add_left, inner_add_right, TensorProduct.inner_tmul]
  ring

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:TENSOR_INNER_ALGEBRA_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
/-- A smooth model-valued section evaluated against each genuine tangent frame column. -/
theorem tensor_gamma_column_smooth
    (p₀ : S4) (i : Fin 4) (U : Set S4) (hU : IsOpen U) (hp : p₀ ∈ U)
    (G : TangentBundle (𝓡 4) S4 → (TensorModel →L[ℂ] TensorModel))
    (hG : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, TensorModel →L[ℂ] TensorModel) ∞ G
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹' U))
    (f : S4 → TensorModel) (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞ f p₀) :
    let e := trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀
    ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞
      (fun q => G (Bundle.TotalSpace.mk' S4StereographicMetric.E4 q
        (e.symmL ℝ q ((EuclideanSpace.basisFun (Fin 4) ℝ) i))) (f q)) p₀ := by
  dsimp only
  let e := trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀
  have he : p₀ ∈ e.baseSet := mem_baseSet_trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀
  have hX := ((tangent_frame_column_smooth p₀ i) p₀ he).contMDiffAt (e.open_baseSet.mem_nhds he)
  have hopen : IsOpen ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹' U) :=
    hU.preimage (FiberBundle.continuous_proj S4StereographicMetric.E4 (TangentSpace (𝓡 4)))
  have hz : Bundle.TotalSpace.mk' S4StereographicMetric.E4 p₀
      (e.symmL ℝ p₀ ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) ∈
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹' U) := hp
  have hGp := (hG _ hz).contMDiffAt (hopen.mem_nhds hz)
  have hGx := hGp.comp p₀ hX
  have hreal := ((ContinuousLinearMap.restrictScalarsIsometry ℂ TensorModel TensorModel ℝ ℝ).toContinuousLinearMap.contMDiff.contMDiffAt).comp p₀ hGx
  exact hreal.clm_apply hf

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:GAMMA_COLUMNS_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
/-- Smoothness of all four fixed model columns implies smoothness of the operator. -/
theorem operator_smooth_of_columns (L : S4 → (S4StereographicMetric.E4 →L[ℝ] TensorModel))
    (p : S4)
    (h : ∀ i : Fin 4, ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => L q ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, S4StereographicMetric.E4 →L[ℝ] TensorModel) ∞ L p := by
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 4 → TensorModel) ∞
      (fun q i => L q ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) p :=
    contMDiffAt_pi_space.mpr h
  have hr := columnsToOperator.contDiff.contMDiff.contMDiffAt.comp p hc
  have heq : (fun q => columnsToOperator
      (fun i => L q ((EuclideanSpace.basisFun (Fin 4) ℝ) i))) = L := by
    funext q
    exact columnsToOperator_reconstruct (L q)
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, S4StereographicMetric.E4 →L[ℝ] TensorModel) ∞
    (fun q => columnsToOperator
      (fun i => L q ((EuclideanSpace.basisFun (Fin 4) ℝ) i))) p at hr
  rw [heq] at hr
  exact hr

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:OPERATOR_COLUMNS_DRAFT:NOT_PASS"; e.flush

/-- The inherited H4 pairing is differentiable along differentiable maps on S4. -/
private theorem ambient_inner_mdiff_at (ψ φ : S4 → H4) (p : S4)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) φ p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => inner ℂ (ψ q) (φ q)) p := by
  let dψ : TangentSpace (𝓡 4) p →L[ℝ] H4 :=
    (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p
  let dφ : TangentSpace (𝓡 4) p →L[ℝ] H4 :=
    (NormedSpace.fromTangentSpace (φ p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, H4) φ p
  have hψF := hψ.hasMFDerivAt
  have hφF := hφ.hasMFDerivAt
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => inner ℂ (ψ q) (φ q)) p
      ((NormedSpace.fromTangentSpace (inner ℂ (ψ p) (φ p))).symm.toContinuousLinearMap ∘L
        ((fderivInnerCLM ℂ (ψ p, φ p)).comp (dψ.prod dφ))) := by
    exact ⟨hψF.1.inner hφF.1, by simpa [dψ, dφ] using! hψF.2.inner ℂ hφF.2⟩
  exact hp.mdifferentiableAt

/-- Native local section differentiability supplies the original ambient pairing. -/
private theorem plus_native_inner_mdiff_at (s t : (q : S4) → NativePlus q) (p : S4)
    (hs : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2))
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2))
      (fun q => Bundle.TotalSpace.mk' H2 q (t q)) p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => inner ℂ (s q : H4) (t q : H4)) p := by
  have he : ∀ (σ : (q : S4) → NativePlus q),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2))
        (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) (fun q => (σ q : H4)) p := by
    intro σ hσ
    have h := (S4NativeSpinBundles.nativePlus_embedding_smooth.mdifferentiableAt
      (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
    simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using h.snd
  exact ambient_inner_mdiff_at _ _ p (he s hs) (he t ht)

private theorem minus_native_inner_mdiff_at (s t : (q : S4) → NativeMinus q) (p : S4)
    (hs : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2))
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2))
      (fun q => Bundle.TotalSpace.mk' H2 q (t q)) p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => inner ℂ (s q : H4) (t q : H4)) p := by
  have he : ∀ (σ : (q : S4) → NativeMinus q),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2))
        (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) (fun q => (σ q : H4)) p := by
    intro σ hσ
    have h := (S4NativeSpinBundles.nativeMinus_embedding_smooth.mdifferentiableAt
      (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
    simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using h.snd
  exact ambient_inner_mdiff_at _ _ p (he s hs) (he t ht)

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:NATIVE_INNER_MDIFF_DRAFT:NOT_PASS"; e.flush

/-- Complex multiplication differentiated over the original real S4 model. -/
private theorem real_base_complex_mul (f g : S4 → ℂ) (p : S4)
    (v : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) g p) :
    mvfderiv (𝓡 4) (fun q => f q * g q) p v =
      f p * mvfderiv (𝓡 4) g p v + mvfderiv (𝓡 4) f p v * g p := by
  let df : TangentSpace (𝓡 4) p →L[ℝ] ℂ :=
    (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p
  let dg : TangentSpace (𝓡 4) p →L[ℝ] ℂ :=
    (NormedSpace.fromTangentSpace (g p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, ℂ) g p
  have hF := hf.hasMFDerivAt
  have hG := hg.hasMFDerivAt
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => f q • g q) p
      ((NormedSpace.fromTangentSpace (f p • g p)).symm.toContinuousLinearMap ∘L
        (f p • dg + df.smulRight (g p))) := by
    exact ⟨hF.1.smul hG.1, by simpa [df, dg] using! hF.2.smul hG.2⟩
  have hm : mvfderiv (𝓡 4) (fun q => f q • g q) p v =
      f p • mvfderiv (𝓡 4) g p v + (mvfderiv (𝓡 4) f p v) • g p := by
    unfold mvfderiv
    rw [hp.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, df, dg]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p • g p)).apply_symm_apply _
  simpa only [smul_eq_mul] using hm

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:REAL_COMPLEX_MUL_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
/-- Derivative of an actual plus pure-tensor pairing, using the original two metrics. -/
private theorem plus_pure_tensor_pairing_derivative
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (U : Set S4) (hU : IsOpen U)
    (s s' : (q : S4) → NativePlus q) (t t' : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U)
    (hs' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s' q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) U)
    (ht' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t' q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q ⊗ₜ[ℂ] t q) (s' q ⊗ₜ[ℂ] t' q)) p v =
      (inner ℂ (S4NativeSpinCovariantDerivative.spinConnectionPlus s p v : H4) (s' p : H4) +
        inner ℂ (s p : H4) (S4NativeSpinCovariantDerivative.spinConnectionPlus s' p v : H4)) *
          inner ℂ (t p) (t' p) +
      inner ℂ (s p : H4) (s' p : H4) *
        (inner ℂ (A t p v) (t' p) + inner ℂ (t p) (A t' p v)) := by
  have hsp := ((hs p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hs'p := ((hs' p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hn := plus_native_inner_mdiff_at s s' p hsp hs'p
  have he := ((original_inner_local_smooth E U hU t t' ht ht' p hp).contMDiffAt
    (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hpair : (fun q => inner ℂ (s q ⊗ₜ[ℂ] t q) (s' q ⊗ₜ[ℂ] t' q)) =
      (fun q => inner ℂ (s q : H4) (s' q : H4) * inner ℂ (t q) (t' q)) := by
    funext q
    rw [TensorProduct.inner_tmul]
    rfl
  rw [hpair, real_base_complex_mul _ _ p v hn he]
  rw [S4NativeSpinHermitianCompatibility.native_spin_local_metric.1 s s' p hsp hs'p v,
    original_local_metric E A hH U hU t t' ht ht' p hp v]
  ring

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_PURE_PAIRING_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
/-- Derivative of an actual minus pure-tensor pairing, using the original two metrics. -/
private theorem minus_pure_tensor_pairing_derivative
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (U : Set S4) (hU : IsOpen U)
    (s s' : (q : S4) → NativeMinus q) (t t' : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U)
    (hs' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s' q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) U)
    (ht' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t' q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q ⊗ₜ[ℂ] t q) (s' q ⊗ₜ[ℂ] t' q)) p v =
      (inner ℂ (S4NativeSpinCovariantDerivative.spinConnectionMinus s p v : H4) (s' p : H4) +
        inner ℂ (s p : H4) (S4NativeSpinCovariantDerivative.spinConnectionMinus s' p v : H4)) *
          inner ℂ (t p) (t' p) +
      inner ℂ (s p : H4) (s' p : H4) *
        (inner ℂ (A t p v) (t' p) + inner ℂ (t p) (A t' p v)) := by
  have hsp := ((hs p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hs'p := ((hs' p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hn := minus_native_inner_mdiff_at s s' p hsp hs'p
  have he := ((original_inner_local_smooth E U hU t t' ht ht' p hp).contMDiffAt
    (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hpair : (fun q => inner ℂ (s q ⊗ₜ[ℂ] t q) (s' q ⊗ₜ[ℂ] t' q)) =
      (fun q => inner ℂ (s q : H4) (s' q : H4) * inner ℂ (t q) (t' q)) := by
    funext q
    rw [TensorProduct.inner_tmul]
    rfl
  rw [hpair, real_base_complex_mul _ _ p v hn he]
  rw [S4NativeSpinHermitianCompatibility.native_spin_local_metric.2 s s' p hsp hs'p v,
    original_local_metric E A hH U hU t t' ht ht' p hp v]
  ring

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_PURE_PAIRING_DRAFT:NOT_PASS"; e.flush

/- Reused mutable 159 candidate local-frame arguments; diagnostic only until independently checked in this file. -/
private def tensorCoordinateBasis : Basis (Fin 2 × Fin 2) ℂ TensorModel :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

private theorem tensor_coordinate_basis_sum (z : TensorModel) :
    (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij z) •
      ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
       (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) = z := by
  simpa only [Basis.coord_apply, tensorCoordinateBasis, Basis.tensorProduct_apply', OrthonormalBasis.coe_toBasis] using
    (tensorCoordinateBasis.sum_repr z)

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_BASIS_DRAFT:NOT_PASS"; e.flush
private theorem plus_tensor_frame_expansion (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (z : TwistedPlus E p) :
    z = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (plusEquiv E a b p hp z)) •
      ((plusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
       (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
  let e := plusEquiv E a b p hp
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (e z)) •
       ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
        (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
      rw [tensor_coordinate_basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, e, plus_equiv_symm_tmul,
        (plusChart a).symmL_apply hp.1, (fundamentalChart E b).symmL_apply hp.2]

private theorem minus_tensor_frame_expansion (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (z : TwistedMinus E p) :
    z = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (minusEquiv E a b p hp z)) •
      ((minusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
       (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
  let e := minusEquiv E a b p hp
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (e z)) •
       ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
        (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
      rw [tensor_coordinate_basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, e, minus_equiv_symm_tmul,
        (minusChart a).symmL_apply hp.1, (fundamentalChart E b).symmL_apply hp.2]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:FRAME_EXPANSION_DRAFT:NOT_PASS"; e.flush
private theorem plus_tensor_section_frame_germ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (σ : (q : S4) → TwistedPlus E q) :
    ∀ᶠ q in 𝓝 p, σ q =
      (∑ ij : Fin 2 × Fin 2,
        tensorCoordinateBasis.coord ij ((plusPretrivialization E a b)
          (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
        ((plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
         (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) : TwistedPlus E q) := by
  filter_upwards [(plus_base_open E a b).mem_nhds hp] with q hq
  simpa only [plusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hq] using
    plus_tensor_frame_expansion E a b q hq (σ q)

private theorem minus_tensor_section_frame_germ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (σ : (q : S4) → TwistedMinus E q) :
    ∀ᶠ q in 𝓝 p, σ q =
      (∑ ij : Fin 2 × Fin 2,
        tensorCoordinateBasis.coord ij ((minusPretrivialization E a b)
          (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
        ((minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
         (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) : TwistedMinus E q) := by
  filter_upwards [(minus_base_open E a b).mem_nhds hp] with q hq
  simpa only [minusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hq] using
    minus_tensor_frame_expansion E a b q hq (σ q)



/- Reused 159 candidate coordinate and local frame-term smoothness arguments; unverified here. -/
private theorem plus_native_coordinate_smooth_at (a p : S4)
    (hp : p ∈ (plusChart a).baseSet) (σ : (q : S4) → NativePlus q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (plusChart a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := plusChart a
  have hpoint : (⟨p, σ p⟩ : TotalSpace H2 NativePlus) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

private theorem minus_native_coordinate_smooth_at (a p : S4)
    (hp : p ∈ (minusChart a).baseSet) (σ : (q : S4) → NativeMinus q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (minusChart a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := minusChart a
  have hpoint : (⟨p, σ p⟩ : TotalSpace H2 NativeMinus) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))


private theorem fundamental_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (σ : (q : S4) → E.Fiber q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hpoint : (⟨p, σ p⟩ : TotalSpace ASDSectors.SU2Model E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:FUNDAMENTAL_COORD_DRAFT:NOT_PASS"; e.flush

private theorem plus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (s : NativePlus p) (t : E.Fiber p) :
    ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((plusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [plusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hp] using
    plus_equiv_tmul E a b p hp s t

private theorem minus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (s : NativeMinus p) (t : E.Fiber p) :
    ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((minusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [minusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hp] using
    minus_equiv_tmul E a b p hp s t

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_COORD_TMUL_DRAFT:NOT_PASS"; e.flush

private theorem plus_tensor_coordinate_tmul_eventually (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q) :
    (fun q => ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) =ᶠ[𝓝 p]
    (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) := by
  filter_upwards [(plus_base_open E a b).mem_nhds hp] with q hq
  rw [plus_tensor_coordinate_tmul E a b q hq]
  rw [(plusChart a).continuousLinearMapAt_apply_of_mem ℂ hq.1 (s q),
    (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hq.2 (t q)]

private theorem minus_tensor_coordinate_tmul_eventually (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q) :
    (fun q => ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) =ᶠ[𝓝 p]
    (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) := by
  filter_upwards [(minus_base_open E a b).mem_nhds hp] with q hq
  rw [minus_tensor_coordinate_tmul E a b q hq]
  rw [(minusChart a).continuousLinearMapAt_apply_of_mem ℂ hq.1 (s q),
    (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hq.2 (t q)]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_COORD_GERM_DRAFT:NOT_PASS"; e.flush


set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem plus_tensor_section_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) p) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q)) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hf := plus_native_coordinate_smooth_at a p hp.1 s hs
  have hg := fundamental_coordinate_smooth_at E b p hp.2 t ht
  let B := (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p := by
    simpa [B] using ((B.contDiff.contMDiff.contMDiffAt.comp p hf).clm_apply hg)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [plus_tensor_coordinate_tmul_eventually E a b p hp s t] with q hq
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using hq

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem minus_tensor_section_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) p) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q)) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hf := minus_native_coordinate_smooth_at a p hp.1 s hs
  have hg := fundamental_coordinate_smooth_at E b p hp.2 t ht
  let B := (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p := by
    simpa [B] using ((B.contDiff.contMDiff.contMDiffAt.comp p hf).clm_apply hg)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [minus_tensor_coordinate_tmul_eventually E a b p hp s t] with q hq
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using hq


private theorem plus_chart_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (a b p : S4), p ∈ plusBase E a b →
      ∀ (σ : (q : S4) → TwistedPlus E q),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp σ hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  have h := (e.contMDiffAt_section_iff hp').mp hσ
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using h

private theorem minus_chart_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (a b p : S4), p ∈ minusBase E a b →
      ∀ (σ : (q : S4) → TwistedMinus E q),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp σ hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  have h := (e.contMDiffAt_section_iff hp').mp hσ
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using h


private theorem fundamental_frame_column_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q
          ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]
/-- Differentiate a finite sum of locally differentiable complex functions on real S4. -/
private theorem mvfderiv_complex_finset_sum {ι : Type*} (t : Finset ι)
    (f : ι → S4 → ℂ) (p : S4) (v : TangentSpace (𝓡 4) p)
    (hf : ∀ i ∈ t, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (f i) p) :
    mvfderiv (𝓡 4) (fun q => ∑ i ∈ t, f i q) p v =
      ∑ i ∈ t, mvfderiv (𝓡 4) (f i) p v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert i t hi ih =>
    have hfi : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (f i) p := hf i (Finset.mem_insert_self i t)
    have hft : ∀ j ∈ t, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (f j) p :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => ∑ j ∈ t, f j q) p := by
      have heq : (∑ j ∈ t, f j) = (fun q => ∑ j ∈ t, f j q) := by
        funext q
        simp
      rw [← heq]
      exact MDifferentiableAt.sum hft
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_fun_add hfi hsum]
    simp only [ContinuousLinearMap.add_apply]
    rw [ih hft]

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:SCALAR_FINITE_SUM_DRAFT:NOT_PASS"; e.flush

/-- The two metric terms distribute over both finite frame sums. -/
private theorem finite_pairing_metric_algebra {ι κ V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s : Finset ι) (t : Finset κ) (a da : ι → V) (b db : κ → V) :
    inner ℂ (∑ i ∈ s, da i) (∑ j ∈ t, b j) +
      inner ℂ (∑ i ∈ s, a i) (∑ j ∈ t, db j) =
      ∑ i ∈ s, ∑ j ∈ t, (inner ℂ (da i) (b j) + inner ℂ (a i) (db j)) := by
  simp only [sum_inner, inner_sum, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm]

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:FINITE_PAIRING_ALGEBRA_DRAFT:NOT_PASS"; e.flush

/- Finite sums for an arbitrary actual tensor-bundle covariant derivative. -/
private theorem plus_connection_sum (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (D : CovariantDerivative (𝓡 4) TensorModel (TwistedPlus E)) (g : (Fin 2 × Fin 2) → (q : S4) → TwistedPlus E q) (p : S4),
      (∀ i, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p) →
      ∀ t : Finset (Fin 2 × Fin 2),
        D (∑ i ∈ t, g i) p =
          ∑ i ∈ t, D (g i) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D g p hg t
  classical
  induction t using Finset.induction_on with
  | empty => simp [(D).isCovariantDerivativeOnUniv.zero]
  | @insert i t hi ih =>
    have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ j ∈ t, g j) q)) p := by
      simpa only [Finset.sum_apply] using
        (MDifferentiableAt.sum_section (s := t) (fun j hj => hg j))
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (D).isCovariantDerivativeOnUniv.add (hg i) ht, ih]

private theorem minus_connection_sum (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (D : CovariantDerivative (𝓡 4) TensorModel (TwistedMinus E)) (g : (Fin 2 × Fin 2) → (q : S4) → TwistedMinus E q) (p : S4),
      (∀ i, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p) →
      ∀ t : Finset (Fin 2 × Fin 2),
        D (∑ i ∈ t, g i) p =
          ∑ i ∈ t, D (g i) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D g p hg t
  classical
  induction t using Finset.induction_on with
  | empty => simp [(D).isCovariantDerivativeOnUniv.zero]
  | @insert i t hi ih =>
    have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ j ∈ t, g j) q)) p := by
      simpa only [Finset.sum_apply] using
        (MDifferentiableAt.sum_section (s := t) (fun j hj => hg j))
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (D).isCovariantDerivativeOnUniv.add (hg i) ht, ih]



/- Mutable 159 candidate: absorb coefficients into native frame sections; unverified here. -/
private theorem nativePlus_complex_smul_section_at (f : S4 → ℂ)
    (σ : (q : S4) → NativePlus q) (q : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace H2 NativePlus)) q) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, f x • σ x⟩ : TotalSpace H2 NativePlus)) q := by
  rw [Bundle.contMDiffAt_section] at hσ ⊢
  let e := trivializationAt H2 NativePlus q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt H2 NativePlus q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun x => f x • (e ⟨x, σ x⟩).2) q := by
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := H2)).contMDiff.contMDiffAt.comp q
      (hf.prodMk_space hσ)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact ((e.linear ℂ hx).2 (f x) (σ x))

private theorem nativeMinus_complex_smul_section_at (f : S4 → ℂ)
    (σ : (q : S4) → NativeMinus q) (q : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace H2 NativeMinus)) q) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, f x • σ x⟩ : TotalSpace H2 NativeMinus)) q := by
  rw [Bundle.contMDiffAt_section] at hσ ⊢
  let e := trivializationAt H2 NativeMinus q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt H2 NativeMinus q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun x => f x • (e ⟨x, σ x⟩).2) q := by
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := H2)).contMDiff.contMDiffAt.comp q
      (hf.prodMk_space hσ)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact ((e.linear ℂ hx).2 (f x) (σ x))

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_SECTION_DRAFT:NOT_PASS"; e.flush


/- The actual chart coefficient is absorbed into the native frame factor. -/
private theorem plus_absorbed_frame_local_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (a b : S4) (U : Set S4), IsOpen U → U ⊆ plusBase E a b →
    ∀ (σ : (q : S4) → TwistedPlus E q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
      ∀ ij : Fin 2 × Fin 2,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
        (fun q => Bundle.TotalSpace.mk' H2 q
          (tensorCoordinateBasis.coord ij ((plusPretrivialization E a b)
            (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
            (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1))) U ∧
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q
          ((fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2))) U := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b U hU hsub σ hσ ij
  constructor
  · intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    have hpbase := hsub hp
    let coord : S4 → TensorModel := fun q => ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
    let c : S4 → ℂ := fun q => tensorCoordinateBasis.coord ij (coord q)
    let sf : (q : S4) → NativePlus q := fun q =>
      (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)
    have hcoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ coord p :=
      plus_chart_coordinate_smooth_at E a b p hpbase σ
        ((hσ p hp).contMDiffAt (hU.mem_nhds hp))
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ c p := by
      exact (((tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp p hcoord
    have hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
        (fun q => Bundle.TotalSpace.mk' H2 q (sf q)) p :=
      (plus_frame_column_smooth a ij.1 p hpbase.1).contMDiffAt
        ((plusChart a).open_baseSet.mem_nhds hpbase.1)
    exact nativePlus_complex_smul_section_at c sf p hc hs
  · exact (fundamental_frame_column_smooth E b ij.2).mono (fun _ hp => (hsub hp).2)

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_ABSORBED_FRAME_DRAFT:NOT_PASS"; e.flush

/- The actual chart coefficient is absorbed into the native frame factor. -/
private theorem minus_absorbed_frame_local_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (a b : S4) (U : Set S4), IsOpen U → U ⊆ minusBase E a b →
    ∀ (σ : (q : S4) → TwistedMinus E q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
      ∀ ij : Fin 2 × Fin 2,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
        (fun q => Bundle.TotalSpace.mk' H2 q
          (tensorCoordinateBasis.coord ij ((minusPretrivialization E a b)
            (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
            (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1))) U ∧
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q
          ((fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2))) U := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b U hU hsub σ hσ ij
  constructor
  · intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    have hpbase := hsub hp
    let coord : S4 → TensorModel := fun q => ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
    let c : S4 → ℂ := fun q => tensorCoordinateBasis.coord ij (coord q)
    let sf : (q : S4) → NativeMinus q := fun q =>
      (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)
    have hcoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ coord p :=
      minus_chart_coordinate_smooth_at E a b p hpbase σ
        ((hσ p hp).contMDiffAt (hU.mem_nhds hp))
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ c p := by
      exact (((tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp p hcoord
    have hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
        (fun q => Bundle.TotalSpace.mk' H2 q (sf q)) p :=
      (minus_frame_column_smooth a ij.1 p hpbase.1).contMDiffAt
        ((minusChart a).open_baseSet.mem_nhds hpbase.1)
    exact nativeMinus_complex_smul_section_at c sf p hc hs
  · exact (fundamental_frame_column_smooth E b ij.2).mono (fun _ hp => (hsub hp).2)

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_ABSORBED_FRAME_DRAFT:NOT_PASS"; e.flush

/- Every pairing of actual coefficient-absorbed local frame terms is differentiable. -/
private theorem plus_absorbed_pair_mdiff (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (a b : S4) (U : Set S4) (hU : IsOpen U) (hsub : U ⊆ plusBase E a b)
    (σ τ : (q : S4) → TwistedPlus E q),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) U →
    ∀ (i j : Fin 2 × Fin 2) (p : S4), p ∈ U →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => inner ℂ
      ((tensorCoordinateBasis.coord i ((plusPretrivialization E a b)
        (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
          (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i.1)) ⊗ₜ[ℂ]
          (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i.2))
      ((tensorCoordinateBasis.coord j ((plusPretrivialization E a b)
        (Bundle.TotalSpace.mk' TensorModel q (τ q))).2 •
          (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j.1)) ⊗ₜ[ℂ]
          (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j.2))) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b U hU hsub σ τ hσ hτ i j p hp
  let ns (ρ : (q : S4) → TwistedPlus E q) (k : Fin 2 × Fin 2) (q : S4) : NativePlus q :=
    tensorCoordinateBasis.coord k ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (ρ q))).2 •
      (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) k.1)
  let ef (k : Fin 2 × Fin 2) (q : S4) : E.Fiber q :=
    (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) k.2)
  have hs := (plus_absorbed_frame_local_smooth E a b U hU hsub σ hσ i).1
  have ht := (plus_absorbed_frame_local_smooth E a b U hU hsub τ hτ j).1
  have hefi := (plus_absorbed_frame_local_smooth E a b U hU hsub σ hσ i).2
  have hefj := (plus_absorbed_frame_local_smooth E a b U hU hsub σ hσ j).2
  have hn := plus_native_inner_mdiff_at (ns σ i) (ns τ j) p
    (((hs p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((ht p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have he := ((original_inner_local_smooth E U hU (ef i) (ef j) hefi hefj p hp).contMDiffAt
    (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have heq : (fun q => inner ℂ (ns σ i q ⊗ₜ[ℂ] ef i q) (ns τ j q ⊗ₜ[ℂ] ef j q)) =
      (fun q => inner ℂ (ns σ i q : H4) (ns τ j q : H4) * inner ℂ (ef i q) (ef j q)) := by
    funext q
    rw [TensorProduct.inner_tmul]
    rfl
  change MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ)
    (fun q => inner ℂ (ns σ i q ⊗ₜ[ℂ] ef i q) (ns τ j q ⊗ₜ[ℂ] ef j q)) p
  rw [heq]
  exact hn.mul he

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_ABSORBED_PAIR_MDIFF_DRAFT:NOT_PASS"; e.flush

/- Every pairing of actual coefficient-absorbed local frame terms is differentiable. -/
private theorem minus_absorbed_pair_mdiff (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (a b : S4) (U : Set S4) (hU : IsOpen U) (hsub : U ⊆ minusBase E a b)
    (σ τ : (q : S4) → TwistedMinus E q),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) U →
    ∀ (i j : Fin 2 × Fin 2) (p : S4), p ∈ U →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => inner ℂ
      ((tensorCoordinateBasis.coord i ((minusPretrivialization E a b)
        (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
          (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i.1)) ⊗ₜ[ℂ]
          (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i.2))
      ((tensorCoordinateBasis.coord j ((minusPretrivialization E a b)
        (Bundle.TotalSpace.mk' TensorModel q (τ q))).2 •
          (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j.1)) ⊗ₜ[ℂ]
          (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j.2))) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b U hU hsub σ τ hσ hτ i j p hp
  let ns (ρ : (q : S4) → TwistedMinus E q) (k : Fin 2 × Fin 2) (q : S4) : NativeMinus q :=
    tensorCoordinateBasis.coord k ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (ρ q))).2 •
      (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) k.1)
  let ef (k : Fin 2 × Fin 2) (q : S4) : E.Fiber q :=
    (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) k.2)
  have hs := (minus_absorbed_frame_local_smooth E a b U hU hsub σ hσ i).1
  have ht := (minus_absorbed_frame_local_smooth E a b U hU hsub τ hτ j).1
  have hefi := (minus_absorbed_frame_local_smooth E a b U hU hsub σ hσ i).2
  have hefj := (minus_absorbed_frame_local_smooth E a b U hU hsub σ hσ j).2
  have hn := minus_native_inner_mdiff_at (ns σ i) (ns τ j) p
    (((hs p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((ht p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have he := ((original_inner_local_smooth E U hU (ef i) (ef j) hefi hefj p hp).contMDiffAt
    (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have heq : (fun q => inner ℂ (ns σ i q ⊗ₜ[ℂ] ef i q) (ns τ j q ⊗ₜ[ℂ] ef j q)) =
      (fun q => inner ℂ (ns σ i q : H4) (ns τ j q : H4) * inner ℂ (ef i q) (ef j q)) := by
    funext q
    rw [TensorProduct.inner_tmul]
    rfl
  change MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ)
    (fun q => inner ℂ (ns σ i q ⊗ₜ[ℂ] ef i q) (ns τ j q ⊗ₜ[ℂ] ef j q)) p
  rw [heq]
  exact hn.mul he

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_ABSORBED_PAIR_MDIFF_DRAFT:NOT_PASS"; e.flush

/- Actual tensor inner compatibility from the two concrete decomposable values. -/
private theorem plus_pure_metric_from_values (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (D : CovariantDerivative (𝓡 4) TensorModel (TwistedPlus E)) (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (U : Set S4) (hU : IsOpen U)
    (s s' : (q : S4) → NativePlus q) (t t' : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U)
    (hs' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s' q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) U)
    (ht' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t' q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p),
    D (fun q => s q ⊗ₜ[ℂ] t q) p v =
      (S4NativeSpinCovariantDerivative.spinConnectionPlus s p v) ⊗ₜ[ℂ] t p + s p ⊗ₜ[ℂ] A t p v →
    D (fun q => s' q ⊗ₜ[ℂ] t' q) p v =
      (S4NativeSpinCovariantDerivative.spinConnectionPlus s' p v) ⊗ₜ[ℂ] t' p + s' p ⊗ₜ[ℂ] A t' p v →
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q ⊗ₜ[ℂ] t q) (s' q ⊗ₜ[ℂ] t' q)) p v =
      inner ℂ (D (fun q => s q ⊗ₜ[ℂ] t q) p v) (s' p ⊗ₜ[ℂ] t' p) +
      inner ℂ (s p ⊗ₜ[ℂ] t p) (D (fun q => s' q ⊗ₜ[ℂ] t' q) p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D A hH U hU s s' t t' hs hs' ht ht' p hp v hleft hright
  rw [hleft, hright, tensor_inner_four_terms]
  exact plus_pure_tensor_pairing_derivative E A hH U hU s s' t t' hs hs' ht ht' p hp v

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_PURE_VALUES_METRIC_DRAFT:NOT_PASS"; e.flush

/- Actual tensor inner compatibility from the two concrete decomposable values. -/
private theorem minus_pure_metric_from_values (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (D : CovariantDerivative (𝓡 4) TensorModel (TwistedMinus E)) (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (U : Set S4) (hU : IsOpen U)
    (s s' : (q : S4) → NativeMinus q) (t t' : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U)
    (hs' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s' q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) U)
    (ht' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t' q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p),
    D (fun q => s q ⊗ₜ[ℂ] t q) p v =
      (S4NativeSpinCovariantDerivative.spinConnectionMinus s p v) ⊗ₜ[ℂ] t p + s p ⊗ₜ[ℂ] A t p v →
    D (fun q => s' q ⊗ₜ[ℂ] t' q) p v =
      (S4NativeSpinCovariantDerivative.spinConnectionMinus s' p v) ⊗ₜ[ℂ] t' p + s' p ⊗ₜ[ℂ] A t' p v →
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q ⊗ₜ[ℂ] t q) (s' q ⊗ₜ[ℂ] t' q)) p v =
      inner ℂ (D (fun q => s q ⊗ₜ[ℂ] t q) p v) (s' p ⊗ₜ[ℂ] t' p) +
      inner ℂ (s p ⊗ₜ[ℂ] t p) (D (fun q => s' q ⊗ₜ[ℂ] t' q) p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D A hH U hU s s' t t' hs hs' ht ht' p hp v hleft hright
  rw [hleft, hright, tensor_inner_four_terms]
  exact minus_pure_tensor_pairing_derivative E A hH U hU s s' t t' hs hs' ht ht' p hp v

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_PURE_VALUES_METRIC_DRAFT:NOT_PASS"; e.flush

private theorem plus_pure_tensor_connection_metric (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (U : Set S4) (hU : IsOpen U)
    (s s' : (q : S4) → NativePlus q) (t t' : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U)
    (hs' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s' q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) U)
    (ht' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t' q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q ⊗ₜ[ℂ] t q) (s' q ⊗ₜ[ℂ] t' q)) p v =
      inner ℂ (tensorConnectionPlus E A (fun q => s q ⊗ₜ[ℂ] t q) p v) (s' p ⊗ₜ[ℂ] t' p) +
      inner ℂ (s p ⊗ₜ[ℂ] t p) (tensorConnectionPlus E A (fun q => s' q ⊗ₜ[ℂ] t' q) p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro A hC hH U hU s s' t t' hs hs' ht ht' p hp v
  have hleft := tensor_connection_actual_decomposable.1 E A hC U hU s t hs ht p hp v
  have hright := tensor_connection_actual_decomposable.1 E A hC U hU s' t' hs' ht' p hp v
  exact plus_pure_metric_from_values E (tensorConnectionPlus E A) A hH U hU
    s s' t t' hs hs' ht ht' p hp v hleft hright

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_PURE_CONNECTION_METRIC_DRAFT:NOT_PASS"; e.flush

private theorem minus_pure_tensor_connection_metric (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (U : Set S4) (hU : IsOpen U)
    (s s' : (q : S4) → NativeMinus q) (t t' : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U)
    (hs' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s' q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) U)
    (ht' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (t' q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q ⊗ₜ[ℂ] t q) (s' q ⊗ₜ[ℂ] t' q)) p v =
      inner ℂ (tensorConnectionMinus E A (fun q => s q ⊗ₜ[ℂ] t q) p v) (s' p ⊗ₜ[ℂ] t' p) +
      inner ℂ (s p ⊗ₜ[ℂ] t p) (tensorConnectionMinus E A (fun q => s' q ⊗ₜ[ℂ] t' q) p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro A hC hH U hU s s' t t' hs hs' ht ht' p hp v
  have hleft := tensor_connection_actual_decomposable.2 E A hC U hU s t hs ht p hp v
  have hright := tensor_connection_actual_decomposable.2 E A hC U hU s' t' hs' ht' p hp v
  exact minus_pure_metric_from_values E (tensorConnectionMinus E A) A hH U hU
    s s' t t' hs hs' ht ht' p hp v hleft hright

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_PURE_CONNECTION_METRIC_DRAFT:NOT_PASS"; e.flush

/- Finite sums of actual metric-compatible differentiable section pairs. -/
private theorem plus_finite_sum_metric (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (D : CovariantDerivative (𝓡 4) TensorModel (TwistedPlus E)) (g h : (Fin 2 × Fin 2) → (q : S4) → TwistedPlus E q) (p : S4)
    (v : TangentSpace (𝓡 4) p),
    (∀ i, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p) →
    (∀ j, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (h j q)) p) →
    (∀ i j, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => inner ℂ (g i q) (h j q)) p) →
    (∀ i j, mvfderiv (𝓡 4) (fun q => inner ℂ (g i q) (h j q)) p v =
      inner ℂ (D (g i) p v) (h j p) +
      inner ℂ (g i p) (D (h j) p v)) →
    mvfderiv (𝓡 4) (fun q => inner ℂ ((∑ i, g i) q) ((∑ j, h j) q)) p v =
      inner ℂ (D (∑ i, g i) p v) ((∑ j, h j) p) +
      inner ℂ ((∑ i, g i) p) (D (∑ j, h j) p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D g h p v hg hh hpairs hmetric
  classical
  let F : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → S4 → ℂ :=
    fun i j q => inner ℂ (g i q) (h j q)
  have hinner : (fun q => inner ℂ ((∑ i, g i) q) ((∑ j, h j) q)) =
      (fun q => ∑ i, ∑ j, F i j q) := by
    funext q
    simp only [F, Finset.sum_apply]
    rw [sum_inner (𝕜 := ℂ) Finset.univ (fun i => g i q) (∑ j, h j q)]
    apply Finset.sum_congr rfl
    intro i hi
    exact inner_sum (𝕜 := ℂ) Finset.univ (fun j => h j q) (g i q)
  have hrow : ∀ i, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => ∑ j, F i j q) p := by
    intro i
    have heq : (∑ j, F i j) = (fun q => ∑ j, F i j q) := by
      funext q
      simp
    rw [← heq]
    exact MDifferentiableAt.sum (fun j _ => hpairs i j)
  have hderiv : mvfderiv (𝓡 4) (fun q => ∑ i, ∑ j, F i j q) p v =
      ∑ i, ∑ j, mvfderiv (𝓡 4) (F i j) p v := by
    rw [mvfderiv_complex_finset_sum Finset.univ (fun i q => ∑ j, F i j q) p v
      (fun i _ => hrow i)]
    apply Finset.sum_congr rfl
    intro i hi
    exact mvfderiv_complex_finset_sum Finset.univ (F i) p v (fun j _ => hpairs i j)
  have hgD : D (∑ i, g i) p v =
      ∑ i, D (g i) p v := by
    have he := congrArg (fun L => L v) (plus_connection_sum E D g p hg Finset.univ)
    simpa only [Finset.sum_apply, ContinuousLinearMap.sum_apply] using he
  have hhD : D (∑ j, h j) p v =
      ∑ j, D (h j) p v := by
    have he := congrArg (fun L => L v) (plus_connection_sum E D h p hh Finset.univ)
    simpa only [Finset.sum_apply, ContinuousLinearMap.sum_apply] using he
  rw [hinner, hderiv]
  simp_rw [show ∀ i j, mvfderiv (𝓡 4) (F i j) p v =
    inner ℂ (D (g i) p v) (h j p) +
      inner ℂ (g i p) (D (h j) p v) from hmetric]
  rw [hgD, hhD]
  simpa only [Finset.sum_apply] using
    (finite_pairing_metric_algebra Finset.univ Finset.univ
      (fun i => g i p) (fun i => D (g i) p v)
      (fun j => h j p) (fun j => D (h j) p v)).symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_FINITE_METRIC_DRAFT:NOT_PASS"; e.flush

/- Finite sums of actual metric-compatible differentiable section pairs. -/
private theorem minus_finite_sum_metric (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (D : CovariantDerivative (𝓡 4) TensorModel (TwistedMinus E)) (g h : (Fin 2 × Fin 2) → (q : S4) → TwistedMinus E q) (p : S4)
    (v : TangentSpace (𝓡 4) p),
    (∀ i, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p) →
    (∀ j, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (h j q)) p) →
    (∀ i j, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => inner ℂ (g i q) (h j q)) p) →
    (∀ i j, mvfderiv (𝓡 4) (fun q => inner ℂ (g i q) (h j q)) p v =
      inner ℂ (D (g i) p v) (h j p) +
      inner ℂ (g i p) (D (h j) p v)) →
    mvfderiv (𝓡 4) (fun q => inner ℂ ((∑ i, g i) q) ((∑ j, h j) q)) p v =
      inner ℂ (D (∑ i, g i) p v) ((∑ j, h j) p) +
      inner ℂ ((∑ i, g i) p) (D (∑ j, h j) p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D g h p v hg hh hpairs hmetric
  classical
  let F : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → S4 → ℂ :=
    fun i j q => inner ℂ (g i q) (h j q)
  have hinner : (fun q => inner ℂ ((∑ i, g i) q) ((∑ j, h j) q)) =
      (fun q => ∑ i, ∑ j, F i j q) := by
    funext q
    simp only [F, Finset.sum_apply]
    rw [sum_inner (𝕜 := ℂ) Finset.univ (fun i => g i q) (∑ j, h j q)]
    apply Finset.sum_congr rfl
    intro i hi
    exact inner_sum (𝕜 := ℂ) Finset.univ (fun j => h j q) (g i q)
  have hrow : ∀ i, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => ∑ j, F i j q) p := by
    intro i
    have heq : (∑ j, F i j) = (fun q => ∑ j, F i j q) := by
      funext q
      simp
    rw [← heq]
    exact MDifferentiableAt.sum (fun j _ => hpairs i j)
  have hderiv : mvfderiv (𝓡 4) (fun q => ∑ i, ∑ j, F i j q) p v =
      ∑ i, ∑ j, mvfderiv (𝓡 4) (F i j) p v := by
    rw [mvfderiv_complex_finset_sum Finset.univ (fun i q => ∑ j, F i j q) p v
      (fun i _ => hrow i)]
    apply Finset.sum_congr rfl
    intro i hi
    exact mvfderiv_complex_finset_sum Finset.univ (F i) p v (fun j _ => hpairs i j)
  have hgD : D (∑ i, g i) p v =
      ∑ i, D (g i) p v := by
    have he := congrArg (fun L => L v) (minus_connection_sum E D g p hg Finset.univ)
    simpa only [Finset.sum_apply, ContinuousLinearMap.sum_apply] using he
  have hhD : D (∑ j, h j) p v =
      ∑ j, D (h j) p v := by
    have he := congrArg (fun L => L v) (minus_connection_sum E D h p hh Finset.univ)
    simpa only [Finset.sum_apply, ContinuousLinearMap.sum_apply] using he
  rw [hinner, hderiv]
  simp_rw [show ∀ i j, mvfderiv (𝓡 4) (F i j) p v =
    inner ℂ (D (g i) p v) (h j p) +
      inner ℂ (g i p) (D (h j) p v) from hmetric]
  rw [hgD, hhD]
  simpa only [Finset.sum_apply] using
    (finite_pairing_metric_algebra Finset.univ Finset.univ
      (fun i => g i p) (fun i => D (g i) p v)
      (fun j => h j p) (fun j => D (h j) p v)).symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_FINITE_METRIC_DRAFT:NOT_PASS"; e.flush

/- Local actual metric compatibility assembled through the fixed tensor frame. -/
/- Transfer a finite metric identity through the actual covariant-derivative germ law. -/
private theorem plus_metric_germ_transfer (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (D : CovariantDerivative (𝓡 4) TensorModel (TwistedPlus E))
    (σ τ : (q : S4) → TwistedPlus E q)
    (g h : (Fin 2 × Fin 2) → (q : S4) → TwistedPlus E q) (p : S4)
    (v : TangentSpace (𝓡 4) p),
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) p →
    (∀ i, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p) →
    (∀ j, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (h j q)) p) →
    (∀ i j, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => inner ℂ (g i q) (h j q)) p) →
    (∀ i j, mvfderiv (𝓡 4) (fun q => inner ℂ (g i q) (h j q)) p v =
      inner ℂ (D (g i) p v) (h j p) + inner ℂ (g i p) (D (h j) p v)) →
    (∀ᶠ q in 𝓝 p, σ q = (∑ i, g i) q) → (∀ᶠ q in 𝓝 p, τ q = (∑ j, h j) q) →
    mvfderiv (𝓡 4) (fun q => inner ℂ (σ q) (τ q)) p v =
      inner ℂ (D σ p v) (τ p) + inner ℂ (σ p) (D τ p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D σ τ g h p v hσp hτp hg hh hpairs hmetric hgerm hherm
  have hgsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ i, g i) q)) p := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun i _ => hg i))
  have hhsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ j, h j) q)) p := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun j _ => hh j))
  have hDg := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσp hgsum Filter.univ_mem hgerm
  have hDh := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hτp hhsum Filter.univ_mem hherm
  have hinner : (fun q => inner ℂ (σ q) (τ q)) =ᶠ[𝓝 p]
      (fun q => inner ℂ ((∑ i, g i) q) ((∑ j, h j) q)) := by
    filter_upwards [hgerm, hherm] with q hqσ hqτ
    rw [hqσ, hqτ]
  have hder : mvfderiv (𝓡 4) (fun q => inner ℂ (σ q) (τ q)) p =
      mvfderiv (𝓡 4) (fun q => inner ℂ ((∑ i, g i) q) ((∑ j, h j) q)) p := by
    unfold mvfderiv
    rw [hinner.mfderiv_eq]
    rw [hgerm.self_of_nhds, hherm.self_of_nhds]
    ext w
    rfl
  have hf := plus_finite_sum_metric E D g h p v hg hh hpairs hmetric
  rw [← hder, ← hDg, ← hDh, ← hgerm.self_of_nhds, ← hherm.self_of_nhds] at hf
  exact hf

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_METRIC_GERM_DRAFT:NOT_PASS"; e.flush

/- Transfer a finite metric identity through the actual covariant-derivative germ law. -/
private theorem minus_metric_germ_transfer (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (D : CovariantDerivative (𝓡 4) TensorModel (TwistedMinus E))
    (σ τ : (q : S4) → TwistedMinus E q)
    (g h : (Fin 2 × Fin 2) → (q : S4) → TwistedMinus E q) (p : S4)
    (v : TangentSpace (𝓡 4) p),
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) p →
    (∀ i, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p) →
    (∀ j, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (h j q)) p) →
    (∀ i j, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => inner ℂ (g i q) (h j q)) p) →
    (∀ i j, mvfderiv (𝓡 4) (fun q => inner ℂ (g i q) (h j q)) p v =
      inner ℂ (D (g i) p v) (h j p) + inner ℂ (g i p) (D (h j) p v)) →
    (∀ᶠ q in 𝓝 p, σ q = (∑ i, g i) q) → (∀ᶠ q in 𝓝 p, τ q = (∑ j, h j) q) →
    mvfderiv (𝓡 4) (fun q => inner ℂ (σ q) (τ q)) p v =
      inner ℂ (D σ p v) (τ p) + inner ℂ (σ p) (D τ p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D σ τ g h p v hσp hτp hg hh hpairs hmetric hgerm hherm
  have hgsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ i, g i) q)) p := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun i _ => hg i))
  have hhsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ j, h j) q)) p := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun j _ => hh j))
  have hDg := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσp hgsum Filter.univ_mem hgerm
  have hDh := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hτp hhsum Filter.univ_mem hherm
  have hinner : (fun q => inner ℂ (σ q) (τ q)) =ᶠ[𝓝 p]
      (fun q => inner ℂ ((∑ i, g i) q) ((∑ j, h j) q)) := by
    filter_upwards [hgerm, hherm] with q hqσ hqτ
    rw [hqσ, hqτ]
  have hder : mvfderiv (𝓡 4) (fun q => inner ℂ (σ q) (τ q)) p =
      mvfderiv (𝓡 4) (fun q => inner ℂ ((∑ i, g i) q) ((∑ j, h j) q)) p := by
    unfold mvfderiv
    rw [hinner.mfderiv_eq]
    rw [hgerm.self_of_nhds, hherm.self_of_nhds]
    ext w
    rfl
  have hf := minus_finite_sum_metric E D g h p v hg hh hpairs hmetric
  rw [← hder, ← hDg, ← hDh, ← hgerm.self_of_nhds, ← hherm.self_of_nhds] at hf
  exact hf

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_METRIC_GERM_DRAFT:NOT_PASS"; e.flush

private theorem plus_metric_on_fixed_frame_core (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀     (D : CovariantDerivative (𝓡 4) TensorModel (TwistedPlus E))
    (hP : ∀ (V : Set S4), IsOpen V →
      ∀ (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞ (fun q => Bundle.TotalSpace.mk' H2 q (s q)) V →
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) V →
      ∀ (p : S4), p ∈ V → ∀ (v : TangentSpace (𝓡 4) p),
      D (fun q => s q ⊗ₜ[ℂ] t q) p v =
        (S4NativeSpinCovariantDerivative.spinConnectionPlus s p v) ⊗ₜ[ℂ] t p + s p ⊗ₜ[ℂ] A t p v)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (a b : S4) (U : Set S4) (hU : IsOpen U) (hsub : U ⊆ plusBase E a b)
    (σ τ : (q : S4) → TwistedPlus E q),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) U →
    ∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (σ q) (τ q)) p v =
      inner ℂ (D σ p v) (τ p) +
      inner ℂ (σ p) (D τ p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D hP hH a b U hU hsub σ τ hσ hτ p hp v
  classical
  let coeff (ρ : (q : S4) → TwistedPlus E q) (i : Fin 2 × Fin 2) (q : S4) : ℂ :=
    tensorCoordinateBasis.coord i ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (ρ q))).2
  let ns (ρ : (q : S4) → TwistedPlus E q) (i : Fin 2 × Fin 2) (q : S4) : NativePlus q :=
    coeff ρ i q • (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i.1)
  let ef (i : Fin 2 × Fin 2) (q : S4) : E.Fiber q :=
    (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i.2)
  let g (i : Fin 2 × Fin 2) (q : S4) : TwistedPlus E q := ns σ i q ⊗ₜ[ℂ] ef i q
  let h (i : Fin 2 × Fin 2) (q : S4) : TwistedPlus E q := ns τ i q ⊗ₜ[ℂ] ef i q
  have hs (i) := (plus_absorbed_frame_local_smooth E a b U hU hsub σ hσ i).1
  have ht (i) := (plus_absorbed_frame_local_smooth E a b U hU hsub τ hτ i).1
  have hef (i) := (plus_absorbed_frame_local_smooth E a b U hU hsub σ hσ i).2
  have hg (i) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p := by
    apply (plus_tensor_section_smooth_at E a b p (hsub hp) (ns σ i) (ef i) ?_ ?_).mdifferentiableAt (by simp)
    · exact (hs i p hp).contMDiffAt (hU.mem_nhds hp)
    · exact (hef i p hp).contMDiffAt (hU.mem_nhds hp)
  have hh (i) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (h i q)) p := by
    apply (plus_tensor_section_smooth_at E a b p (hsub hp) (ns τ i) (ef i) ?_ ?_).mdifferentiableAt (by simp)
    · exact (ht i p hp).contMDiffAt (hU.mem_nhds hp)
    · exact (hef i p hp).contMDiffAt (hU.mem_nhds hp)
  have hpairs (i j) : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => inner ℂ (g i q) (h j q)) p := by
    exact plus_absorbed_pair_mdiff E a b U hU hsub σ τ hσ hτ i j p hp
  have hmetric (i j) := plus_pure_metric_from_values E D A hH U hU
    (ns σ i) (ns τ j) (ef i) (ef j) (hs i) (ht j) (hef i) (hef j) p hp v
    (hP U hU (ns σ i) (ef i) (hs i) (hef i) p hp v)
    (hP U hU (ns τ j) (ef j) (ht j) (hef j) p hp v)
  have hgerm : ∀ᶠ q in 𝓝 p, σ q = (∑ i, g i) q := by
    filter_upwards [plus_tensor_section_frame_germ E a b p (hsub hp) σ] with q hq
    simpa [g, ns, ef, coeff, TensorProduct.smul_tmul'] using hq
  have hherm : ∀ᶠ q in 𝓝 p, τ q = (∑ j, h j) q := by
    filter_upwards [plus_tensor_section_frame_germ E a b p (hsub hp) τ] with q hq
    simpa [h, ns, ef, coeff, TensorProduct.smul_tmul'] using hq
  have hσp := ((hσ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hτp := ((hτ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  exact plus_metric_germ_transfer E (D) σ τ g h p v
    hσp hτp hg hh hpairs hmetric hgerm hherm


theorem plus_metric_on_fixed_frame (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀     (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (a b : S4) (U : Set S4) (hU : IsOpen U) (hsub : U ⊆ plusBase E a b)
    (σ τ : (q : S4) → TwistedPlus E q),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) U →
    ∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (σ q) (τ q)) p v =
      inner ℂ (tensorConnectionPlus E A σ p v) (τ p) +
      inner ℂ (σ p) (tensorConnectionPlus E A τ p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hC hH a b U hU hsub σ τ hσ hτ p hp v
  exact plus_metric_on_fixed_frame_core E A (tensorConnectionPlus E A)
    (tensor_connection_actual_decomposable.1 E A hC) hH a b U hU hsub σ τ hσ hτ p hp v

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_FIXED_FRAME_METRIC_DRAFT:NOT_PASS"; e.flush

/- Local actual metric compatibility assembled through the fixed tensor frame. -/
private theorem minus_metric_on_fixed_frame_core (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀     (D : CovariantDerivative (𝓡 4) TensorModel (TwistedMinus E))
    (hP : ∀ (V : Set S4), IsOpen V →
      ∀ (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞ (fun q => Bundle.TotalSpace.mk' H2 q (s q)) V →
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) V →
      ∀ (p : S4), p ∈ V → ∀ (v : TangentSpace (𝓡 4) p),
      D (fun q => s q ⊗ₜ[ℂ] t q) p v =
        (S4NativeSpinCovariantDerivative.spinConnectionMinus s p v) ⊗ₜ[ℂ] t p + s p ⊗ₜ[ℂ] A t p v)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (a b : S4) (U : Set S4) (hU : IsOpen U) (hsub : U ⊆ minusBase E a b)
    (σ τ : (q : S4) → TwistedMinus E q),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) U →
    ∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (σ q) (τ q)) p v =
      inner ℂ (D σ p v) (τ p) +
      inner ℂ (σ p) (D τ p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro D hP hH a b U hU hsub σ τ hσ hτ p hp v
  classical
  let coeff (ρ : (q : S4) → TwistedMinus E q) (i : Fin 2 × Fin 2) (q : S4) : ℂ :=
    tensorCoordinateBasis.coord i ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (ρ q))).2
  let ns (ρ : (q : S4) → TwistedMinus E q) (i : Fin 2 × Fin 2) (q : S4) : NativeMinus q :=
    coeff ρ i q • (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i.1)
  let ef (i : Fin 2 × Fin 2) (q : S4) : E.Fiber q :=
    (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i.2)
  let g (i : Fin 2 × Fin 2) (q : S4) : TwistedMinus E q := ns σ i q ⊗ₜ[ℂ] ef i q
  let h (i : Fin 2 × Fin 2) (q : S4) : TwistedMinus E q := ns τ i q ⊗ₜ[ℂ] ef i q
  have hs (i) := (minus_absorbed_frame_local_smooth E a b U hU hsub σ hσ i).1
  have ht (i) := (minus_absorbed_frame_local_smooth E a b U hU hsub τ hτ i).1
  have hef (i) := (minus_absorbed_frame_local_smooth E a b U hU hsub σ hσ i).2
  have hg (i) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p := by
    apply (minus_tensor_section_smooth_at E a b p (hsub hp) (ns σ i) (ef i) ?_ ?_).mdifferentiableAt (by simp)
    · exact (hs i p hp).contMDiffAt (hU.mem_nhds hp)
    · exact (hef i p hp).contMDiffAt (hU.mem_nhds hp)
  have hh (i) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel))
      (fun q => Bundle.TotalSpace.mk' TensorModel q (h i q)) p := by
    apply (minus_tensor_section_smooth_at E a b p (hsub hp) (ns τ i) (ef i) ?_ ?_).mdifferentiableAt (by simp)
    · exact (ht i p hp).contMDiffAt (hU.mem_nhds hp)
    · exact (hef i p hp).contMDiffAt (hU.mem_nhds hp)
  have hpairs (i j) : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => inner ℂ (g i q) (h j q)) p := by
    exact minus_absorbed_pair_mdiff E a b U hU hsub σ τ hσ hτ i j p hp
  have hmetric (i j) := minus_pure_metric_from_values E D A hH U hU
    (ns σ i) (ns τ j) (ef i) (ef j) (hs i) (ht j) (hef i) (hef j) p hp v
    (hP U hU (ns σ i) (ef i) (hs i) (hef i) p hp v)
    (hP U hU (ns τ j) (ef j) (ht j) (hef j) p hp v)
  have hgerm : ∀ᶠ q in 𝓝 p, σ q = (∑ i, g i) q := by
    filter_upwards [minus_tensor_section_frame_germ E a b p (hsub hp) σ] with q hq
    simpa [g, ns, ef, coeff, TensorProduct.smul_tmul'] using hq
  have hherm : ∀ᶠ q in 𝓝 p, τ q = (∑ j, h j) q := by
    filter_upwards [minus_tensor_section_frame_germ E a b p (hsub hp) τ] with q hq
    simpa [h, ns, ef, coeff, TensorProduct.smul_tmul'] using hq
  have hσp := ((hσ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hτp := ((hτ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  exact minus_metric_germ_transfer E (D) σ τ g h p v
    hσp hτp hg hh hpairs hmetric hgerm hherm


theorem minus_metric_on_fixed_frame (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀     (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p)
    (hH : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (a b : S4) (U : Set S4) (hU : IsOpen U) (hsub : U ⊆ minusBase E a b)
    (σ τ : (q : S4) → TwistedMinus E q),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) U →
    ∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (σ q) (τ q)) p v =
      inner ℂ (tensorConnectionMinus E A σ p v) (τ p) +
      inner ℂ (σ p) (tensorConnectionMinus E A τ p v) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hC hH a b U hU hsub σ τ hσ hτ p hp v
  exact minus_metric_on_fixed_frame_core E A (tensorConnectionMinus E A)
    (tensor_connection_actual_decomposable.2 E A hC) hH a b U hU hsub σ τ hσ hτ p hp v

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_FIXED_FRAME_METRIC_DRAFT:NOT_PASS"; e.flush



theorem plusSpinGamma_full_value :
∀ (a p : S4) (v : TangentSpace (𝓡 4) p),
  plusSpinGamma a p v = (fun i j => ((plusChart a).continuousLinearMapAt ℂ p
    (S4NativeSpinCovariantDerivative.spinConnectionPlus
      (fun q : S4 => (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) i) := by
  intros
  rfl


theorem minusSpinGamma_full_value :
∀ (a p : S4) (v : TangentSpace (𝓡 4) p),
  minusSpinGamma a p v = (fun i j => ((minusChart a).continuousLinearMapAt ℂ p
    (S4NativeSpinCovariantDerivative.spinConnectionMinus
      (fun q : S4 => (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) i) := by
  intros
  rfl


theorem tensorDerivativeCoords_full_value :
∀ (f : S4 → TensorModel) (p₀ q : S4),
  tensorDerivativeCoords f p₀ q = (inTangentCoordinates (𝓡 4) 𝓘(ℝ,TensorModel) id f
    (mfderiv (𝓡 4) 𝓘(ℝ,TensorModel) f) p₀ q) := by
  intros
  rfl

end KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
