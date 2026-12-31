import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open Bundle Manifold Module Set Filter InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open ASDSectors
open scoped Manifold InnerProductSpace BigOperators ContDiff Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B225:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_90bbd64b593b_B225_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B225" then
    IO.FS.withFile "B225_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev standard (i : Fin 2) : SU2Model :=
  EuclideanSpace.basisFun (Fin 2) ℂ i

private def rawColumn (E : NativeSU2Bundle.{u} S4) (a : S4) (i : Fin 2) (p : S4) :
    E.Fiber p :=
  (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ p (standard i)

private def projectionCoefficient (E : NativeSU2Bundle.{u} S4) (a p : S4) : ℂ :=
  inner ℂ (rawColumn E a 0 p) (rawColumn E a 1 p) /
    ((‖rawColumn E a 0 p‖ ^ 2 : ℝ) : ℂ)

private def residual (E : NativeSU2Bundle.{u} S4) (a p : S4) : E.Fiber p :=
  rawColumn E a 1 p - projectionCoefficient E a p • rawColumn E a 0 p

private def modelResidual (E : NativeSU2Bundle.{u} S4) (a p : S4) : SU2Model :=
  standard 1 - projectionCoefficient E a p • standard 0

private theorem inverse_modelResidual (E : NativeSU2Bundle.{u} S4) (a p : S4) :
    (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ p (modelResidual E a p) =
      residual E a p := by
  simp only [modelResidual, residual, rawColumn, map_sub, map_smul]

def fundamentalUnitaryColumns :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (a : S4StereographicMetric.S4),
  Fin 2 → (p : S4StereographicMetric.S4) → E.Fiber p :=
  fun E a i p =>
    (![ (‖rawColumn E a 0 p‖)⁻¹ • rawColumn E a 0 p,
      (‖residual E a p‖)⁻¹ • residual E a p ] : Fin 2 → E.Fiber p) i

theorem fundamentalUnitaryColumns_value :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (a : S4StereographicMetric.S4),
  let e := S4LocalTwistedCharts.fundamentalChart E a;
  let v := fun (i : Fin 2) (p : S4StereographicMetric.S4) =>
    e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i);
  let w := fun p : S4StereographicMetric.S4 =>
    v 1 p - (inner ℂ (v 0 p) (v 1 p) / ((‖v 0 p‖ ^ 2 : ℝ) : ℂ)) • v 0 p;
  ∀ (i : Fin 2) (p : S4StereographicMetric.S4),
    fundamentalUnitaryColumns E a i p =
      (![ (‖v 0 p‖)⁻¹ • v 0 p, (‖w p‖)⁻¹ • w p ] : Fin 2 → E.Fiber p) i := by
  intro E a e v w i p
  rfl

run_cmd recordBoundary "LITERAL_DATA_END"

private theorem chart_inverse_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (z : S4 → SU2Model)
    (hz : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q (z q)))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' SU2Model x (z x)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (hz q hq).contMDiffAt (e.open_baseSet.mem_nhds hq)
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem squared_norm_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (z : S4 → SU2Model)
    (hz : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q => ‖(S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q (z q)‖ ^ 2)
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  simpa only [Function.comp_def] using
    E.normSquare_smooth.comp_contMDiffOn (chart_inverse_smooth E a z hz)

private theorem squared_norm_complex_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (z : S4 → SU2Model)
    (hz : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => ((‖(S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q (z q)‖ ^ 2 : ℝ) : ℂ))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (squared_norm_smooth E a z hz)

private theorem norm_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (z : S4 → SU2Model)
    (hz : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (hnz : ∀ p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet,
      (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ p (z p) ≠ 0) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q => ‖(S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q (z q)‖)
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hs := squared_norm_smooth E a z hz
  have hSqrt : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q => Real.sqrt (‖e.symmL ℂ q (z q)‖ ^ 2)) e.baseSet := by
    intro q hq
    have hsq : ‖e.symmL ℂ q (z q)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz q hq))
    simpa only [Function.comp_def] using (Real.contDiffAt_sqrt hsq).comp_contMDiffWithinAt
      (f := fun r => ‖e.symmL ℂ r (z r)‖ ^ 2) (x := q) (hs q hq)
  apply hSqrt.congr
  intro q _
  exact (Real.sqrt_sq (norm_nonneg (e.symmL ℂ q (z q)))).symm

run_cmd recordBoundary "INVERSE_CHART_NORM_END"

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

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ x hx := (contDiffAt_inv ℝ hx).contMDiffAt

private theorem chart_pairing_smooth (E : NativeSU2Bundle.{u} S4) (a : S4)
    (v z : SU2Model) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => inner ℂ
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q v)
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q z))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have h1 := squared_norm_complex_smooth E a (fun _ => v + z) contMDiffOn_const
  have h2 := squared_norm_complex_smooth E a (fun _ => v - z) contMDiffOn_const
  have h3 := squared_norm_complex_smooth E a (fun _ => v - Complex.I • z) contMDiffOn_const
  have h4 := squared_norm_complex_smooth E a (fun _ => v + Complex.I • z) contMDiffOn_const
  have hpol : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => (((‖e.symmL ℂ q (v + z)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ q (v - z)‖ ^ 2 : ℝ) : ℂ) +
        (((‖e.symmL ℂ q (v - Complex.I • z)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ q (v + Complex.I • z)‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4)
      e.baseSet :=
    ((h1.sub h2).add ((h3.sub h4).mul contMDiffOn_const)).div_const 4
  apply hpol.congr
  intro q _
  have h := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (e.symmL ℂ q v) (e.symmL ℂ q z)
  rw [show (RCLike.I : ℂ) = Complex.I from rfl] at h
  push_cast at h ⊢
  simpa only [e, map_add, map_sub, map_smul] using! h

run_cmd recordBoundary "ACTUAL_HERMITIAN_POLARIZATION_END"

private def rawBasis (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    Basis (Fin 2) ℂ (E.Fiber p) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map
    ((S4LocalTwistedCharts.fundamentalChart E a).linearEquivAt ℂ p hp).symm

private theorem rawBasis_coe (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    ⇑(rawBasis E a p hp) = fun i => rawColumn E a i p := by
  simp only [rawBasis, rawColumn, standard, Basis.coe_map, Function.comp_def,
    OrthonormalBasis.coe_toBasis, Bundle.Trivialization.linearEquivAt_symm_apply,
    Bundle.Trivialization.symmL_apply _ hp]

private theorem gramSchmidt_finTwo_first {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (f : Fin 2 → V) :
    gramSchmidt ℂ f 0 = f 0 := by
  change gramSchmidt ℂ f (⊥ : Fin 2) = f ⊥
  exact gramSchmidt_bot ℂ f

private theorem gramSchmidt_finTwo_second {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (f : Fin 2 → V) :
    gramSchmidt ℂ f 1 = f 1 -
      (inner ℂ (f 0) (f 1) / ((‖f 0‖ ^ 2 : ℝ) : ℂ)) • f 0 := by
  have hI : Finset.Iio (1 : Fin 2) = {0} := by
    ext i
    fin_cases i <;> decide
  have h := gramSchmidt_def'' ℂ f (1 : Fin 2)
  simp only [hI, Finset.sum_singleton, gramSchmidt_finTwo_first] at h
  rw [Complex.ofReal_pow]
  exact eq_sub_iff_add_eq.mpr h.symm

private theorem columns_gramSchmidt (E : NativeSU2Bundle.{u} S4) (a p : S4) (i : Fin 2) :
    fundamentalUnitaryColumns E a i p = gramSchmidtNormed ℂ (fun j => rawColumn E a j p) i := by
  fin_cases i
  · change ‖rawColumn E a 0 p‖⁻¹ • rawColumn E a 0 p = gramSchmidtNormed ℂ _ 0
    rw [gramSchmidtNormed, gramSchmidt_finTwo_first]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast <;> rfl
  · change ‖residual E a p‖⁻¹ • residual E a p = gramSchmidtNormed ℂ _ 1
    rw [gramSchmidtNormed, gramSchmidt_finTwo_second]
    simp only [residual, projectionCoefficient, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast <;> rfl

private theorem columns_nonzero (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    rawColumn E a 0 p ≠ 0 ∧ residual E a p ≠ 0 := by
  have hi := (rawBasis E a p hp).linearIndependent
  rw [rawBasis_coe] at hi
  refine ⟨hi.ne_zero 0, ?_⟩
  have hs := gramSchmidt_ne_zero (1 : Fin 2) hi
  simpa only [gramSchmidt_finTwo_second, residual, projectionCoefficient] using hs

private theorem columns_pointwise (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
    Orthonormal ℂ (fun i : Fin 2 => fundamentalUnitaryColumns E a i p) ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2,
      inner ℂ (fundamentalUnitaryColumns E a i p) z • fundamentalUnitaryColumns E a i p) = z := by
  let b := rawBasis E a p hp
  letI : FiniteDimensional ℂ (E.Fiber p) := Module.Finite.of_basis b
  have hd : Module.finrank ℂ (E.Fiber p) = Fintype.card (Fin 2) :=
    Module.finrank_eq_card_basis b
  have hi := b.linearIndependent
  change LinearIndependent ℂ (rawBasis E a p hp) at hi
  rw [rawBasis_coe] at hi
  let f : Fin 2 → E.Fiber p := fun i => rawColumn E a i p
  let o := gramSchmidtOrthonormalBasis hd f
  have hn : Orthonormal ℂ (gramSchmidtNormed ℂ f) := gramSchmidtNormed_orthonormal hi
  have ho : (o : Fin 2 → E.Fiber p) = fun i => fundamentalUnitaryColumns E a i p := by
    funext i
    rw [columns_gramSchmidt]
    exact gramSchmidtOrthonormalBasis_apply hd (hn.ne_zero i)
  constructor
  · rw [← ho]
    exact o.orthonormal
  · intro z
    simpa only [ho] using o.sum_repr' z

run_cmd recordBoundary "POINTWISE_ORTHONORMAL_RECONSTRUCTION_END"

private theorem projectionCoefficient_smooth (E : NativeSU2Bundle.{u} S4) (a : S4) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (projectionCoefficient E a)
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  have hden := squared_norm_complex_smooth E a (fun _ => standard 0) contMDiffOn_const
  apply (chart_pairing_smooth E a (standard 0) (standard 1)).div₀ hden
  intro p hp
  have hn : ‖rawColumn E a 0 p‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (columns_nonzero E a p hp).1)
  exact_mod_cast hn

private theorem inverse_real_smul (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (r : ℝ) (z : SU2Model) :
    (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ p (r • z) =
      r • (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ p z := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

private theorem columns_smooth (E : NativeSU2Bundle.{u} S4) (a : S4) (i : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' SU2Model p (fundamentalUnitaryColumns E a i p))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have h0 : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun _ => standard 0) e.baseSet :=
    contMDiffOn_const
  have h1 : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (modelResidual E a) e.baseSet := by
    exact contMDiffOn_const.sub ((projectionCoefficient_smooth E a).smul h0)
  have h0nz (p : S4) (hp : p ∈ e.baseSet) : e.symmL ℂ p (standard 0) ≠ 0 :=
    (columns_nonzero E a p hp).1
  have h1nz (p : S4) (hp : p ∈ e.baseSet) : e.symmL ℂ p (modelResidual E a p) ≠ 0 := by
    rw [inverse_modelResidual]
    exact (columns_nonzero E a p hp).2
  have hn0 := (norm_smooth E a _ h0 h0nz).inv₀
    (fun p hp => norm_ne_zero_iff.mpr (h0nz p hp))
  have hn1 := (norm_smooth E a _ h1 h1nz).inv₀
    (fun p hp => norm_ne_zero_iff.mpr (h1nz p hp))
  fin_cases i
  · apply (chart_inverse_smooth E a _ (hn0.smul h0)).congr
    intro p _
    congr 1
    change ‖rawColumn E a 0 p‖⁻¹ • rawColumn E a 0 p =
      e.symmL ℂ p (‖rawColumn E a 0 p‖⁻¹ • standard 0)
    simp only [inverse_real_smul, e, rawColumn]
  · apply (chart_inverse_smooth E a _ (hn1.smul h1)).congr
    intro p _
    congr 1
    change ‖residual E a p‖⁻¹ • residual E a p =
      e.symmL ℂ p (‖e.symmL ℂ p (modelResidual E a p)‖⁻¹ • modelResidual E a p)
    rw [inverse_real_smul, inverse_modelResidual]

run_cmd recordBoundary "CHART_BASE_SMOOTHNESS_END"

theorem fundamentalUnitaryColumns_spec :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (a : S4StereographicMetric.S4),
  let e := S4LocalTwistedCharts.fundamentalChart E a;
  (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun p : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model p
      (fundamentalUnitaryColumns E a i p)) e.baseSet) ∧
  (∀ (p : S4StereographicMetric.S4), p ∈ e.baseSet →
    Orthonormal ℂ (fun i : Fin 2 => fundamentalUnitaryColumns E a i p) ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2,
      inner ℂ (fundamentalUnitaryColumns E a i p) z • fundamentalUnitaryColumns E a i p) = z) := by
  intro E a e
  exact ⟨columns_smooth E a, columns_pointwise E a⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns
