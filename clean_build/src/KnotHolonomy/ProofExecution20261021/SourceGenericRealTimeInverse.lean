import KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity
import KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution
import KnotHolonomy.ProofExecution20261021.Task0606MollifierFamily
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Source-only generic real-Hilbert R3 implementation draft.
No target Hilbert aliases or actual SOURCE SA/gap suppliers are assumed constructed.
The public theorem derives all three bounds and uniqueness from exactly SA+gap.
This file is unelaborated; boundary markers are not PASS evidence.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology MeasureTheory
open scoped SchwartzMap ContDiff InnerProductSpace ENNReal

namespace KnotHolonomy.ProofExecution20261021.SourceGenericRealTimeInverse
open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606MollifierFamily

/-- Exact raw weak constant-end equation, in the original time volume model. -/
def ConstantEndEquation
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : LinearPMap (RingHom.id ℝ) H H) (sign shift : ℝ)
    (u dt spatial f : TimeL2 H) : Prop :=
  Task0606GenericRegularity.WeakTimeDerivative H u dt ∧
    (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (u t, spatial t) ∈ T.graph) ∧
    f = sign • dt + spatial + shift • u

/-- Actual bounded inverse into the value/time/spatial max-norm product.
The third estimate is for spatial+shift•value, exactly as in the original R3.
Uniqueness quantifies over all literal weak solutions, not a chosen smooth core. -/
def ConstantEndInverse
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : LinearPMap (RingHom.id ℝ) H H) (sign shift delta : ℝ) : Prop :=
  ∃ R : TimeL2 H →L[ℝ] (TimeL2 H × TimeL2 H × TimeL2 H),
    (∀ f : TimeL2 H,
      ConstantEndEquation H T sign shift (R f).1 (R f).2.1 (R f).2.2 f ∧
      ‖(R f).1‖ ≤ delta⁻¹ * ‖f‖ ∧
      ‖(R f).2.1‖ ≤ ‖f‖ ∧
      ‖(R f).2.2 + shift • (R f).1‖ ≤ ‖f‖) ∧
    ∀ u dt spatial f : TimeL2 H,
      ConstantEndEquation H T sign shift u dt spatial f → R f = (u, dt, spatial)

private theorem ConstantEndEquation_function
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ConstantEndEquation H =
      fun T sign shift u dt spatial f =>
        Task0606GenericRegularity.WeakTimeDerivative H u dt ∧
        (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (u t, spatial t) ∈ T.graph) ∧
        f = sign • dt + spatial + shift • u := rfl

private theorem ConstantEndInverse_function
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ConstantEndInverse H =
      fun T sign shift delta =>
        ∃ R : TimeL2 H →L[ℝ] (TimeL2 H × TimeL2 H × TimeL2 H),
          (∀ f : TimeL2 H,
            ConstantEndEquation H T sign shift (R f).1 (R f).2.1 (R f).2.2 f ∧
            ‖(R f).1‖ ≤ delta⁻¹ * ‖f‖ ∧
            ‖(R f).2.1‖ ≤ ‖f‖ ∧
            ‖(R f).2.2 + shift • (R f).1‖ ≤ ‖f‖) ∧
          ∀ u dt spatial f : TimeL2 H,
            ConstantEndEquation H T sign shift u dt spatial f → R f = (u, dt, spatial) := rfl

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceGenericRealTimeInverse.LAST.txt" "R3_GENERIC:DEFINITIONS_ONLY_NOT_PASS")
  Lean.logInfo "R3_GENERIC:DEFINITIONS_ONLY_NOT_PASS"

private theorem shifted_spatial_inverse :
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : LinearPMap (RingHom.id ℝ) (H) (H))
    (hAdj : T.adjoint = T) (shift delta : ℝ) (hdelta : 0 < delta)
    (hgap : ∀ u : T.domain, delta * ‖(u : H)‖ ≤ ‖T u + shift • (u : H)‖),
    ∃ (B : H →L[ℝ] H)
      (hBdom : ∀ f : H, B f ∈ T.domain),
      (∀ f : H,
        T ⟨B f, hBdom f⟩ + shift • B f = f) ∧
      (∀ u : T.domain,
        B (T u + shift • (u : H)) = (u : H)) ∧
      ‖B‖ ≤ delta⁻¹ ∧
      ∀ f g : H, ⟪B f, g⟫_ℝ = ⟪f, B g⟫_ℝ := by
  intro H _instNormedH _instInnerH _instCompleteH T hAdj shift delta hdelta hgap
  classical
  have hSA : IsSelfAdjoint T := LinearPMap.isSelfAdjoint_def.mpr hAdj
  have hDense : Dense (T.domain : Set H) := hSA.dense_domain
  have hTClosed : IsClosed (T.graph : Set (H × H)) := hSA.isClosed
  let L : H →ₗ[ℝ] H := shift • LinearMap.id
  let S : LinearPMap (RingHom.id ℝ) H H := L +ᵥ T
  have hSdomain : S.domain = T.domain := LinearPMap.vadd_domain L T
  have hSapply (u : T.domain) : S u = shift • (u : H) + T u := by
    change (L +ᵥ T) u = shift • (u : H) + T u
    rw [LinearPMap.vadd_apply]
    rfl
  let shear : (H × H) →L[ℝ] (H × H) :=
    (ContinuousLinearMap.fst ℝ H H).prod
      ((ContinuousLinearMap.snd ℝ H H) - shift • ContinuousLinearMap.fst ℝ H H)
  have hSgraph : (S.graph : Set (H × H)) =
      shear ⁻¹' (T.graph : Set (H × H)) := by
    ext p
    change (p ∈ S.graph ↔ (p.1, p.2 - shift • p.1) ∈ T.graph)
    rw [LinearPMap.mem_graph_iff S, LinearPMap.mem_graph_iff T]
    constructor
    · rintro ⟨u, hu, huS⟩
      refine ⟨u, hu, ?_⟩
      rw [← hu, ← huS, hSapply]
      exact (add_sub_cancel_left (shift • (u : H)) (T u)).symm
    · rintro ⟨u, hu, huT⟩
      refine ⟨u, hu, ?_⟩
      rw [hSapply, huT, hu]
      exact (add_sub_assoc' (shift • p.1) p.2 (shift • p.1)).trans
        (add_sub_cancel_left (shift • p.1) p.2)
  have hSClosed : IsClosed (S.graph : Set (H × H)) := by
    rw [hSgraph]
    exact hTClosed.preimage shear.continuous
  let G : ClosedSubmodule ℝ (H × H) := ⟨S.graph, hSClosed⟩
  letI : CompleteSpace G := inferInstance
  let out : G →L[ℝ] H :=
    (ContinuousLinearMap.snd ℝ H H).comp G.toSubmodule.subtypeL
  let value : G →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H H).comp G.toSubmodule.subtypeL
  have hNorm (g : G) : ‖g‖ = max ‖value g‖ ‖out g‖ := rfl
  have hGraph (g : G) : ∃ u : T.domain,
      (u : H) = value g ∧ T u + shift • (u : H) = out g := by
    obtain ⟨u, hu, huS⟩ := (LinearPMap.mem_graph_iff S).mp g.property
    refine ⟨u, hu, ?_⟩
    calc
      T u + shift • (u : H) = shift • (u : H) + T u := add_comm _ _
      _ = S u := (hSapply u).symm
      _ = out g := huS
  have hDivide (a b : ℝ) (hab : delta * a ≤ b) : a ≤ delta⁻¹ * b := by
    calc
      a = delta⁻¹ * (delta * a) := by
        rw [← mul_assoc, inv_mul_cancel₀ hdelta.ne', one_mul]
      _ ≤ delta⁻¹ * b := mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hdelta.le)
  have hValueBound (g : G) : ‖value g‖ ≤ delta⁻¹ * ‖out g‖ := by
    apply hDivide
    obtain ⟨u, hu, huS⟩ := hGraph g
    calc
      delta * ‖value g‖ = delta * ‖(u : H)‖ := by rw [← hu]
      _ ≤ ‖T u + shift • (u : H)‖ := hgap u
      _ = ‖out g‖ := by rw [huS]
  let K : _root_.NNReal := ⟨max delta⁻¹ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hGraphBound (g : G) : ‖g‖ ≤ (K : ℝ) * ‖out g‖ := by
    rw [hNorm]
    change max ‖value g‖ ‖out g‖ ≤ max delta⁻¹ 1 * ‖out g‖
    apply max_le
    · exact (hValueBound g).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_right delta⁻¹ 1) (norm_nonneg (out g))
  have hAnti : AntilipschitzWith K out :=
    AntilipschitzWith.of_le_mul_dist fun g h => by
      rw [_root_.dist_eq_norm g h, _root_.dist_eq_norm (out g) (out h)]
      simpa only [map_sub] using hGraphBound (g - h)
  have hOutClosed : IsClosed (Set.range out) := hAnti.isClosed_range out.uniformContinuous
  have hRangeClosed : IsClosed (out.range : Set H) := hOutClosed
  let M : ClosedSubmodule ℝ H := ⟨out.range, hRangeClosed⟩
  have hPerpZero (z : H)
      (hz : ∀ u : T.domain, ⟪z, T u + shift • (u : H)⟫_ℝ = 0) : z = 0 := by
    have hRep : ∀ u : T.domain, ⟪(-shift) • z, (u : H)⟫_ℝ = ⟪z, T u⟫_ℝ := by
      intro u
      have hh : ⟪z, T u⟫_ℝ + shift * ⟪z, (u : H)⟫_ℝ = 0 := by
        have hzu := hz u
        rw [_root_.inner_add_right (𝕜 := ℝ) z (T u) (shift • (u : H)),
          _root_.real_inner_smul_right z (u : H) shift] at hzu
        exact hzu
      rw [real_inner_smul_left]
      linarith
    have hzAdj : z ∈ T.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists (T := T) z ⟨(-shift) • z, hRep⟩
    have hzValue : T.adjoint ⟨z, hzAdj⟩ = (-shift) • z :=
      LinearPMap.adjoint_apply_eq (T := T) hDense ⟨z, hzAdj⟩ hRep
    have hzT : z ∈ T.domain := by simpa only [hAdj] using hzAdj
    have hTz : T ⟨z, hzT⟩ = (-shift) • z := by
      have hzGraph : (z, (-shift) • z) ∈ T.graph := by
        rw [← hAdj]
        exact (LinearPMap.mem_graph_iff T.adjoint).mpr
          ⟨⟨z, hzAdj⟩, rfl, hzValue⟩
      exact LinearPMap.mem_graph_snd_inj T
        (LinearPMap.mem_graph T ⟨z, hzT⟩) hzGraph rfl
    have hzero : delta * ‖z‖ ≤ 0 := by
      have hh := hgap ⟨z, hzT⟩
      simpa only [hTz, neg_smul, neg_add_cancel, norm_zero] using hh
    have hn : ‖z‖ = 0 := by
      apply le_antisymm ?_ (norm_nonneg z)
      simpa only [mul_zero] using hDivide ‖z‖ 0 hzero
    exact norm_eq_zero.mp hn
  have hSurj : Function.Surjective out := by
    intro f
    let p : H := M.toSubmodule.starProjection f
    let z : H := f - p
    have hz : z = 0 := by
      apply hPerpZero
      intro u
      let gu : G := ⟨((u : H), S u), LinearPMap.mem_graph S u⟩
      have huM : T u + shift • (u : H) ∈ M.toSubmodule := by
        change T u + shift • (u : H) ∈ out.range
        refine ⟨gu, ?_⟩
        change S u = T u + shift • (u : H)
        rw [hSapply]
        exact add_comm _ _
      change ⟪f - M.toSubmodule.starProjection f, T u + shift • (u : H)⟫_ℝ = 0
      exact M.toSubmodule.starProjection_inner_eq_zero f (T u + shift • (u : H)) huM
    have hp : p ∈ M.toSubmodule := M.toSubmodule.starProjection_apply_mem f
    have hfp : f = p := sub_eq_zero.mp hz
    have hf : f ∈ out.range := by rw [hfp]; exact hp
    exact hf
  have hKer : out.ker = ⊥ := LinearMap.ker_eq_bot.mpr hAnti.injective
  have hRange : out.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  let e : G ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective out hKer hRange
  let B : H →L[ℝ] H := value.comp e.symm.toContinuousLinearMap
  have hBGraph (f : H) : ∃ u : T.domain,
      (u : H) = B f ∧ T u + shift • (u : H) = f := by
    obtain ⟨u, hu, huS⟩ := hGraph (e.symm f)
    refine ⟨u, hu, ?_⟩
    exact huS.trans (ContinuousLinearEquiv.ofBijective_apply_symm_apply out hKer hRange f)
  have hBdom : ∀ f : H, B f ∈ T.domain := by
    intro f
    obtain ⟨u, hu, _⟩ := hBGraph f
    rw [← hu]
    exact u.property
  have hBright : ∀ f : H, T ⟨B f, hBdom f⟩ + shift • B f = f := by
    intro f
    obtain ⟨u, hu, huS⟩ := hBGraph f
    have hsub : (⟨B f, hBdom f⟩ : T.domain) = u := Subtype.ext hu.symm
    calc
      T ⟨B f, hBdom f⟩ + shift • B f = T u + shift • (u : H) := by rw [hsub, ← hu]
      _ = f := huS
  have hBleft : ∀ u : T.domain, B (T u + shift • (u : H)) = (u : H) := by
    intro u
    let gu : G := ⟨((u : H), S u), LinearPMap.mem_graph S u⟩
    have hgu : out gu = T u + shift • (u : H) := by
      change S u = T u + shift • (u : H)
      rw [hSapply]
      exact add_comm _ _
    change value (e.symm (T u + shift • (u : H))) = (u : H)
    rw [← hgu]
    exact congrArg value (ContinuousLinearEquiv.ofBijective_symm_apply_apply out hKer hRange gu)
  have hBpoint (f : H) : ‖B f‖ ≤ delta⁻¹ * ‖f‖ := by
    apply hDivide
    have hh := hgap ⟨B f, hBdom f⟩
    simpa only [hBright f] using hh
  have hBnorm : ‖B‖ ≤ delta⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound B (inv_nonneg.mpr hdelta.le) hBpoint
  have hFormal : T.IsFormalAdjoint T := by
    have hh : T.adjoint.IsFormalAdjoint T := LinearPMap.adjoint_isFormalAdjoint (T := T) hDense
    simpa only [hAdj] using hh
  have hBsym : ∀ f g : H, ⟪B f, g⟫_ℝ = ⟪f, B g⟫_ℝ := by
    intro f g
    have hform := hFormal ⟨B f, hBdom f⟩ ⟨B g, hBdom g⟩
    calc
      ⟪B f, g⟫_ℝ = ⟪B f, T ⟨B g, hBdom g⟩ + shift • B g⟫_ℝ := by rw [hBright g]
      _ = ⟪B f, T ⟨B g, hBdom g⟩⟫_ℝ + shift * ⟪B f, B g⟫_ℝ := by
        rw [inner_add_right, inner_smul_right]
      _ = ⟪T ⟨B f, hBdom f⟩, B g⟫_ℝ + shift * ⟪B f, B g⟫_ℝ := by rw [← hform]
      _ = ⟪T ⟨B f, hBdom f⟩ + shift • B f, B g⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left]
      _ = ⟪f, B g⟫_ℝ := by rw [hBright f]
  exact ⟨B, hBdom, hBright, hBleft, hBnorm, hBsym⟩

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceGenericRealTimeInverse.LAST.txt" "R3_GENERIC:SPATIAL_FRAGMENT_ONLY_NOT_PASS")
  Lean.logInfo "R3_GENERIC:SPATIAL_FRAGMENT_ONLY_NOT_PASS"

private theorem kernel_shear_measurePreserving :
    MeasurePreserving (fun ab : ℝ × ℝ => (ab.2 - ab.1, ab.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have hfun : (fun ab : ℝ × ℝ => (ab.2 - ab.1, ab.2)) =
      (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) ∘
        ((fun z : ℝ × ℝ => (z.1 - z.2, z.2)) ∘ Prod.swap) := by
    funext ab
    ext <;> dsimp [Function.comp_def] <;> ring
  rw [hfun]
  exact (measurePreserving_prod_add (volume : Measure ℝ) volume).comp
    ((measurePreserving_sub_prod (volume : Measure ℝ) volume).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))))

private theorem difference_kernel_integrable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (kappa : ℝ → ℝ)
    (hk : Continuous kappa) (hkc : HasCompactSupport kappa) (v w : TimeL2 H) :
    Integrable (fun st : ℝ × ℝ =>
      kappa (st.2 - st.1) * inner ℝ (v st.1) (w st.2))
      ((volume : Measure ℝ).prod volume) := by
  have hK := Task0606TimeConvolution.kernel_inner_integrable_prod kappa hk hkc v w
  have hp := kernel_shear_measurePreserving.integrable_comp_of_integrable hK
  apply hp.congr
  exact Filter.Eventually.of_forall fun st => by
    dsimp [Function.comp_def]
    rw [show st.2 - (st.2 - st.1) = st.1 by ring]

private theorem difference_kernel_correlation (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (kappa : ℝ → ℝ)
    (hk : Continuous kappa) (hkc : HasCompactSupport kappa) (v w : TimeL2 H) :
    Integrable (fun a : ℝ => kappa a *
      inner ℝ (Task0606TimeConvolution.timeTranslate a v) w) ∧
    (∫ st : ℝ × ℝ, kappa (st.2 - st.1) * inner ℝ (v st.1) (w st.2)
      ∂((volume : Measure ℝ).prod volume)) =
      ∫ a : ℝ, kappa a * inner ℝ (Task0606TimeConvolution.timeTranslate a v) w := by
  let K : ℝ × ℝ → ℝ := fun ab =>
    kappa ab.1 * inner ℝ (v (ab.2 - ab.1)) (w ab.2)
  have hK : Integrable K ((volume : Measure ℝ).prod volume) :=
    Task0606TimeConvolution.kernel_inner_integrable_prod kappa hk hkc v w
  have hpoint (a : ℝ) : (∫ b : ℝ, K (a, b)) =
      kappa a * inner ℝ (Task0606TimeConvolution.timeTranslate a v) w := by
    dsimp [K]
    rw [integral_const_mul]
    congr 1
    rw [MeasureTheory.L2.inner_def (𝕜 := ℝ)
      (Task0606TimeConvolution.timeTranslate a v) w]
    apply integral_congr_ae
    filter_upwards [Task0606TimeConvolution.timeTranslate_ae a v] with b hb
    rw [hb]
  refine ⟨hK.integral_prod_left.congr (Filter.Eventually.of_forall hpoint), ?_⟩
  let S : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun ab => (ab.2 - ab.1, ab.2)
      invFun := fun ab => (ab.2 - ab.1, ab.2)
      left_inv := by intro ab; ext <;> dsimp <;> ring
      right_inv := by intro ab; ext <;> dsimp <;> ring
      measurable_toFun := (measurable_snd.sub measurable_fst).prodMk measurable_snd
      measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_snd }
  have hS : MeasurePreserving S ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) := kernel_shear_measurePreserving
  calc
    _ = ∫ st : ℝ × ℝ, K (S st) ∂((volume : Measure ℝ).prod volume) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun st => by
        dsimp [K, S]
        rw [show st.2 - (st.2 - st.1) = st.1 by ring]
    _ = ∫ ab : ℝ × ℝ, K ab ∂((volume : Measure ℝ).prod volume) := hS.integral_comp' K
    _ = ∫ a : ℝ, ∫ b : ℝ, K (a, b) := integral_prod K hK
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hpoint)

private theorem translation_inner_adjoint (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (a : ℝ) (v g : TimeL2 H) :
    inner ℝ (Task0606TimeConvolution.timeTranslate a v) g =
      inner ℝ v (Task0606TimeConvolution.timeTranslate (-a) g) := by
  calc
    _ = ∫ t : ℝ, inner ℝ (v (t - a)) (g t) := by
      rw [MeasureTheory.L2.inner_def (𝕜 := ℝ)
        (Task0606TimeConvolution.timeTranslate a v) g]
      apply integral_congr_ae
      filter_upwards [Task0606TimeConvolution.timeTranslate_ae a v] with t ht
      rw [ht]
    _ = ∫ s : ℝ, inner ℝ (v s) (g (s + a)) := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun t : ℝ => inner ℝ (v (t - a)) (g t)) a).symm
    _ = _ := by
      rw [MeasureTheory.L2.inner_def (𝕜 := ℝ) v
        (Task0606TimeConvolution.timeTranslate (-a) g)]
      apply integral_congr_ae
      filter_upwards [Task0606TimeConvolution.timeTranslate_ae (-a) g] with s hs
      rw [hs, sub_neg_eq_add]

private theorem shifted_scalar_test (rho : 𝓢(ℝ, ℝ))
    (hrho : HasCompactSupport (rho : ℝ → ℝ)) (s : ℝ) :
    ∃ phi : 𝓢(ℝ, ℝ), HasCompactSupport (phi : ℝ → ℝ) ∧
      (∀ t : ℝ, phi t = rho (t - s)) ∧
      ∀ t : ℝ, deriv (phi : ℝ → ℝ) t = deriv (rho : ℝ → ℝ) (t - s) := by
  let phi : 𝓢(ℝ, ℝ) := SchwartzMap.compSubConstCLM ℝ s rho
  refine ⟨phi, ?_, (fun _ => rfl), ?_⟩
  · have hc := hrho.comp_homeomorph (Homeomorph.addRight (-s))
    change HasCompactSupport (fun t : ℝ => rho (t + -s)) at hc
    change HasCompactSupport (fun t : ℝ => rho (t - s))
    simpa only [sub_eq_add_neg] using hc
  · intro t
    change deriv (fun x : ℝ => rho (x - s)) t = deriv (rho : ℝ → ℝ) (t - s)
    exact (HasDerivAt.comp_sub_const t s (rho.hasDerivAt (t - s))).deriv

private theorem reflected_scalar_test (rho : 𝓢(ℝ, ℝ))
    (hrho : HasCompactSupport (rho : ℝ → ℝ)) (t : ℝ) :
    ∃ psi : 𝓢(ℝ, ℝ), HasCompactSupport (psi : ℝ → ℝ) ∧
      (∀ s : ℝ, psi s = rho (t - s)) ∧
      ∀ s : ℝ, deriv (psi : ℝ → ℝ) s = -deriv (rho : ℝ → ℝ) (t - s) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
  let rhoNeg : 𝓢(ℝ, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e rho
  let psi : 𝓢(ℝ, ℝ) := SchwartzMap.compSubConstCLM ℝ t rhoNeg
  have hpsi (s : ℝ) : psi s = rho (t - s) := by
    change rho (-(s - t)) = rho (t - s)
    congr 1
    ring
  refine ⟨psi, ?_, hpsi, ?_⟩
  · have hcn := hrho.comp_homeomorph e.toHomeomorph
    change HasCompactSupport (rhoNeg : ℝ → ℝ) at hcn
    have hc := hcn.comp_homeomorph (Homeomorph.addRight (-t))
    change HasCompactSupport (fun s : ℝ => rhoNeg (s + -t)) at hc
    change HasCompactSupport (fun s : ℝ => rhoNeg (s - t))
    simpa only [sub_eq_add_neg] using hc
  · intro s
    have hfun : (psi : ℝ → ℝ) = fun x => rho (t - x) := funext hpsi
    rw [hfun]
    exact (HasDerivAt.comp_const_sub t s (rho.hasDerivAt (t - s))).deriv

/-- Finite-kernel cancellation in the same real time L2 for arbitrary H. -/
private theorem finite_kernel_energy_cancellation :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (B : H →L[ℝ] H)
      (hBsym : ∀ x y : H, inner ℝ (B x) y = inner ℝ x (B y))
      (u v g : TimeL2 H)
      (hBg : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), u t = B (g t))
      (hweak : Task0606GenericRegularity.WeakTimeDerivative H u v)
      (rho : 𝓢(ℝ, ℝ)) (hrho : HasCompactSupport (rho : ℝ → ℝ)),
      (∫ a : ℝ, rho a *
        (inner ℝ v (Task0606TimeConvolution.timeTranslate a g) +
          inner ℝ v (Task0606TimeConvolution.timeTranslate (-a) g))) = 0 := by
  intro H _instNormedH _instInnerH _instCompleteH B hBsym u v g hBg hweak rho hrho
  let P : ℝ × ℝ → ℝ := fun st => rho (st.2 - st.1) * inner ℝ (v st.2) (g st.1)
  let Q : ℝ × ℝ → ℝ := fun st => rho (st.2 - st.1) * inner ℝ (v st.1) (g st.2)
  let A : ℝ × ℝ → ℝ := fun st =>
    deriv (rho : ℝ → ℝ) (st.2 - st.1) * inner ℝ (u st.2) (g st.1)
  let D : ℝ × ℝ → ℝ := fun st =>
    deriv (rho : ℝ → ℝ) (st.2 - st.1) * inner ℝ (u st.1) (g st.2)
  have hdc : Continuous (deriv (rho : ℝ → ℝ)) :=
    (SchwartzMap.derivCLM ℝ ℝ rho).continuous
  have hds : HasCompactSupport (deriv (rho : ℝ → ℝ)) := hrho.deriv
  have hP : Integrable P ((volume : Measure ℝ).prod volume) :=
    (difference_kernel_integrable H rho rho.continuous hrho g v).congr
      (Filter.Eventually.of_forall fun st =>
        congrArg (fun x : ℝ => rho (st.2 - st.1) * x)
          (real_inner_comm (g st.1) (v st.2)).symm)
  have hQ : Integrable Q ((volume : Measure ℝ).prod volume) :=
    difference_kernel_integrable H rho rho.continuous hrho v g
  have hA : Integrable A ((volume : Measure ℝ).prod volume) :=
    (difference_kernel_integrable H (deriv (rho : ℝ → ℝ)) hdc hds g u).congr
      (Filter.Eventually.of_forall fun st =>
        congrArg (fun x : ℝ => deriv (rho : ℝ → ℝ) (st.2 - st.1) * x)
          (real_inner_comm (g st.1) (u st.2)).symm)
  have hD : Integrable D ((volume : Measure ℝ).prod volume) :=
    difference_kernel_integrable H (deriv (rho : ℝ → ℝ)) hdc hds u g
  have hPA : (∫ st : ℝ × ℝ, P st ∂((volume : Measure ℝ).prod volume)) =
      -(∫ st : ℝ × ℝ, A st ∂((volume : Measure ℝ).prod volume)) := by
    have hs (s : ℝ) : (∫ t : ℝ, P (s, t)) = -(∫ t : ℝ, A (s, t)) := by
      obtain ⟨phi, hc, hp, hd⟩ := shifted_scalar_test rho hrho s
      have hw : (∫ t : ℝ, A (s, t)) = -(∫ t : ℝ, P (s, t)) := by
        simpa only [A, P, hp, hd] using hweak phi hc (g s)
      simpa only [neg_neg] using (congrArg (fun x : ℝ => -x) hw).symm
    calc
      _ = ∫ s : ℝ, ∫ t : ℝ, P (s, t) := integral_prod P hP
      _ = ∫ s : ℝ, -(∫ t : ℝ, A (s, t)) :=
        integral_congr_ae (Filter.Eventually.of_forall hs)
      _ = -(∫ s : ℝ, ∫ t : ℝ, A (s, t)) := integral_neg _
      _ = _ := congrArg (fun x : ℝ => -x) (integral_prod A hA).symm
  have hQD : (∫ st : ℝ × ℝ, Q st ∂((volume : Measure ℝ).prod volume)) =
      ∫ st : ℝ × ℝ, D st ∂((volume : Measure ℝ).prod volume) := by
    have ht (t : ℝ) : (∫ s : ℝ, D (s, t)) = ∫ s : ℝ, Q (s, t) := by
      obtain ⟨psi, hc, hp, hd⟩ := reflected_scalar_test rho hrho t
      have hw : -(∫ s : ℝ, D (s, t)) = -(∫ s : ℝ, Q (s, t)) := by
        simpa only [D, Q, hp, hd, neg_mul, integral_neg] using hweak psi hc (g t)
      exact neg_injective hw
    calc
      _ = ∫ t : ℝ, ∫ s : ℝ, Q (s, t) := integral_prod_symm Q hQ
      _ = ∫ t : ℝ, ∫ s : ℝ, D (s, t) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => (ht t).symm)
      _ = _ := (integral_prod_symm D hD).symm
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hBg
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hBg
  have hAD : (∫ st : ℝ × ℝ, A st ∂((volume : Measure ℝ).prod volume)) =
      ∫ st : ℝ × ℝ, D st ∂((volume : Measure ℝ).prod volume) := by
    apply integral_congr_ae
    filter_upwards [hfst, hsnd] with st h1 h2
    dsimp [A, D]
    congr 1
    calc
      inner ℝ (u st.2) (g st.1) = inner ℝ (B (g st.2)) (g st.1) := by rw [h2]
      _ = inner ℝ (g st.2) (B (g st.1)) := hBsym _ _
      _ = inner ℝ (B (g st.1)) (g st.2) := real_inner_comm _ _
      _ = inner ℝ (u st.1) (g st.2) := by rw [h1]
  have hcancel :
      (∫ st : ℝ × ℝ, P st ∂((volume : Measure ℝ).prod volume)) +
        (∫ st : ℝ × ℝ, Q st ∂((volume : Measure ℝ).prod volume)) = 0 := by
    rw [hPA, hQD, hAD]
    exact neg_add_cancel _
  obtain ⟨hciP, hcP⟩ := difference_kernel_correlation H rho rho.continuous hrho g v
  obtain ⟨hciQ, hcQ⟩ := difference_kernel_correlation H rho rho.continuous hrho v g
  have hplus : Integrable (fun a : ℝ =>
      rho a * inner ℝ v (Task0606TimeConvolution.timeTranslate a g)) :=
    hciP.congr (Filter.Eventually.of_forall fun a =>
      congrArg (fun x : ℝ => rho a * x)
        (real_inner_comm (Task0606TimeConvolution.timeTranslate a g) v).symm)
  have hminus : Integrable (fun a : ℝ =>
      rho a * inner ℝ v (Task0606TimeConvolution.timeTranslate (-a) g)) :=
    hciQ.congr (Filter.Eventually.of_forall fun a =>
      congrArg (fun x : ℝ => rho a * x) (translation_inner_adjoint H a v g))
  have hPC : (∫ st : ℝ × ℝ, P st ∂((volume : Measure ℝ).prod volume)) =
      ∫ a : ℝ, rho a * inner ℝ v (Task0606TimeConvolution.timeTranslate a g) := by
    calc
      _ = ∫ st : ℝ × ℝ, rho (st.2 - st.1) * inner ℝ (g st.1) (v st.2)
          ∂((volume : Measure ℝ).prod volume) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun st =>
          congrArg (fun x : ℝ => rho (st.2 - st.1) * x)
            (real_inner_comm (v st.2) (g st.1)).symm
      _ = ∫ a : ℝ, rho a * inner ℝ (Task0606TimeConvolution.timeTranslate a g) v := hcP
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun a =>
        congrArg (fun x : ℝ => rho a * x)
          (real_inner_comm (Task0606TimeConvolution.timeTranslate a g) v).symm)
  have hQC : (∫ st : ℝ × ℝ, Q st ∂((volume : Measure ℝ).prod volume)) =
      ∫ a : ℝ, rho a * inner ℝ v (Task0606TimeConvolution.timeTranslate (-a) g) := by
    calc
      _ = ∫ a : ℝ, rho a * inner ℝ (Task0606TimeConvolution.timeTranslate a v) g := hcQ
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun a =>
        congrArg (fun x : ℝ => rho a * x) (translation_inner_adjoint H a v g))
  calc
    _ = (∫ a : ℝ, rho a * inner ℝ v (Task0606TimeConvolution.timeTranslate a g)) +
        (∫ a : ℝ, rho a * inner ℝ v (Task0606TimeConvolution.timeTranslate (-a) g)) := by
      simp_rw [mul_add]
      exact integral_add hplus hminus
    _ = (∫ st : ℝ × ℝ, P st ∂((volume : Measure ℝ).prod volume)) +
        (∫ st : ℝ × ℝ, Q st ∂((volume : Measure ℝ).prod volume)) := by rw [hPC, hQC]
    _ = 0 := hcancel

/-- Private integration fragment. The final consumer must supply hfinite by its
actual finite-kernel proof; this is not an additional original Input field. -/
private theorem mixed_energy_limit_glue
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v g : TimeL2 H)
    (hfinite : ∀ κ : 𝓢(ℝ, ℝ), HasCompactSupport (κ : ℝ → ℝ) →
      (∫ a : ℝ, κ a *
        (⟪v, timeTranslate a g⟫_ℝ + ⟪v, timeTranslate (-a) g⟫_ℝ)) = 0) :
    ⟪v, g⟫_ℝ = 0 := by
  -- Reflection is required only for the second vector mean. No parity of rho
  -- is assumed or asserted; its already-proved radial support is sufficient.
  have hSupportNeg (n : ℕ) :
      support (fun a : ℝ => rho n (-a)) = support (rho n) := by
    ext a
    change (-a) ∈ support (rho n) ↔ a ∈ support (rho n)
    rw [rho_support n]
    simp only [Metric.mem_ball, dist_zero_right, norm_neg]
  have hCompactNeg (n : ℕ) :
      HasCompactSupport (fun a : ℝ => rho n (-a)) := by
    have hc := rho_hasCompactSupport n
    change IsCompact (closure (support (rho n))) at hc
    change IsCompact (closure (support (fun a : ℝ => rho n (-a))))
    simpa only [hSupportNeg n] using hc
  have hContinuousNeg (n : ℕ) :
      Continuous (fun a : ℝ => rho n (-a)) :=
    (rho_continuous n).comp continuous_neg
  have hMassNeg (n : ℕ) : (∫ a : ℝ, rho n (-a)) = 1 := by
    calc
      (∫ a : ℝ, rho n (-a)) = ∫ a : ℝ, rho n a := by
        simpa only [zero_sub] using
          (integral_sub_left_eq_self (rho n) (volume : Measure ℝ) (0 : ℝ))
      _ = 1 := rho_integral_one n
  have hSupportTendstoNeg :
      Tendsto (fun n : ℕ => support (fun a : ℝ => rho n (-a)))
        atTop (𝓝 (0 : ℝ)).smallSets := by
    simpa only [hSupportNeg] using rho_support_tendsto
  have hMean :
      Tendsto (fun n : ℕ => orbitMean (rho n) g) atTop (𝓝 g) :=
    orbitMean_tendsto rho
      (Eventually.of_forall fun n a => rho_nonneg n a)
      (Eventually.of_forall rho_integral_one) rho_support_tendsto g
  have hMeanNeg :
      Tendsto (fun n : ℕ => orbitMean (fun a : ℝ => rho n (-a)) g)
        atTop (𝓝 g) :=
    orbitMean_tendsto (fun n : ℕ => fun a : ℝ => rho n (-a))
      (Eventually.of_forall fun n a => rho_nonneg n (-a))
      (Eventually.of_forall hMassNeg) hSupportTendstoNeg g
  have hScalarIntegrable (κ : ℝ → ℝ) (hc : Continuous κ)
      (hs : HasCompactSupport κ) :
      Integrable (fun a : ℝ => κ a * ⟪v, timeTranslate a g⟫_ℝ) := by
    have hC : Continuous (fun a : ℝ => ⟪v, timeTranslate a g⟫_ℝ) :=
      (innerSL ℝ v).continuous.comp (timeTranslate_continuous g)
    have hBound (a : ℝ) :
        ‖⟪v, timeTranslate a g⟫_ℝ‖ ≤ ‖v‖ * ‖g‖ := by
      calc
        ‖⟪v, timeTranslate a g⟫_ℝ‖ ≤ ‖v‖ * ‖timeTranslate a g‖ :=
          norm_inner_le_norm _ _
        _ = ‖v‖ * ‖g‖ := by rw [timeTranslate_norm]
    have hκ : Integrable κ (volume : Measure ℝ) :=
      hc.integrable_of_hasCompactSupport hs
    refine Integrable.mono' (hκ.norm.mul_const (‖v‖ * ‖g‖))
      (hc.mul hC).aestronglyMeasurable ?_
    exact Eventually.of_forall fun a => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hBound a) (norm_nonneg _)
  have hMeanPair (κ : ℝ → ℝ) (hc : Continuous κ)
      (hs : HasCompactSupport κ) :
      ⟪v, orbitMean κ g⟫_ℝ =
        ∫ a : ℝ, κ a * ⟪v, timeTranslate a g⟫_ℝ := by
    change ⟪v, ∫ a : ℝ, κ a • timeTranslate a g⟫_ℝ = _
    rw [← integral_inner (orbitMean_integrable κ hc hs g) v]
    simp only [real_inner_smul_right]
  have hReflectedIntegral (n : ℕ) :
      (∫ a : ℝ, rho n a * ⟪v, timeTranslate (-a) g⟫_ℝ) =
        ∫ a : ℝ, rho n (-a) * ⟪v, timeTranslate a g⟫_ℝ := by
    symm
    simpa only [zero_sub, neg_neg] using
      (integral_sub_left_eq_self
        (fun a : ℝ => rho n a * ⟪v, timeTranslate (-a) g⟫_ℝ)
        (volume : Measure ℝ) (0 : ℝ))
  have hReflectedIntegrable (n : ℕ) :
      Integrable (fun a : ℝ => rho n a * ⟪v, timeTranslate (-a) g⟫_ℝ) := by
    have hi := hScalarIntegrable (fun a : ℝ => rho n (-a))
      (hContinuousNeg n) (hCompactNeg n)
    simpa only [zero_sub, neg_neg] using hi.comp_sub_left (0 : ℝ)
  have hKernelZero (n : ℕ) :
      (∫ a : ℝ, rho n a *
        (⟪v, timeTranslate a g⟫_ℝ + ⟪v, timeTranslate (-a) g⟫_ℝ)) = 0 := by
    let κ : 𝓢(ℝ, ℝ) :=
      (rho_hasCompactSupport n).toSchwartzMap (rho_contDiff n)
    have hκ : HasCompactSupport (κ : ℝ → ℝ) := rho_hasCompactSupport n
    have hz := hfinite κ hκ
    change (∫ a : ℝ, rho n a *
      (⟪v, timeTranslate a g⟫_ℝ + ⟪v, timeTranslate (-a) g⟫_ℝ)) = 0 at hz
    exact hz
  have hMeanZero (n : ℕ) :
      ⟪v, orbitMean (rho n) g⟫_ℝ +
        ⟪v, orbitMean (fun a : ℝ => rho n (-a)) g⟫_ℝ = 0 := by
    rw [hMeanPair (rho n) (rho_continuous n) (rho_hasCompactSupport n),
      hMeanPair (fun a : ℝ => rho n (-a)) (hContinuousNeg n) (hCompactNeg n),
      ← hReflectedIntegral n]
    rw [← integral_add
      (hScalarIntegrable (rho n) (rho_continuous n) (rho_hasCompactSupport n))
      (hReflectedIntegrable n)]
    simpa only [mul_add] using hKernelZero n
  have hLimit :
      Tendsto
        (fun n : ℕ => ⟪v, orbitMean (rho n) g⟫_ℝ +
          ⟪v, orbitMean (fun a : ℝ => rho n (-a)) g⟫_ℝ)
        atTop (𝓝 (⟪v, g⟫_ℝ + ⟪v, g⟫_ℝ)) :=
    (((innerSL ℝ v).continuous.tendsto g).comp hMean).add
      (((innerSL ℝ v).continuous.tendsto g).comp hMeanNeg)
  have hLimitZero :
      Tendsto (fun _n : ℕ => (0 : ℝ)) atTop
        (𝓝 (⟪v, g⟫_ℝ + ⟪v, g⟫_ℝ)) := by
    simpa only [hMeanZero] using hLimit
  have hTwice : (0 : ℝ) = ⟪v, g⟫_ℝ + ⟪v, g⟫_ℝ :=
    tendsto_nhds_unique tendsto_const_nhds hLimitZero
  linarith only [hTwice]

/-- Mixed energy derived for arbitrary H and every literal weak solution. -/
private theorem mixed_energy_orthogonality :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (B : H →L[ℝ] H)
      (hBsym : ∀ x y : H, inner ℝ (B x) y = inner ℝ x (B y))
      (u v g : TimeL2 H),
      (∀ᵐ t : ℝ ∂(volume : Measure ℝ), u t = B (g t)) →
      Task0606GenericRegularity.WeakTimeDerivative H u v → inner ℝ v g = 0 := by
  intro H _instNormedH _instInnerH _instCompleteH B hBsym u v g hBg hweak
  apply mixed_energy_limit_glue H v g
  intro rho hrho
  exact finite_kernel_energy_cancellation H B hBsym u v g hBg hweak rho hrho

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceGenericRealTimeInverse.LAST.txt" "R3_GENERIC:ENERGY_FRAGMENT_ONLY_NOT_PASS")
  Lean.logInfo "R3_GENERIC:ENERGY_FRAGMENT_ONLY_NOT_PASS"

private theorem constantEndInverse_of_B_and_energy
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : LinearPMap (RingHom.id ℝ) (H) (H))
    (shift delta : ℝ) (hdelta : 0 < delta)
    (B : H →L[ℝ] H)
    (hBdom : ∀ f : H, B f ∈ T.domain)
    (hBright : ∀ f : H, T ⟨B f, hBdom f⟩ + shift • B f = f)
    (hBleft : ∀ x : T.domain, B (T x + shift • (x : H)) = (x : H))
    (hBnorm : ‖B‖ ≤ delta⁻¹)
    (hBsym : ∀ x y : H, inner ℝ (B x) y = inner ℝ x (B y))
    (hEnergy : ∀ u v g : TimeL2 H,
      (∀ᵐ t : ℝ ∂(volume : Measure ℝ), u t = B (g t)) →
      Task0606GenericRegularity.WeakTimeDerivative H u v → inner ℝ v g = 0)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    ConstantEndInverse H T sign shift delta := by
  classical
  let Y := TimeL2 H
  let BY : Y →L[ℝ] Y := B.compLpL 2 (volume : Measure ℝ)
  have hBYae (g : Y) : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), BY g t = B (g t) :=
    B.coeFn_compLpL g
  have hBYsym (x y : Y) : inner ℝ (BY x) y = inner ℝ x (BY y) := by
    calc
      inner ℝ (BY x) y = ∫ t : ℝ, inner ℝ (BY x t) (y t) := L2.inner_def _ _
      _ = ∫ t : ℝ, inner ℝ (x t) (BY y t) := by
        apply integral_congr_ae
        filter_upwards [hBYae x, hBYae y] with t hx hy
        rw [hx, hy]
        exact hBsym (x t) (y t)
      _ = inner ℝ x (BY y) := (L2.inner_def _ _).symm
  have hBYtensor (phi : 𝓢(ℝ, ℝ)) (b : H) :
      BY (Task0606GenericRegularity.testTensor H phi b) =
        Task0606GenericRegularity.testTensor H phi (B b) := by
    apply Lp.ext
    filter_upwards [hBYae (Task0606GenericRegularity.testTensor H phi b),
      Task0606GenericRegularity.testTensor_ae (H := H) phi b,
      Task0606GenericRegularity.testTensor_ae (H := H) phi (B b)] with t hB hx hy
    rw [hB, hx, hy]
    exact B.map_smul (phi t) b
  let W : ClosedSubmodule ℝ (Y × Y) := Task0606GenericRegularity.weakTimeSubmodule H
  let A : (Y × Y) →L[ℝ] (Y × Y) :=
    (BY.comp (ContinuousLinearMap.snd ℝ Y Y)).prod (ContinuousLinearMap.fst ℝ Y Y)
  let E : ClosedSubmodule ℝ (Y × Y) := W.comap A
  letI : CompleteSpace E := inferInstance
  have hEchar (p : Y × Y) : p ∈ E ↔ Task0606GenericRegularity.WeakTimeDerivative H (BY p.2) p.1 := by
    change (A p ∈ W) ↔ Task0606GenericRegularity.WeakTimeDerivative H (BY p.2) p.1
    exact Task0606GenericRegularity.mem_weakTimeSubmodule_iff H (A p)
  let signed : (Y × Y) →L[ℝ] Y :=
    sign • ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y
  let P : E →L[ℝ] Y := signed.comp E.toSubmodule.subtypeL
  have hPapply (e : E) : P e = sign • e.val.1 + e.val.2 := rfl
  have hEnorm (e : E) : ‖e‖ = max ‖e.val.1‖ ‖e.val.2‖ := rfl
  have hPenergy (e : E) : ‖P e‖ * ‖P e‖ =
      ‖e.val.1‖ * ‖e.val.1‖ + ‖e.val.2‖ * ‖e.val.2‖ := by
    have hw := (hEchar e.val).mp e.property
    have ho : inner ℝ e.val.1 e.val.2 = 0 :=
      hEnergy (BY e.val.2) e.val.1 e.val.2 (hBYae e.val.2) hw
    rcases hsign with hs | hs
    · exact
        (congrArg (fun z : Y => ‖z‖ * ‖z‖)
          ((hPapply e).trans
            (congrArg (fun z : Y => z + e.val.2)
              ((congrArg (fun r : ℝ => r • (e.val.1 : Y)) hs).trans
                (one_smul ℝ (e.val.1 : Y)))))).trans
          (norm_add_sq_eq_norm_sq_add_norm_sq_real
            (x := (e.val.1 : Y)) (y := (e.val.2 : Y)) ho)
    · have hn : inner ℝ (-e.val.1) e.val.2 = 0 :=
        (inner_neg_left (𝕜 := ℝ) (e.val.1 : Y) (e.val.2 : Y)).trans
          ((congrArg (fun r : ℝ => -r) ho).trans
            (neg_zero : -(0 : ℝ) = 0))
      exact
        (congrArg (fun z : Y => ‖z‖ * ‖z‖)
          ((hPapply e).trans
            (congrArg (fun z : Y => z + e.val.2)
              ((congrArg (fun r : ℝ => r • (e.val.1 : Y)) hs).trans
                (neg_one_smul ℝ (e.val.1 : Y)))))).trans
          ((norm_add_sq_eq_norm_sq_add_norm_sq_real
            (x := (-e.val.1 : Y)) (y := (e.val.2 : Y)) hn).trans
            (congrArg (fun r : ℝ =>
              r * r + ‖(e.val.2 : Y)‖ * ‖(e.val.2 : Y)‖)
              (norm_neg (e.val.1 : Y))))
  have hPbound (e : E) : ‖e‖ ≤ ‖P e‖ := by
    have he := hPenergy e
    have hv : ‖e.val.1‖ ≤ ‖P e‖ := by
      nlinarith only [he, norm_nonneg e.val.1, norm_nonneg (P e), sq_nonneg ‖e.val.2‖]
    have hg : ‖e.val.2‖ ≤ ‖P e‖ := by
      nlinarith only [he, norm_nonneg e.val.2, norm_nonneg (P e), sq_nonneg ‖e.val.1‖]
    exact (hEnorm e).trans_le (max_le hv hg)
  have hAnti : AntilipschitzWith 1 P := by
    have hEd (x x' : E) : dist x x' = ‖x - x'‖ := dist_eq_norm x x'
    have hYd (y y' : Y) : dist y y' = ‖y - y'‖ := dist_eq_norm y y'
    have hUnit (r : ℝ) : r = ((1 : _root_.NNReal) : ℝ) * r :=
      (one_mul r).symm
    apply AntilipschitzWith.of_le_mul_dist
    intro e e'
    change dist (e : E) (e' : E) ≤
      ((1 : _root_.NNReal) : ℝ) * dist (P e : Y) (P e' : Y)
    calc
      dist (e : E) e' = ‖e - e'‖ := hEd e e'
      _ ≤ ‖P (e - e')‖ := hPbound (e - e')
      _ = ‖P e - P e'‖ :=
        congrArg (fun y : Y => ‖y‖) (map_sub P e e')
      _ = dist (P e : Y) (P e' : Y) := (hYd (P e) (P e')).symm
      _ = ((1 : _root_.NNReal) : ℝ) * dist (P e : Y) (P e' : Y) :=
        hUnit (dist (P e : Y) (P e' : Y))
  have hClosed : IsClosed (Set.range P) := hAnti.isClosed_range P.uniformContinuous
  have hOrthWeak (f : Y) (hf : ∀ e : E, inner ℝ (P e) f = 0) :
      Task0606GenericRegularity.WeakTimeDerivative H (BY f) (sign • f) := by
    intro phi _hphi b
    let phid : 𝓢(ℝ, ℝ) := SchwartzMap.derivCLM ℝ ℝ phi
    let q : Y := Task0606GenericRegularity.testTensor H phi b
    let r : Y := Task0606GenericRegularity.testTensor H phid (B b)
    have hw : Task0606GenericRegularity.WeakTimeDerivative H (BY q) r := by
      change Task0606GenericRegularity.WeakTimeDerivative H
        (BY (Task0606GenericRegularity.testTensor H phi b)) r
      rw [hBYtensor phi b]
      exact Task0606GenericRegularity.testTensor_weakTime (H := H) phi (B b)
    have he : (r, q) ∈ E := (hEchar (r, q)).mpr hw
    let et : E := ⟨(r, q), he⟩
    have hr : inner ℝ r f =
        ∫ t : ℝ, deriv (phi : ℝ → ℝ) t * inner ℝ (BY f t) b := by
      calc
        inner ℝ r f = inner ℝ (BY (Task0606GenericRegularity.testTensor H phid b)) f := by
          rw [hBYtensor phid b]
        _ = inner ℝ (Task0606GenericRegularity.testTensor H phid b) (BY f) := hBYsym _ _
        _ = ∫ t : ℝ, phid t * inner ℝ (BY f t) b :=
          Task0606GenericRegularity.testTensor_pairing (H := H) phid b (BY f)
        _ = ∫ t : ℝ, deriv (phi : ℝ → ℝ) t * inner ℝ (BY f t) b := by
          simp only [phid, SchwartzMap.derivCLM_apply]
    have hq : inner ℝ q f = ∫ t : ℝ, phi t * inner ℝ (f t) b :=
      Task0606GenericRegularity.testTensor_pairing (H := H) phi b f
    have hrel : sign * (∫ t : ℝ, deriv (phi : ℝ → ℝ) t * inner ℝ (BY f t) b) +
        (∫ t : ℝ, phi t * inner ℝ (f t) b) = 0 := by
      have hh := hf et
      rw [hPapply, inner_add_left, real_inner_smul_left] at hh
      change sign * inner ℝ r f + inner ℝ q f = 0 at hh
      rw [hr, hq] at hh
      exact hh
    have hsmul : (∫ t : ℝ, phi t * inner ℝ ((sign • f) t) b) =
        sign * (∫ t : ℝ, phi t * inner ℝ (f t) b) := by
      calc
        (∫ t : ℝ, phi t * inner ℝ ((sign • f) t) b) =
            ∫ t : ℝ, sign * (phi t * inner ℝ (f t) b) := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul sign f] with t ht
          rw [ht]
          change phi t * inner ℝ (sign • ((f : ℝ → H) t)) b =
            sign * (phi t * inner ℝ ((f : ℝ → H) t) b)
          rw [real_inner_smul_left (((f : ℝ → H) t) : H) (b : H) (sign : ℝ)]
          ring
        _ = sign * (∫ t : ℝ, phi t * inner ℝ (f t) b) := integral_const_mul _ _
    rw [hsmul]
    rcases hsign with hs | hs
    · rw [hs] at hrel ⊢
      linarith
    · rw [hs] at hrel ⊢
      linarith
  have hPerpZero (f : Y) (hf : ∀ e : E, inner ℝ (P e) f = 0) : f = 0 := by
    have hw := hOrthWeak f hf
    have he : inner ℝ (sign • f) f = 0 := hEnergy (BY f) (sign • f) f (hBYae f) hw
    have hn : inner ℝ f f = 0 := by
      rw [real_inner_smul_left] at he
      rcases hsign with hs | hs
      · rw [hs] at he
        linarith
      · rw [hs] at he
        linarith
    exact inner_self_eq_zero.mp hn
  have hRangeClosed : IsClosed (P.range : Set Y) := hClosed
  let M : ClosedSubmodule ℝ Y := ⟨P.range, hRangeClosed⟩
  have hSurj : Function.Surjective P := by
    intro f
    let p : Y := M.toSubmodule.starProjection f
    let z : Y := f - p
    have hz : z = 0 := by
      apply hPerpZero
      intro e
      have hm : P e ∈ M.toSubmodule := ⟨e, rfl⟩
      have hh := M.toSubmodule.starProjection_inner_eq_zero f (P e) hm
      change inner ℝ (P e) (f - M.toSubmodule.starProjection f) = 0
      rw [real_inner_comm]
      exact hh
    have hp : p ∈ M.toSubmodule := M.toSubmodule.starProjection_apply_mem f
    have hfp : f = p := sub_eq_zero.mp hz
    have hf : f ∈ P.range := by rw [hfp]; exact hp
    exact hf
  have hKer : P.ker = ⊥ := LinearMap.ker_eq_bot.mpr hAnti.injective
  have hRange : P.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  let eP : E ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective P hKer hRange
  let Inv : Y →L[ℝ] E := eP.symm.toContinuousLinearMap
  have hPI (f : Y) : P (Inv f) = f :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply P hKer hRange f
  have hInvnorm (f : Y) : ‖Inv f‖ ≤ ‖f‖ := by
    have hh := hPbound (Inv f)
    simpa only [hPI f] using hh
  let V : Y →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y Y).comp (E.toSubmodule.subtypeL.comp Inv)
  let Gop : Y →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ Y Y).comp (E.toSubmodule.subtypeL.comp Inv)
  let U : Y →L[ℝ] Y := BY.comp Gop
  let Sp : Y →L[ℝ] Y := Gop - shift • U
  let R : Y →L[ℝ] (Y × Y × Y) := U.prod (V.prod Sp)
  have hOut (f : Y) : sign • V f + Gop f = f := by
    have hh := hPI f
    rw [hPapply] at hh
    exact hh
  have hVnorm (f : Y) : ‖V f‖ ≤ ‖f‖ := by
    have hh : ‖V f‖ ≤ ‖Inv f‖ := by
      change ‖(Inv f).val.1‖ ≤ max ‖(Inv f).val.1‖ ‖(Inv f).val.2‖
      exact le_max_left _ _
    exact hh.trans (hInvnorm f)
  have hGnorm (f : Y) : ‖Gop f‖ ≤ ‖f‖ := by
    have hh : ‖Gop f‖ ≤ ‖Inv f‖ := by
      change ‖(Inv f).val.2‖ ≤ max ‖(Inv f).val.1‖ ‖(Inv f).val.2‖
      exact le_max_right _ _
    exact hh.trans (hInvnorm f)
  have hUnorm (f : Y) : ‖U f‖ ≤ delta⁻¹ * ‖f‖ := by
    calc
      ‖U f‖ ≤ ‖B‖ * ‖Gop f‖ := B.norm_compLp_le (Gop f)
      _ ≤ delta⁻¹ * ‖Gop f‖ := mul_le_mul_of_nonneg_right hBnorm (norm_nonneg _)
      _ ≤ delta⁻¹ * ‖f‖ :=
        mul_le_mul_of_nonneg_left (hGnorm f) (inv_nonneg.mpr hdelta.le)
  have hSp (f : Y) : Sp f + shift • U f = Gop f := by
    change Gop f - shift • U f + shift • U f = Gop f
    exact sub_add_cancel _ _
  have hGraphIff (u spatial : Y) :
      (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (u t, spatial t) ∈ T.graph) ↔
        u = BY (spatial + shift • u) := by
    let g : Y := spatial + shift • u
    constructor
    · intro hg
      apply Lp.ext
      filter_upwards [hg, hBYae g, Lp.coeFn_add spatial (shift • u),
        Lp.coeFn_smul shift u] with t ht hBt hgt hst
      change (spatial + shift • u) t = spatial t + (shift • u) t at hgt
      change (shift • u) t = shift • u t at hst
      rw [hBt, hgt, hst]
      obtain ⟨x, hxu, hTx⟩ := (LinearPMap.mem_graph_iff T).mp ht
      have hxuH : (x : H) = u t := hxu
      have hTxH : T x = spatial t := hTx
      have hBT : B (T x + shift • (x : H)) =
          B (spatial t + shift • (x : H)) :=
        congrArg (fun z : H => B (z + shift • (x : H))) hTxH
      have hBU : B (spatial t + shift • (x : H)) =
          B (spatial t + shift • u t) :=
        congrArg (fun z : H => B (spatial t + shift • z)) hxuH
      exact hxuH.symm.trans ((hBleft x).symm.trans (hBT.trans hBU))
    · intro hu
      have huAE : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), u t = B (g t) := by
        have huBY : u = BY g := hu
        filter_upwards [hBYae g] with t hBt
        exact (congrArg (fun z : Y => z t) huBY).trans hBt
      filter_upwards [huAE, Lp.coeFn_add spatial (shift • u),
        Lp.coeFn_smul shift u] with t hut hgt hst
      change (spatial + shift • u) t = spatial t + (shift • u) t at hgt
      change (shift • u) t = shift • u t at hst
      let x : T.domain := ⟨B (g t), hBdom (g t)⟩
      apply (LinearPMap.mem_graph_iff T).mpr
      refine ⟨x, hut.symm, ?_⟩
      have hh : T x + shift • u t = spatial t + shift • u t := by
        calc
          T x + shift • u t = T x + shift • B (g t) := by rw [hut]
          _ = g t := hBright (g t)
          _ = spatial t + shift • u t := by rw [hgt, hst]
      exact add_right_cancel hh
  refine ⟨R, ?_, ?_⟩
  · intro f
    refine ⟨?_, hUnorm f, hVnorm f, ?_⟩
    · change ConstantEndEquation H T sign shift (U f) (V f) (Sp f) f
      refine ⟨?_, ?_, ?_⟩
      · exact (hEchar (Inv f).val).mp (Inv f).property
      · apply (hGraphIff (U f) (Sp f)).mpr
        rw [hSp f]
        rfl
      · calc
          f = sign • V f + Gop f := (hOut f).symm
          _ = sign • V f + Sp f + shift • U f := by
            have hs : Sp f + shift • U f = Gop f := hSp f
            have ha : sign • V f + (Sp f + shift • U f) =
                sign • V f + Gop f :=
              congrArg (fun y : Y => sign • V f + y) hs
            exact ha.symm.trans
              (add_assoc (sign • V f) (Sp f) (shift • U f)).symm
    · change ‖Sp f + shift • U f‖ ≤ ‖f‖
      rw [hSp f]
      exact hGnorm f
  · intro u dt spatial f hEq
    obtain ⟨hweak, hgraph, heq⟩ := hEq
    let g : Y := spatial + shift • u
    have hu : u = BY g := (hGraphIff u spatial).mp hgraph
    have he : (dt, g) ∈ E := by
      apply (hEchar (dt, g)).mpr
      rw [← hu]
      exact hweak
    let ef : E := ⟨(dt, g), he⟩
    have hPe : P ef = f := by
      rw [hPapply]
      change sign • dt + (spatial + shift • u) = f
      rw [heq]
      abel
    have hIf : Inv f = ef := by
      rw [← hPe]
      exact ContinuousLinearEquiv.ofBijective_symm_apply_apply P hKer hRange ef
    have hv : V f = dt := congrArg (fun e : E => e.val.1) hIf
    have hg : Gop f = g := congrArg (fun e : E => e.val.2) hIf
    have hu' : U f = u := by
      change BY (Gop f) = u
      rw [hg]
      exact hu.symm
    have hsp : Sp f = spatial := by
      change Gop f - shift • U f = spatial
      rw [hg, hu']
      dsimp [g]
      abel
    change (U f, V f, Sp f) = (u, dt, spatial)
    exact Prod.ext hu' (Prod.ext hv hsp)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceGenericRealTimeInverse.LAST.txt" "R3_GENERIC:TIME_ASSEMBLY_ONLY_NOT_PASS")
  Lean.logInfo "R3_GENERIC:TIME_ASSEMBLY_ONLY_NOT_PASS"

theorem source_constant_end_inverse :
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : LinearPMap (RingHom.id ℝ) (H) (H))
    (hAdj : T.adjoint = T) (sign shift delta : ℝ)
    (hsign : sign = 1 ∨ sign = -1) (hdelta : 0 < delta)
    (hgap : ∀ u : T.domain, delta * ‖(u : H)‖ ≤ ‖T u + shift • (u : H)‖),
    ConstantEndInverse H T sign shift delta := by
  intro H _instNormedH _instInnerH _instCompleteH T hAdj sign shift delta hsign hdelta hgap
  obtain ⟨B, hBdom, hBright, hBleft, hBnorm, hBsym⟩ :=
    shifted_spatial_inverse
      H T hAdj shift delta hdelta hgap
  have hEnergy : ∀ u v g : TimeL2 H,
      (∀ᵐ t : ℝ ∂(volume : Measure ℝ), u t = B (g t)) →
      Task0606GenericRegularity.WeakTimeDerivative H u v → inner ℝ v g = 0 := by
    intro u v g hBg hweak
    exact mixed_energy_orthogonality
      H B hBsym u v g hBg hweak
  exact constantEndInverse_of_B_and_energy H T shift delta hdelta B
    hBdom hBright hBleft hBnorm hBsym hEnergy sign hsign

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceGenericRealTimeInverse.LAST.txt" "R3_GENERIC:SOURCE_EOF_NOT_PASS")
  Lean.logInfo "R3_GENERIC:SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.SourceGenericRealTimeInverse
