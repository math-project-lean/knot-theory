import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphDomain
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Analysis.SpecificLimits.Basic

/-! Draft of the original conditional d0 closed-range consumer.
No native elaboration/kernel result is claimed by this source draft. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal NNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.ProofContracts20261013
open KnotHolonomy.ProofContracts20261013.AnalyticTaskContracts
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph

namespace KnotHolonomy.ProofExecution20261021.Task0608OriginalD0ClosedRange

/-- The common ORIGINAL full-Hessian domain induces a bounded identity
between its two unchanged MAX graph norms. -/
private theorem compact_value_of_common_hessian_domain
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T S : LinearPMap (RingHom.id ℝ) Y Y)
    (hT : IsClosed (T.graph : Set (Y × Y)))
    (hS : IsClosed (S.graph : Set (Y × Y)))
    (hdom : T.domain = S.domain)
    (hcompact : IsCompactOperator
      ((ContinuousLinearMap.fst ℝ Y Y).comp
        (⟨S.graph, hS⟩ : ClosedSubmodule ℝ (Y × Y)).toSubmodule.subtypeL)) :
    IsCompactOperator
      ((ContinuousLinearMap.fst ℝ Y Y).comp
        (⟨T.graph, hT⟩ : ClosedSubmodule ℝ (Y × Y)).toSubmodule.subtypeL) := by
  let GA : ClosedSubmodule ℝ (Y × Y) := ⟨T.graph, hT⟩
  let GB : ClosedSubmodule ℝ (Y × Y) := ⟨S.graph, hS⟩
  let J0 : GA →ₗ[ℝ] GB :=
    { toFun := fun a =>
        let hu : a.val.1 ∈ S.domain := by
          rw [← hdom]
          exact LinearPMap.mem_domain_of_mem_graph a.property
        ⟨(a.val.1, S ⟨a.val.1, hu⟩), S.mem_graph ⟨a.val.1, hu⟩⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        · have ha : a.val.1 ∈ S.domain := by
            rw [← hdom]
            exact LinearPMap.mem_domain_of_mem_graph a.property
          have hb : b.val.1 ∈ S.domain := by
            rw [← hdom]
            exact LinearPMap.mem_domain_of_mem_graph b.property
          change S.toFun (⟨a.val.1, ha⟩ + ⟨b.val.1, hb⟩) =
            S.toFun ⟨a.val.1, ha⟩ + S.toFun ⟨b.val.1, hb⟩
          exact map_add S.toFun ⟨a.val.1, ha⟩ ⟨b.val.1, hb⟩
      map_smul' := by
        intro c a
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        · have ha : a.val.1 ∈ S.domain := by
            rw [← hdom]
            exact LinearPMap.mem_domain_of_mem_graph a.property
          change S.toFun (c • (⟨a.val.1, ha⟩ : S.domain)) =
            c • S.toFun ⟨a.val.1, ha⟩
          exact map_smul S.toFun c ⟨a.val.1, ha⟩ }
  have hJ0 : ∀ a : GA, (J0 a).val.1 = a.val.1 := fun _ => rfl
  let J : GA →L[ℝ] GB :=
    ContinuousLinearMap.ofSeqClosedGraph (g := J0) (by
      intro u x y hux hJy
      have hx := (continuous_subtype_val.fst.tendsto x).comp hux
      have hy := (continuous_subtype_val.fst.tendsto y).comp hJy
      have hy' : Tendsto (fun n => (u n).val.1) atTop (𝓝 y.val.1) := by
        change Tendsto (fun n => (J0 (u n)).val.1) atTop (𝓝 y.val.1) at hy
        simpa only [hJ0] using hy
      have hxy : x.val.1 = y.val.1 := tendsto_nhds_unique hx hy'
      have hfst : y.val.1 = (J0 x).val.1 := by
        rw [hJ0]
        exact hxy.symm
      apply Subtype.ext
      exact Prod.ext hfst
        (S.mem_graph_snd_inj' y.property (J0 x).property hfst))
  let VA : GA →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y Y).comp GA.toSubmodule.subtypeL
  let VB : GB →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y Y).comp GB.toSubmodule.subtypeL
  have hfactor : VA = VB.comp J := by ext a; rfl
  change IsCompactOperator VA
  rw [hfactor]
  exact hcompact.comp_clm J

/-- A closed linear relation with compact first projection has closed second
range. Its graph keeps the product MAX norm throughout. -/
private theorem closed_snd_range_of_compact_fst
    (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (D : ClosedSubmodule ℝ (Y × Y))
    (hcompact : IsCompactOperator
      ((ContinuousLinearMap.fst ℝ Y Y).comp D.toSubmodule.subtypeL)) :
    IsClosed {eta : Y | ∃ xi : Y, (xi, eta) ∈ D} := by
  classical
  let V : D →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y Y).comp D.toSubmodule.subtypeL
  let O : D →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ Y Y).comp D.toSubmodule.subtypeL
  let I0 : Y →L[ℝ] (Y × Y) := (ContinuousLinearMap.id ℝ Y).prod 0
  let K : ClosedSubmodule ℝ Y := ClosedSubmodule.comap I0 D
  have hK : ∀ xi : Y, xi ∈ K ↔ (xi, (0 : Y)) ∈ D := fun _ => Iff.rfl
  have hPoincare : ∃ C : ℝ, 0 < C ∧ ∀ e : D,
      V e ∈ K.toSubmodule.orthogonal → ‖V e‖ ≤ C * ‖O e‖ := by
    by_contra! hfail
    have hbad (n : ℕ) : ∃ e : D,
        V e ∈ K.toSubmodule.orthogonal ∧
          ((n : ℝ) + 1) * ‖O e‖ < ‖V e‖ := by
      have hn : 0 < (n : ℝ) + 1 := by positivity
      simpa only [not_forall, not_le] using hfail ((n : ℝ) + 1) hn
    choose e heperp hebad using hbad
    have hpos (n : ℕ) : 0 < ‖V (e n)‖ := by
      exact lt_of_le_of_lt
        (mul_nonneg (by positivity) (norm_nonneg _)) (hebad n)
    let g : ℕ → D := fun n => (‖V (e n)‖)⁻¹ • e n
    have hgone (n : ℕ) : ‖V (g n)‖ = 1 := by
      change ‖V ((‖V (e n)‖)⁻¹ • e n)‖ = 1
      rw [map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hpos n)), inv_mul_cancel₀ (hpos n).ne']
    have hgo (n : ℕ) : ‖O (g n)‖ < 1 / ((n : ℝ) + 1) := by
      change ‖O ((‖V (e n)‖)⁻¹ • e n)‖ < _
      rw [map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hpos n))]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      apply (lt_div_iff₀ hn).2
      have hdiv : (((n : ℝ) + 1) * ‖O (e n)‖) / ‖V (e n)‖ < 1 :=
        (div_lt_one (hpos n)).mpr (hebad n)
      calc
        (‖V (e n)‖)⁻¹ * ‖O (e n)‖ * ((n : ℝ) + 1)
            = (((n : ℝ) + 1) * ‖O (e n)‖) / ‖V (e n)‖ := by
                rw [div_eq_mul_inv]
                ring
        _ < 1 := hdiv
    have hgperp (n : ℕ) : V (g n) ∈ K.toSubmodule.orthogonal := by
      simpa only [g, map_smul] using
        K.toSubmodule.orthogonal.smul_mem (‖V (e n)‖)⁻¹ (heperp n)
    have hgbound (n : ℕ) : g n ∈ Metric.closedBall (0 : D) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change max ‖V (g n)‖ ‖O (g n)‖ ≤ 1
      apply max_le
      · exact (hgone n).le
      · have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
          apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
          exact le_add_of_nonneg_left (Nat.cast_nonneg n)
        exact (hgo n).le.trans hinv
    obtain ⟨S, hS, hVS⟩ :=
      (show IsCompactOperator V.toLinearMap from hcompact).image_closedBall_subset_compact 1
    have hVSg (n : ℕ) : V (g n) ∈ S := hVS ⟨g n, hgbound n, rfl⟩
    obtain ⟨xi, _hxiS, phi, hphi, hxi⟩ := hS.tendsto_subseq hVSg
    have hOnorm : Tendsto (fun n => ‖O (g n)‖) atTop (𝓝 0) := by
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hgo n).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hO : Tendsto (O ∘ g) atTop (𝓝 (0 : Y)) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hOnorm
    have hOphi : Tendsto ((O ∘ g) ∘ phi) atTop (𝓝 (0 : Y)) :=
      hO.comp hphi.tendsto_atTop
    have hpair : Tendsto
        (fun n => (V (g (phi n)), O (g (phi n)))) atTop (𝓝 (xi, (0 : Y))) :=
      hxi.prodMk_nhds hOphi
    have hDlimit : (xi, (0 : Y)) ∈ D :=
      D.isClosed.mem_of_tendsto hpair
        (Filter.Eventually.of_forall (fun n => (g (phi n)).property))
    have hxiK : xi ∈ K := (hK xi).mpr hDlimit
    have hxiPerp : xi ∈ K.toSubmodule.orthogonal :=
      (Submodule.isClosed_orthogonal K.toSubmodule).mem_of_tendsto hxi
        (Filter.Eventually.of_forall (fun n => hgperp (phi n)))
    have hxx : inner ℝ xi xi = 0 :=
      hxiPerp xi hxiK
    have hxizero : xi = 0 := inner_self_eq_zero.mp hxx
    have hnormxi : ‖xi‖ = 1 := by
      apply tendsto_nhds_unique hxi.norm
      simpa only [Function.comp_apply, hgone] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact (zero_ne_one : (0 : ℝ) ≠ 1)
      (by simpa only [hxizero, norm_zero] using hnormxi)
  obtain ⟨C, hC, hP⟩ := hPoincare
  let Kperp : ClosedSubmodule ℝ Y :=
    ⟨K.toSubmodule.orthogonal, Submodule.isClosed_orthogonal K.toSubmodule⟩
  let X : ClosedSubmodule ℝ D := ClosedSubmodule.comap V Kperp
  let Q : X →L[ℝ] Y := O.comp X.toSubmodule.subtypeL
  let M : ℝ≥0 := ⟨max C 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hbound : ∀ x : X, ‖x‖ ≤ M * ‖Q x‖ := by
    intro x
    change max ‖V x.val‖ ‖O x.val‖ ≤ max C 1 * ‖O x.val‖
    apply max_le
    · exact (hP x.val x.property).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
    · simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (le_max_right C 1) (norm_nonneg (O x.val)))
  have hclosedQ : IsClosed (Set.range Q) :=
    (Q.antilipschitz_of_bound (K := M) hbound).isClosed_range Q.uniformContinuous
  have hrange : Set.range Q = {eta : Y | ∃ xi : Y, (xi, eta) ∈ D} := by
    ext eta
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨V x.val, x.val.property⟩
    · rintro ⟨xi, hxi⟩
      let d : D := ⟨(xi, eta), hxi⟩
      let k : Y := K.toSubmodule.starProjection xi
      have hk : (k, (0 : Y)) ∈ D :=
        (hK k).mp (K.toSubmodule.starProjection_apply_mem xi)
      let dk : D := ⟨(k, 0), hk⟩
      let dp : D := d - dk
      have hdp : V dp ∈ K.toSubmodule.orthogonal := by
        exact Submodule.sub_starProjection_mem_orthogonal (K := K.toSubmodule) xi
      refine ⟨⟨dp, hdp⟩, ?_⟩
      change eta - 0 = eta
      exact sub_zero eta
  rw [hrange] at hclosedQ
  exact hclosedQ

/- The same four pre-existing canonical Matrix2 dictionaries used by the
strict-passed scalar-graph parent. No new norm or topology is introduced. -/
private abbrev kphi_d0_MatrixAddCommGroup :
    AddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  Matrix.normedAddCommGroup.toAddCommGroup
attribute [local instance] kphi_d0_MatrixAddCommGroup

private abbrev kphi_d0_MatrixModule :
    Module ℝ KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  (Matrix.normedSpace (R := ℝ)).toModule
attribute [local instance] kphi_d0_MatrixModule

private abbrev kphi_d0_MatrixTopology :
    TopologicalSpace KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  (Matrix.normedAddCommGroup :
    NormedAddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
  ).toUniformSpace.toTopologicalSpace
attribute [local instance] kphi_d0_MatrixTopology

private abbrev kphi_d0_MatrixChartedSpace :
    ChartedSpace
      KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
      KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  _root_.chartedSpaceSelf KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
attribute [local instance] kphi_d0_MatrixChartedSpace

section NativeRelation
variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)

private theorem native_coordinates_sub (u v : NativeField K) :
    fieldCoordinates K nu z0 (u - v) =
      fieldCoordinates K nu z0 u - fieldCoordinates K nu z0 v := by
  ext p i
  fin_cases i <;> rfl

private theorem native_memL2_sub (u v : NativeField K)
    (hu : NativeMemL2 K nu z0 u) (hv : NativeMemL2 K nu z0 v) :
    NativeMemL2 K nu z0 (u - v) := by
  change MemLp (fieldCoordinates K nu z0 (u - v)) 2 (patchedConeMeasure K nu)
  rw [native_coordinates_sub]
  exact hu.sub hv

private theorem native_toH_sub (u v : NativeField K)
    (hu : NativeMemL2 K nu z0 u) (hv : NativeMemL2 K nu z0 v) :
    toH K nu z0 (u - v) (native_memL2_sub K z0 u v hu hv) =
      toH K nu z0 u hu - toH K nu z0 v hv := by
  apply Lp.ext
  filter_upwards [toH_ae K nu z0 (u - v) (native_memL2_sub K z0 u v hu hv),
    toH_ae K nu z0 u hu, toH_ae K nu z0 v hv,
    Lp.coeFn_sub (toH K nu z0 u hu) (toH K nu z0 v hv)] with p hp hpu hpv hs
  simp only [Pi.sub_apply] at hs
  rw [hp, hs, hpu, hpv]
  exact congrFun (native_coordinates_sub K z0 u v) p

private theorem native_toH_zero (hz : NativeMemL2 K nu z0 (0 : NativeField K)) :
    toH K nu z0 (0 : NativeField K) hz = 0 := by
  apply Lp.ext
  have hzero :
      ((0 : H K nu) : Complement K → KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm)
        =ᵐ[patchedConeMeasure K nu] (0 : Complement K → KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm) :=
    Lp.coeFn_zero KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm
      2 (patchedConeMeasure K nu)
  filter_upwards [toH_ae K nu z0 (0 : NativeField K) hz, hzero]
    with p hp hpzero
  rw [hp, hpzero]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [fieldCoordinates, fiberCoordinates]

include hnu in
/-- The scalar and oneform summands have genuine native L2 representatives,
using the existing surjective fixed-frame dictionary. -/
private theorem native_scalar_oneform_representatives
    (xi eta : H K nu)
    (hxi : KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
      K nu xi = xi)
    (heta : KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
      K nu eta = 0) :
    ∃ (f : Complement K → HilbertSU2)
      (a : ∀ p : Complement K, NativeOneForm K p)
      (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
      (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a)),
      toH K nu z0 (nativeZeroForm K f) hf = xi ∧
      toH K nu z0 (kphi_scalar_native_oneform K a) ha = eta := by
  obtain ⟨u, hu, huxi⟩ := toH_surjective K hnu.ne' z0 xi
  obtain ⟨v, hv, hveta⟩ := toH_surjective K hnu.ne' z0 eta
  let f : Complement K → HilbertSU2 := fun p => (u p).1
  let a : ∀ p : Complement K, NativeOneForm K p := fun p => (v p).2
  have hf : NativeMemL2 K nu z0 (nativeZeroForm K f) :=
    KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.nativeScalarProjection_memL2
      K nu z0 u hu
  have hfxi : toH K nu z0 (nativeZeroForm K f) hf = xi := by
    have hp :=
      KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_toH
        K nu z0 u hu
    rw [huxi, hxi] at hp
    exact hp.symm
  let Pv : NativeField K :=
    KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.nativeScalarProjection K v
  have hPv : NativeMemL2 K nu z0 Pv :=
    KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.nativeScalarProjection_memL2
      K nu z0 v hv
  have hshape : v - Pv = kphi_scalar_native_oneform K a := by
    funext p
    apply Prod.ext
    · exact sub_self _
    · exact sub_zero _
  have hw : NativeMemL2 K nu z0 (v - Pv) := native_memL2_sub K z0 v Pv hv hPv
  have ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a) := hshape ▸ hw
  have hPeta : toH K nu z0 Pv hPv = 0 := by
    have hp :=
      KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_toH
        K nu z0 v hv
    rw [hveta, heta] at hp
    exact hp.symm
  have haeta : toH K nu z0 (kphi_scalar_native_oneform K a) ha = eta := by
    have hs := native_toH_sub K z0 v Pv hv hPv
    rw [hveta, hPeta, sub_zero] at hs
    simpa only [hshape] using hs
  exact ⟨f, a, hf, ha, hfxi, haeta⟩

variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- Exact original physical weak-gradient identity in native Hilbert pairings.
The original scalar Hessian component is coordinate divergence, so the sign
on the right is negative. -/
private theorem physical_gradient_iff_native_pairings
    (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a)) :
    kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a ↔
      ∀ v : compactSmoothCore K nu z0,
        inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
          (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg v)) =
        -inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
          (compactCoreToH K z0 hnu v) := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  have hleft (v : compactSmoothCore K nu z0) :
      inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
        (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg v)) =
        ∫ p, inner ℝ (f p)
          ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p)
          ∂patchedConeMeasure K nu := by
    change inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
      (toH K nu z0
        (smoothNativeField K (compactCoreHessian K z0 hnu A hA hreg v).val)
        (smoothNativeField_memL2 K hnu z0
          (compactCoreHessian K z0 hnu A hA hreg v).val
          (compactCoreHessian K z0 hnu A hA hreg v).property)) = _
    rw [toH_inner K hnu.ne' z0]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by
      simp [extendedInner, nativeZeroForm, smoothNativeField, compactCoreHessian,
        nativeConeExtendedHessian, coneSmoothExtendedHessian_apply, coloredCometric,
        patchedConeCometric, patchedConeCovectorCoordinates, dotProduct, cov, hcov])
  have hright (v : compactSmoothCore K nu z0) :
      inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
        (compactCoreToH K z0 hnu v) =
        ∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
          ∂patchedConeMeasure K nu := by
    change inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
      (toH K nu z0 (smoothNativeField K v.val)
        (smoothNativeField_memL2 K hnu z0 v.val v.property)) = _
    rw [toH_inner K hnu.ne' z0]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by
      simp [extendedInner, kphi_scalar_native_oneform, smoothNativeField])
  change (∀ v : compactSmoothCore K nu z0,
    (∫ p, inner ℝ (f p)
      ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p)
      ∂patchedConeMeasure K nu) =
    -(∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
      ∂patchedConeMeasure K nu)) ↔ _
  constructor
  · intro h v
    rw [hleft, hright]
    exact h v
  · intro h v
    rw [← hleft v, ← hright v]
    exact h v

private theorem actual_gradient_iff_native_pairings (xi eta : H K nu) :
    kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta ↔
      (KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K nu xi = xi) ∧
      (KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K nu eta = 0) ∧
      ∀ v : compactSmoothCore K nu z0,
        inner ℝ xi (compactCoreToH K z0 hnu
          (compactCoreHessian K z0 hnu A hA hreg v)) =
        -inner ℝ eta (compactCoreToH K z0 hnu v) := by
  constructor
  · rintro ⟨f, a, hf, ha, hfxi, haeta, hweak⟩
    subst xi
    subst eta
    refine ⟨?_, ?_, (physical_gradient_iff_native_pairings K hnu z0 A hA hreg f a hf ha).mp hweak⟩
    · rw [KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_toH]
      rfl
    · rw [KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_toH]
      exact native_toH_zero K z0 _
  · rintro ⟨hxi, heta, htest⟩
    obtain ⟨f, a, hf, ha, hfxi, haeta⟩ :=
      native_scalar_oneform_representatives K hnu z0 xi eta hxi heta
    refine ⟨f, a, hf, ha, hfxi, haeta, ?_⟩
    apply (physical_gradient_iff_native_pairings K hnu z0 A hA hreg f a hf ha).mpr
    intro v
    simpa only [hfxi, haeta] using htest v

/-- The EXISTING actual weak-gradient relation is a closed linear submodule;
no scalar-domain equality with another connection is introduced. -/
private theorem actual_gradient_closed_relation :
    ∃ D : ClosedSubmodule ℝ (H K nu × H K nu),
      ∀ xi eta : H K nu,
        (xi, eta) ∈ D ↔ kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta := by
  let P :=
    KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu
  let j := compactCoreToH K z0 hnu
  let c := compactCoreHessian K z0 hnu A hA hreg
  let R : Submodule ℝ (H K nu × H K nu) :=
    { carrier := {u | P u.1 = u.1 ∧ P u.2 = 0 ∧
        ∀ v : compactSmoothCore K nu z0,
          inner ℝ u.1 (j (c v)) = -inner ℝ u.2 (j v)}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        refine ⟨?_, ?_, ?_⟩
        · change P (u.1 + v.1) = u.1 + v.1
          rw [map_add, hu.1, hv.1]
        · change P (u.2 + v.2) = 0
          rw [map_add, hu.2.1, hv.2.1, add_zero]
        · intro w
          change inner ℝ (u.1 + v.1) (j (c w)) =
            -inner ℝ (u.2 + v.2) (j w)
          rw [inner_add_left, inner_add_left, hu.2.2 w, hv.2.2 w]
          ring
      smul_mem' := by
        intro r u hu
        refine ⟨?_, ?_, ?_⟩
        · change P (r • u.1) = r • u.1
          rw [map_smul, hu.1]
        · change P (r • u.2) = 0
          rw [map_smul, hu.2.1, smul_zero]
        · intro w
          change inner ℝ (r • u.1) (j (c w)) =
            -inner ℝ (r • u.2) (j w)
          simp [hu.2.2 w, inner_smul_left] }
  have hRclosed : IsClosed (R : Set (H K nu × H K nu)) := by
    have heq : (R : Set (H K nu × H K nu)) =
        ({u : H K nu × H K nu | P u.1 = u.1} ∩
          ({u : H K nu × H K nu | P u.2 = 0} ∩
            ⋂ v : compactSmoothCore K nu z0,
              {u : H K nu × H K nu | inner ℝ u.1 (j (c v)) = -inner ℝ u.2 (j v)})) := by
      ext u
      change (P u.1 = u.1 ∧ P u.2 = 0 ∧
        ∀ v : compactSmoothCore K nu z0,
          inner ℝ u.1 (j (c v)) = -inner ℝ u.2 (j v)) ↔ _
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · apply IsClosed.inter
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · apply isClosed_iInter
        intro v
        exact isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨⟨R, hRclosed⟩, ?_⟩
  intro xi eta
  exact (actual_gradient_iff_native_pairings K hnu z0 A hA hreg xi eta).symm

end NativeRelation

/-- Consume the proved scalar graph on the actual native closed graph. -/
private theorem actual_gradient_range_closed_of_compact_value
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hcompact : IsCompactOperator (KnotHolonomy.Dots.Development.FixedConeBridge.nativeGraphValue K hnu z0 A hA hreg))
    (hscalar : ∀ xi eta : H K nu,
      kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta →
        (xi, -eta) ∈ (minimalHessian K hnu z0 A hA hreg).graph) :
    IsClosed {eta : H K nu | ∃ xi : H K nu,
      kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta} := by
  obtain ⟨D, hD⟩ := actual_gradient_closed_relation K hnu z0 A hA hreg
  let G := KnotHolonomy.Dots.Development.FixedConeBridge.nativeClosedGraph K hnu z0 A hA hreg
  let L : D →L[ℝ] (H K nu × H K nu) :=
    ((ContinuousLinearMap.fst ℝ (H K nu) (H K nu)).prod
      (-(ContinuousLinearMap.snd ℝ (H K nu) (H K nu)))).comp D.toSubmodule.subtypeL
  let S : D →L[ℝ] G := L.codRestrict G.toSubmodule (by
    intro d
    exact hscalar d.val.1 d.val.2 ((hD d.val.1 d.val.2).mp d.property))
  let V : D →L[ℝ] H K nu :=
    (ContinuousLinearMap.fst ℝ (H K nu) (H K nu)).comp D.toSubmodule.subtypeL
  have hfactor : V = (KnotHolonomy.Dots.Development.FixedConeBridge.nativeGraphValue K hnu z0 A hA hreg).comp S := by
    ext d
    rfl
  have hcompactV : IsCompactOperator V := by
    rw [hfactor]
    exact hcompact.comp_clm S
  have hc := closed_snd_range_of_compact_fst (H K nu) D hcompactV
  have hsets : {eta : H K nu | ∃ xi : H K nu, (xi, eta) ∈ D} =
      {eta : H K nu | ∃ xi : H K nu,
        kphi_actual_scalar_weak_gradient K hnu z0 A hA hreg xi eta} := by
    ext eta
    constructor
    · rintro ⟨xi, hxi⟩
      exact ⟨xi, (hD xi eta).mp hxi⟩
    · rintro ⟨xi, hxi⟩
      exact ⟨xi, (hD xi eta).mpr hxi⟩
  rw [hsets] at hc
  exact hc

/-- Closed range for exactly the existing original weak-gradient relation,
conditional on the unchanged same-nu original SpatialClosureAt. -/
theorem kphi_original_d0_range_closed :
∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (hSpatial : SpatialClosureAt m hm nu hnu) (z0 : Circle),
  IsClosed {eta : H (targetRepresentative m) (nu : ℝ) |
    ∃ xi : H (targetRepresentative m) (nu : ℝ),
      kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
        (targetBaseline m hm).form (targetBaseline m hm).mem_su2
        (targetBaseline m hm).smooth xi eta} ∧
  ∀ lambda : birthTargetResidueInterval m,
    birthTargetLowerResidue m < lambda.val →
      IsClosed {eta : H (targetRepresentative m) (nu : ℝ) |
        ∃ xi : H (targetRepresentative m) (nu : ℝ),
          kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
            (targetFullResidueForm m hm lambda)
            (targetFullResidueForm_mem_su2 m hm lambda)
            (targetFullResidueForm_contMDiff m hm lambda) xi eta} ∧
      IsClosed {eta : H (targetRepresentative m) (nu : ℝ) |
        ∃ xi : H (targetRepresentative m) (nu : ℝ),
          kphi_actual_scalar_weak_gradient (targetRepresentative m) hnu z0
            (targetReferenceForm m hm lambda.val)
            (targetReferenceForm_mem_su2 m hm lambda.val)
            (targetReferenceForm_contMDiff m hm lambda.val) xi eta} := by
  intro m hm nu hnu hSpatial z0
  have hs := hSpatial z0
  obtain ⟨hscalarB, hscalarFR⟩ :=
    kphi_original_scalar_graph_realization m hm nu hnu hSpatial z0
  have hcompactB := hs.2.2.2.1
  constructor
  · exact actual_gradient_range_closed_of_compact_value
      (targetRepresentative m) hnu z0
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2
      (targetBaseline m hm).smooth hcompactB hscalarB
  · intro lambda hlambda
    have hends := hs.2.2.2.2 lambda
    obtain ⟨hscalarF, hscalarR⟩ := hscalarFR lambda hlambda
    have hcompactF : IsCompactOperator
        (KnotHolonomy.Dots.Development.FixedConeBridge.nativeGraphValue (targetRepresentative m) hnu z0
          (targetFullResidueForm m hm lambda)
          (targetFullResidueForm_mem_su2 m hm lambda)
          (targetFullResidueForm_contMDiff m hm lambda)) := by
      exact compact_value_of_common_hessian_domain
        (H (targetRepresentative m) (nu : ℝ))
        (KnotHolonomy.ProofContracts20261013.ConeSpatial.MinimalAt m hm nu hnu z0 lambda) (BaselineAt m hm nu hnu z0)
        (minimalHessian_isClosed (targetRepresentative m) hnu z0
          (targetFullResidueForm m hm lambda)
          (targetFullResidueForm_mem_su2 m hm lambda)
          (targetFullResidueForm_contMDiff m hm lambda))
        (minimalHessian_isClosed (targetRepresentative m) hnu z0
          (targetBaseline m hm).form (targetBaseline m hm).mem_su2
          (targetBaseline m hm).smooth)
        hends.1 hcompactB
    have hcompactR : IsCompactOperator
        (KnotHolonomy.Dots.Development.FixedConeBridge.nativeGraphValue (targetRepresentative m) hnu z0
          (targetReferenceForm m hm lambda.val)
          (targetReferenceForm_mem_su2 m hm lambda.val)
          (targetReferenceForm_contMDiff m hm lambda.val)) := by
      exact compact_value_of_common_hessian_domain
        (H (targetRepresentative m) (nu : ℝ))
        (ReferenceAt m hm nu hnu z0 lambda) (BaselineAt m hm nu hnu z0)
        (minimalHessian_isClosed (targetRepresentative m) hnu z0
          (targetReferenceForm m hm lambda.val)
          (targetReferenceForm_mem_su2 m hm lambda.val)
          (targetReferenceForm_contMDiff m hm lambda.val))
        (minimalHessian_isClosed (targetRepresentative m) hnu z0
          (targetBaseline m hm).form (targetBaseline m hm).mem_su2
          (targetBaseline m hm).smooth)
        hends.2.1 hcompactB
    exact ⟨actual_gradient_range_closed_of_compact_value
        (targetRepresentative m) hnu z0
        (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda) hcompactF hscalarF,
      actual_gradient_range_closed_of_compact_value
        (targetRepresentative m) hnu z0
        (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val) hcompactR hscalarR⟩

end KnotHolonomy.ProofExecution20261021.Task0608OriginalD0ClosedRange
