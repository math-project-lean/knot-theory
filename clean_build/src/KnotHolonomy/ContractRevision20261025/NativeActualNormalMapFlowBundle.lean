import KnotHolonomy.ContractRevision20261025.NativeActualTimeOneFlowBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
Exact two-body research assembly: actual parameterized Hom-transport flow13
and original normal representative/composition15. Every complete post-import
body, namespace, declaration, proof, guard, option and local scope is retained
verbatim inside its own outer anonymous section. There is no import between
the two generic leaves, so no internal leaf import is removed in this case.
The flow uses the SAME supplied smooth tangent Hom-section and its diagonal
identity. The normal composition uses the SAME original orthogonal quotient
representative and an actual A/domain/zero/ray supplier. No desired normal map,
end agreement or tubular embedding is smuggled into either construction.
This physical owner remains unexecuted. Full normal differential, relative
lift, prescribed-end flow, cone identities and joint Raw remain subsequent
obligations. Neither research leaf is a separately qualified owner.
-/

/- Exact complete post-import component 1: 13 original roots. -/
section

/-!
A common time-one consumer for an actual smooth Hom-section kappa with the
original diagonal identity.  The SAME actual tangent fibers and topology are
used throughout.  Smoothness, linearity and the diagonal identity are the only
transport inputs: no flow, prescribed end equality or tubular conclusion is
assumed.  The maps below use the actual maximal integral curve of the newly
displayed field, not the earlier fixed choice of diagonal transport.

The fixed32 owner supplies its genuinely K-independent pullback evaluation
maps and, for a given G, the Hausdorffness of its original tangent total space.
We do not duplicate its twenty-two public vector-field declarations.  The
generic manifold section makes the two ordinary Hausdorff assumptions
explicit; the final SAME-G consumer discharges both from existing G fields
and the existing actualAmbientTangentBundle_t2 theorem.

The old fixed32 source is unchanged.  The last theorem identifies its actual
domain/map with the specialization to its old chosen K by definitional
equality.  A future relative-end K must still be constructed and supplied.
Full normal-total differentiation and original cone/end agreement are not
claimed.  This source is outside Source020 and has no runnable native config.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold TauCeti
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport
open KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField
open KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap

attribute [local instance]
  firstTangentPullbackAddCommGroup secondTangentPullbackAddCommGroup
  firstTangentPullbackIsTopologicalAddGroup secondTangentPullbackIsTopologicalAddGroup
  firstTangentPullbackContinuousSMul secondTangentPullbackContinuousSMul

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.transportVectorField,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.transportVectorField_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.liftedTransportVectorField,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.liftedTransportVectorField_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.transportTimeOneDomain,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.transportTimeOneMap,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.transportTimeOneDomain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.transportTimeOneMap_contMDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.transportTimeOne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.exists_transportTimeOne_ray_germ,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.transportTimeOne_ray_hasDerivAt,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.givenGeometry_transportTimeOne,
    `KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow.givenGeometry_chosen_timeOne_eq
  ] do
    if env.contains name then
      throwError "Parameterized actual-transport flow declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow

section GenericTransport

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
  (κ : (p x : M) → TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) x)

/-- Evaluation of the supplied ACTUAL transport on its original parameter. -/
def transportVectorField (q : TangentBundle (𝓡 4) M) (x : M) :
    TangentSpace (𝓡 4) x := κ q.proj x q.2

theorem transportVectorField_contMDiff
    (hκ : ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : M × M => TotalSpace.mk' (E := TangentTransportFiber (M := M))
        (Model 4 →L[ℝ] Model 4) z (κ z.1 z.2))) :
    ContMDiff ((𝓡 4).tangent.prod (𝓡 4)) (𝓡 4).tangent ∞
      (fun y : TangentBundle (𝓡 4) M × M =>
        TotalSpace.mk' (Model 4) y.2 (transportVectorField κ y.1 y.2)) := by
  have hs := hκ.comp (parameterBase_contMDiff (M := M))
  have he : ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4)) ∞
      (fun y : TangentBundle (𝓡 4) M × M =>
        TotalSpace.mk' (E := secondTangentPullback (M := M))
          (Model 4) (parameterBase y) (transportVectorField κ y.1 y.2)) :=
    hs.clm_bundle_apply (firstTangentInput_contMDiff (M := M))
  exact (secondTangentLift_contMDiff (M := M)).comp he

/-- The same original state space TM times M, with fixed parameter component. -/
def liftedTransportVectorField (y : TangentBundle (𝓡 4) M × M) :
    TangentSpace ((𝓡 4).tangent.prod (𝓡 4)) y :=
  (0, transportVectorField κ y.1 y.2)

theorem liftedTransportVectorField_contMDiff
    (hκ : ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : M × M => TotalSpace.mk' (E := TangentTransportFiber (M := M))
        (Model 4 →L[ℝ] Model 4) z (κ z.1 z.2))) :
    ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      ((𝓡 4).tangent.prod (𝓡 4)).tangent ∞
      (fun y : TangentBundle (𝓡 4) M × M =>
        TotalSpace.mk' ((Model 4 × Model 4) × Model 4) y
          (liftedTransportVectorField κ y)) := by
  have hz : ContMDiff ((𝓡 4).tangent.prod (𝓡 4)) (𝓡 4).tangent.tangent ∞
      (fun y : TangentBundle (𝓡 4) M × M =>
        TotalSpace.mk' (Model 4 × Model 4) y.1
          (0 : TangentSpace (𝓡 4).tangent y.1)) :=
    (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡 4).tangent : TangentBundle (𝓡 4) M → Type _)).comp
        contMDiff_fst
  exact (contMDiff_equivTangentBundleProd_symm
    (I := (𝓡 4).tangent) (I' := 𝓡 4) (n := ∞)).comp
      (hz.prodMk (transportVectorField_contMDiff κ hκ))

/-- The true time-one existence domain for this SAME kappa-dependent field. -/
def transportTimeOneDomain : Set (TangentBundle (𝓡 4) M) :=
  {q | (1 : ℝ) ∈ maximalIntegralCurveInterval
    (I := (𝓡 4).tangent.prod (𝓡 4)) (liftedTransportVectorField κ) (q, q.proj)}

/-- No flow meaning is assigned to totalized values outside the true domain. -/
def transportTimeOneMap (q : TangentBundle (𝓡 4) M) : M :=
  (maximalIntegralCurve (I := (𝓡 4).tangent.prod (𝓡 4))
    (liftedTransportVectorField κ) (q, q.proj) 1).2

variable [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]

theorem transportTimeOneDomain_isOpen
    (hκ : ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : M × M => TotalSpace.mk' (E := TangentTransportFiber (M := M))
        (Model 4 →L[ℝ] Model 4) z (κ z.1 z.2))) :
    IsOpen (transportTimeOneDomain κ) := by
  have hW := (liftedTransportVectorField_contMDiff κ hκ).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hflow := isOpen_maximalIntegralCurveFlowDomain
    (I := (𝓡 4).tangent.prod (𝓡 4)) hW
  change IsOpen ((fun q : TangentBundle (𝓡 4) M => ((q, q.proj), (1 : ℝ))) ⁻¹'
    maximalIntegralCurveFlowDomain (liftedTransportVectorField κ))
  exact hflow.preimage ((continuous_id.prodMk
    (FiberBundle.continuous_proj (Model 4) (TangentSpace (𝓡 4) : M → Type _))).prodMk
      continuous_const)

theorem transportTimeOneMap_contMDiffOn
    (hκ : ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : M × M => TotalSpace.mk' (E := TangentTransportFiber (M := M))
        (Model 4 →L[ℝ] Model 4) z (κ z.1 z.2))) :
    ContMDiffOn (𝓡 4).tangent (𝓡 4) ∞
      (transportTimeOneMap κ) (transportTimeOneDomain κ) := by
  have hflow := contMDiffOn_maximalIntegralCurve
    (I := (𝓡 4).tangent.prod (𝓡 4)) (n := (⊤ : ℕ∞)) (by simp)
      (liftedTransportVectorField_contMDiff κ hκ)
  have hi : ContMDiff (𝓡 4).tangent
      (((𝓡 4).tangent.prod (𝓡 4)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : TangentBundle (𝓡 4) M => ((q, q.proj), (1 : ℝ))) :=
    (contMDiff_id.prodMk
      (Bundle.contMDiff_proj (TangentSpace (𝓡 4) : M → Type _))).prodMk contMDiff_const
  have hcomp := hflow.comp hi.contMDiffOn
    (show MapsTo (fun q : TangentBundle (𝓡 4) M => ((q, q.proj), (1 : ℝ)))
      (transportTimeOneDomain κ) (maximalIntegralCurveFlowDomain
        (liftedTransportVectorField κ)) from fun _ hq => hq)
  exact contMDiff_snd.comp_contMDiffOn hcomp

/-- Zero parameters give constant integral curves, without diagonal or
completeness assumptions.  Both domain membership and value are proved. -/
theorem transportTimeOne_zero
    (hκ : ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : M × M => TotalSpace.mk' (E := TangentTransportFiber (M := M))
        (Model 4 →L[ℝ] Model 4) z (κ z.1 z.2))) (p : M) :
    TotalSpace.mk' (Model 4) p 0 ∈ transportTimeOneDomain κ ∧
      transportTimeOneMap κ (TotalSpace.mk' (Model 4) p 0) = p := by
  let q : TangentBundle (𝓡 4) M := TotalSpace.mk' (Model 4) p 0
  have hz : liftedTransportVectorField κ (q, p) = 0 := by
    change (0, κ p p 0) = (0, 0)
    rw [map_zero]
  have hγ := (isMIntegralCurve_const hz).isMIntegralCurveOn (Ioo (-1 : ℝ) 2)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have hW := (liftedTransportVectorField_contMDiff κ hκ).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  refine ⟨hγ.subset_maximalIntegralCurveInterval h0 rfl h1, ?_⟩
  exact congrArg Prod.snd (hγ.eqOn_maximalIntegralCurve hW h0 rfl h1)

/-- A true local spatial integral curve and scaling identify the SAME
chosen time-one map near zero along every original tangent ray. -/
theorem exists_transportTimeOne_ray_germ
    (hκ : ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : M × M => TotalSpace.mk' (E := TangentTransportFiber (M := M))
        (Model 4 →L[ℝ] Model 4) z (κ z.1 z.2))) (p : M)
    (v : TangentSpace (𝓡 4) p) :
    ∃ γ : ℝ → M, γ 0 = p ∧
      IsMIntegralCurveAt (I := 𝓡 4) γ
        (transportVectorField κ (TotalSpace.mk' (Model 4) p v)) 0 ∧
      ∀ᶠ a in 𝓝 (0 : ℝ),
        TotalSpace.mk' (Model 4) p (a • v) ∈ transportTimeOneDomain κ ∧
        transportTimeOneMap κ (TotalSpace.mk' (Model 4) p (a • v)) = γ a := by
  let q : TangentBundle (𝓡 4) M := TotalSpace.mk' (Model 4) p v
  have hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun x : M => TotalSpace.mk' (Model 4) x (transportVectorField κ q x)) :=
    (transportVectorField_contMDiff κ hκ).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hv1 : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      (fun x : M => TotalSpace.mk' (Model 4) x (transportVectorField κ q x)) :=
    hv.of_le (by simp)
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (I := 𝓡 4) (t₀ := (0 : ℝ)) (x₀ := p) hv1.contMDiffAt
  obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.mp hγ
  have hW := (liftedTransportVectorField_contMDiff κ hκ).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  refine ⟨γ, hγ0, hγ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)] with a ha
  have ha' : |a| < ε / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha
  have hs : Ioo (-2 : ℝ) 2 ⊆ {t : ℝ | t * a ∈ Metric.ball 0 ε} := by
    intro t ht
    have ht' : |t| < 2 := abs_lt.mpr ⟨ht.1, ht.2⟩
    have hbound : |t * a| < ε := by
      rw [abs_mul]
      have hm := mul_le_mul_of_nonneg_right (le_of_lt ht') (abs_nonneg a)
      linarith
    change t * a ∈ Metric.ball (0 : ℝ) ε
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hbound
  have hfield : transportVectorField κ (TotalSpace.mk' (Model 4) p (a • v)) =
      a • transportVectorField κ (TotalSpace.mk' (Model 4) p v) := by
    funext x
    exact map_smul (κ p x) a v
  have hscaled : IsMIntegralCurveOn (I := 𝓡 4) (γ ∘ (· * a))
      (transportVectorField κ (TotalSpace.mk' (Model 4) p (a • v))) (Ioo (-2 : ℝ) 2) := by
    rw [hfield]
    exact (hγε.comp_mul a).mono hs
  have hlift : IsMIntegralCurveOn (I := (𝓡 4).tangent.prod (𝓡 4))
      (fun t => (TotalSpace.mk' (Model 4) p (a • v), (γ ∘ (· * a)) t))
      (liftedTransportVectorField κ) (Ioo (-2 : ℝ) 2) := by
    intro t ht
    have hp := (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ))
      (I' := (𝓡 4).tangent) (TotalSpace.mk' (Model 4) p (a • v))
        (Ioo (-2 : ℝ) 2) t).prodMk (hscaled t ht)
    apply hp.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro r
    change (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) t r) •
        transportVectorField κ (TotalSpace.mk' (Model 4) p (a • v)) ((γ ∘ (· * a)) t)) =
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t r) •
        (0 : TangentSpace (𝓡 4).tangent (TotalSpace.mk' (Model 4) p (a • v))),
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) t r) •
          transportVectorField κ (TotalSpace.mk' (Model 4) p (a • v)) ((γ ∘ (· * a)) t))
    rw [smul_zero]
  have h0 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have hstart :
      (fun t : ℝ => (TotalSpace.mk' (Model 4) p (a • v), (γ ∘ (· * a)) t)) 0 =
        (TotalSpace.mk' (Model 4) p (a • v), p) := by
    change (TotalSpace.mk' (Model 4) p (a • v), γ (0 * a)) = _
    rw [zero_mul, hγ0]
  refine ⟨hlift.subset_maximalIntegralCurveInterval h0 hstart h1, ?_⟩
  have he := congrArg Prod.snd (hlift.eqOn_maximalIntegralCurve hW h0 hstart h1)
  change transportTimeOneMap κ (TotalSpace.mk' (Model 4) p (a • v)) = γ (1 * a) at he
  simpa only [one_mul] using he

/-- The original diagonal identity supplies the original vertical derivative;
no specified end or tubular-map identity is part of the assumptions. -/
theorem transportTimeOne_ray_hasDerivAt
    (hκ : ContMDiff ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : M × M => TotalSpace.mk' (E := TangentTransportFiber (M := M))
        (Model 4 →L[ℝ] Model 4) z (κ z.1 z.2)))
    (hdiag : ∀ p : M, κ p p = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p))
    (p : M) (v : TangentSpace (𝓡 4) p) :
    HasDerivAt
      (fun a : ℝ => extChartAt (𝓡 4) p
        (transportTimeOneMap κ (TotalSpace.mk' (Model 4) p (a • v))))
      (tangentCoordChange (𝓡 4) p p p v) 0 := by
  obtain ⟨γ, hγ0, hγ, hsame⟩ := exists_transportTimeOne_ray_germ κ hκ p v
  have hd := Filter.Eventually.self_of_nhds (x := (0 : ℝ)) hγ.eventually_hasDerivAt
  rw [hγ0] at hd
  have hv : transportVectorField κ (TotalSpace.mk' (Model 4) p v) p = v := by
    change κ p p v = v
    rw [hdiag p, ContinuousLinearMap.id_apply]
  rw [hv] at hd
  apply hd.congr_of_eventuallyEq
  exact hsame.mono fun a ha => congrArg (extChartAt (𝓡 4) p) ha.2

end GenericTransport

variable {K : Representative} {d : ImmersedDisk K}

/-- Same-G consumer: all topological requirements of the generic proof are
supplied from the ORIGINAL geometry and the existing tangent-total theorem. -/
theorem givenGeometry_transportTimeOne (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ κ : (p x : Completion.Ambient d) →
      TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) x,
      ContMDiff ((𝓡 4).prod (𝓡 4))
        (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
        (fun z : Completion.Ambient d × Completion.Ambient d =>
          TotalSpace.mk' (E := TangentTransportFiber (M := Completion.Ambient d))
            (Model 4 →L[ℝ] Model 4) z (κ z.1 z.2)) →
      (∀ p, κ p p = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p)) →
      IsOpen (transportTimeOneDomain κ) ∧
      ContMDiffOn (𝓡 4).tangent (𝓡 4) ∞
        (transportTimeOneMap κ) (transportTimeOneDomain κ) ∧
      (∀ p, TotalSpace.mk' (Model 4) p 0 ∈ transportTimeOneDomain κ ∧
        transportTimeOneMap κ (TotalSpace.mk' (Model 4) p 0) = p) ∧
      ∀ (p : Completion.Ambient d) (v : TangentSpace (𝓡 4) p),
        HasDerivAt (fun a : ℝ => extChartAt (𝓡 4) p
          (transportTimeOneMap κ (TotalSpace.mk' (Model 4) p (a • v))))
          (tangentCoordChange (𝓡 4) p p p v) 0 := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := actualAmbientTangentBundle_t2 G
  intro κ hκ hdiag
  exact ⟨transportTimeOneDomain_isOpen κ hκ,
    transportTimeOneMap_contMDiffOn κ hκ, transportTimeOne_zero κ hκ,
    transportTimeOne_ray_hasDerivAt κ hκ hdiag⟩

/-- The earlier genuinely chosen transport is an exact specialization.
This equality preserves its old domain and actual maximal-flow selection. -/
theorem givenGeometry_chosen_timeOne_eq (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    transportTimeOneDomain (actualTangentTransport G) = actualTimeOneDomain G ∧
      transportTimeOneMap (actualTangentTransport G) = actualTimeOneMap G := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨rfl, rfl⟩

end KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow
end

end

/- Exact complete post-import component 2: 15 original roots. -/
section

/-!
The original normal quotient total space maps to the original ambient tangent
bundle by its already constructed, metric-orthogonal representative.  The
total map is proved smooth using one FIXED adapted chart and one FIXED ambient
tangent trivialization near each point.  No norm on a tangent or quotient is
introduced, and no moving-chart ordinary continuity is assumed.

For an actual map A : TM -> M and an actual open domain U supplied by a flow
construction, define F = A o representative and its domain as the exact
preimage of U.  The conclusions below use the explicit smoothness, zero value,
zero-domain and vertical-ray facts about A; they do not construct a flow or
assume any normal-map conclusion or invertibility.  The actual old-K time-one
map and a future relative-K flow consumer can instantiate the SAME statements.

The original zero restriction is a closed embedding by the existing same-G
supplier.  The vertical ray derivative is transferred without changing its
original tangentCoordChange.  Identifying the full differential at the zero
section, constructing a neighborhood local diffeomorphism, and global
injective shrinking remain subsequent obligations.  Prescribed end values,
cone identities, normal connection reconstruction and joint Raw are not
asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleTransitions
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.representative_fixedChart_formula,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.actualRepresentativeTotal,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.actualRepresentativeTotal_proj,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.actualRepresentativeTotal_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.actualRepresentativeTotal_smul,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.actualRepresentativeTotal_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalDomain,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalDomain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalDomain_zero_mem,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalMap_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalMap_contMDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalMap_zeroRestriction_isClosedEmbedding,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalDomain_ray_mem_eventually,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition.normalMap_ray_hasDerivAt
  ] do
    if env.contains name then
      throwError "Actual normal-map composition declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition

variable {K : Representative} {d : ImmersedDisk K}

local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

/-- The representative coordinates in ANY fixed ambient chart that contains
the actual point.  The target bundle coordinate uses its original topology.
The canonical model-tangent identification is exactly the pinned
TangentBundle.continuousLinearMapAt_trivializationAt theorem. -/
theorem representative_fixedChart_formula (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : Completion.Ambient d)
      (_ha : Completion.surfaceMap d p ∈ (chartAt (Model 4) a).source)
      (v : Model 2),
      fixedAmbientRepresentativeCoordinates G C a
          (baseCoordinates (surfaceCoordinates G C p)) v =
        (trivializationAt (Model 4)
          (TangentSpace (𝓡 4) : Completion.Ambient d → Type _) a
          (TotalSpace.mk' (Model 4) (Completion.surfaceMap d p)
            (actualNormalQuotientRepresentative G p
              (chartNormalQuotientEquiv G C p hp v)))).2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a ha v
  let z := surfaceCoordinates G C p
  let x := baseCoordinates z
  let e := extChartAt (𝓡 4) a
  have hz : axisCoordinates x = z := surfaceCoordinates_axis_base G C p hp
  have hpoint : C.chart z = Completion.surfaceMap d p := C.chart.right_inv hp
  have hC : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart z :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds
      (C.chart.map_target hp))).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) e (C.chart z) := by
    rw [hpoint]
    exact mdifferentiableAt_extChartAt ha
  have hJ : fderiv ℝ (e ∘ C.chart) z =
      (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (C.chart z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z) := by
    calc
      fderiv ℝ (e ∘ C.chart) z =
          mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (e ∘ C.chart) z := by
        apply ContinuousLinearMap.ext
        intro u
        rw [mfderiv_eq_fderiv]
        rfl
      _ = _ := mfderiv_comp z hE hC
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt (Model 4)
      (TangentSpace (𝓡 4) : Completion.Ambient d → Type _) a)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using ha)]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt ha]
  have hrep := axisRepresentativeMap_eq_actual G C x p hp hz.symm v
  change fderiv ℝ (e ∘ C.chart) (axisCoordinates x) (axisRepresentativeMap G C x v) =
    mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (Completion.surfaceMap d p)
      (actualNormalQuotientRepresentative G p (chartNormalQuotientEquiv G C p hp v))
  rw [← hrep, chartDifferentialEquiv_apply, hz, hJ]
  change mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (C.chart z)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z (axisRepresentativeMap G C x v)) =
    mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (Completion.surfaceMap d p)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z (axisRepresentativeMap G C x v))
  rw [hpoint]

/-- A total map on the ORIGINAL normal quotient fibers. -/
def actualRepresentativeTotal (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ActualNormalTotalSpace G → TangentBundle (𝓡 4) (Completion.Ambient d) := by
  letI := G.ambientCharts
  exact fun q => TotalSpace.mk' (Model 4) (Completion.surfaceMap d q.proj)
    (actualNormalQuotientRepresentative G q.proj q.snd)

theorem actualRepresentativeTotal_proj (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ∀ q : ActualNormalTotalSpace G,
      (actualRepresentativeTotal G q).proj = Completion.surfaceMap d q.proj := by
  letI := G.ambientCharts
  intro q
  rfl

theorem actualRepresentativeTotal_zero (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    actualRepresentativeTotal G (zeroSection (Model 2) (ActualNormalQuotient G) p) =
      TotalSpace.mk' (Model 4) (Completion.surfaceMap d p) 0 := by
  letI := G.ambientCharts
  change TotalSpace.mk' (Model 4) (Completion.surfaceMap d p)
      (actualNormalQuotientRepresentative G p 0) = _
  rw [map_zero]

theorem actualRepresentativeTotal_smul (G : Completion.Geometry d)
    (p : Completion.Surface d) (v : ActualNormalQuotient G p) (a : ℝ) :
    letI := G.ambientCharts
    actualRepresentativeTotal G (TotalSpace.mk' (Model 2) p (a • v)) =
      TotalSpace.mk' (Model 4) (Completion.surfaceMap d p)
        (a • actualNormalQuotientRepresentative G p v) := by
  letI := G.ambientCharts
  change TotalSpace.mk' (Model 4) (Completion.surfaceMap d p)
      (actualNormalQuotientRepresentative G p (a • v)) = _
  rw [map_smul]

/-- Smoothness of the genuine total map, proved from fixed local coordinate
coefficients.  No regularity assumption on the representative is an input. -/
theorem actualRepresentativeTotal_contMDiff (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff IN (𝓡 4).tangent ∞ (actualRepresentativeTotal G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q₀
  let p₀ := q₀.proj
  let C := givenNormalizedNormalCharts G p₀
  let a := Completion.surfaceMap d p₀
  let x : ActualNormalTotalSpace G → Model 2 :=
    fun q => baseCoordinates (surfaceCoordinates G C q.proj)
  let v : ActualNormalTotalSpace G → Model 2 := fun q =>
    (trivializationAt (Model 2) (ActualNormalQuotient G) p₀ q).2
  have hp : Completion.surfaceMap d p₀ ∈ C.chart.target :=
    givenNormalizedNormalCharts_cover G p₀
  have hproj : ContMDiff IN (𝓡 2) ∞
      (TotalSpace.proj : ActualNormalTotalSpace G → Completion.Surface d) :=
    Bundle.contMDiff_proj (ActualNormalQuotient G)
  have hbase : ContMDiff IN (𝓡 4) ∞
      (fun q : ActualNormalTotalSpace G => Completion.surfaceMap d q.proj) :=
    G.surfaceEmbedding.isImmersion.contMDiff.comp hproj
  have hx : ContMDiffAt IN 𝓘(ℝ, Model 2) ∞ x q₀ := by
    exact ContMDiffAt.comp (I := IN) (I' := 𝓡 2)
      (I'' := 𝓘(ℝ, Model 2)) (n := ∞)
      (f := (TotalSpace.proj : ActualNormalTotalSpace G → Completion.Surface d))
      (g := fun p : Completion.Surface d =>
        baseCoordinates (surfaceCoordinates G C p))
      q₀ (surfaceBaseCoordinates_contMDiffAt G C p₀ hp) hproj.contMDiffAt
  have hv : ContMDiffAt IN 𝓘(ℝ, Model 2) ∞ v q₀ :=
    ((Bundle.contMDiffAt_totalSpace (IB := 𝓡 2) (IM := IN)
      (n := ∞) (f := id) (x₀ := q₀)).mp contMDiffAt_id).2
  have hx₀ : x q₀ ∈ actualChartAxisDomain G C :=
    surfaceBase_mem_axisDomain G C p₀ hp
  have hpoint : C.chart (axisCoordinates (x q₀)) = a := by
    rw [surfaceCoordinates_axis_base G C p₀ hp]
    exact C.chart.right_inv hp
  have hcoeff : ContDiffAt ℝ ∞ (fixedAmbientRepresentativeCoordinates G C a) (x q₀) := by
    have h := fixedAmbientRepresentativeCoordinates_contDiffAt G C (x q₀) hx₀
    rw [hpoint] at h
    exact h
  have happ : ContMDiffAt IN 𝓘(ℝ, Model 4) ∞
      (fun q => fixedAmbientRepresentativeCoordinates G C a (x q) (v q)) q₀ :=
    (hcoeff.comp_contMDiffAt hx).clm_apply hv
  apply (Bundle.contMDiffAt_totalSpace (IB := 𝓡 4) (IM := IN)
    (n := ∞) (f := actualRepresentativeTotal G) (x₀ := q₀)).mpr
  refine ⟨hbase.contMDiffAt, happ.congr_of_eventuallyEq ?_⟩
  filter_upwards [hbase.continuous.continuousAt (C.chart.open_target.mem_nhds hp),
    hbase.continuous.continuousAt
      ((chartAt (Model 4) a).open_source.mem_nhds (mem_chart_source (Model 4) a))]
      with q hqC hqa
  have hvq : v q =
      (chartNormalQuotientEquiv G C q.proj hqC).symm q.snd := by
    change (actualNormalTrivialization G p₀ q).2 = _
    exact actualNormalTrivialization_actual_quotient G p₀ q.proj hqC q.snd
  have hq : chartNormalQuotientEquiv G C q.proj hqC (v q) = q.snd := by
    rw [hvq, LinearEquiv.apply_symm_apply]
  have he := representative_fixedChart_formula G C q.proj hqC a hqa (v q)
  rw [hq] at he
  exact he.symm

/-- The normal ambient map is this exact composition; A is an actual function,
not an existence/compatibility hypothesis about a desired normal map. -/
def normalMap (G : Completion.Geometry d) :
    letI := G.ambientCharts
    (TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d) →
      ActualNormalTotalSpace G → Completion.Ambient d := by
  letI := G.ambientCharts
  exact fun A => A ∘ actualRepresentativeTotal G

/-- Its precise domain is the pullback of the actual flow domain. -/
def normalDomain (G : Completion.Geometry d) :
    letI := G.ambientCharts
    Set (TangentBundle (𝓡 4) (Completion.Ambient d)) → Set (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  exact fun U => actualRepresentativeTotal G ⁻¹' U

theorem normalDomain_isOpen (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ U : Set (TangentBundle (𝓡 4) (Completion.Ambient d)),
      IsOpen U → IsOpen (normalDomain G U) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro U hU
  exact hU.preimage (actualRepresentativeTotal_contMDiff G).continuous

theorem normalDomain_zero_mem (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ∀ (U : Set (TangentBundle (𝓡 4) (Completion.Ambient d)))
      (_hzero : ∀ a : Completion.Ambient d, TotalSpace.mk' (Model 4) a 0 ∈ U)
      (p : Completion.Surface d),
      zeroSection (Model 2) (ActualNormalQuotient G) p ∈ normalDomain G U := by
  letI := G.ambientCharts
  intro U hzero p
  change actualRepresentativeTotal G (zeroSection (Model 2) (ActualNormalQuotient G) p) ∈ U
  rw [actualRepresentativeTotal_zero]
  exact hzero (Completion.surfaceMap d p)

theorem normalMap_zero (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ∀ (A : TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d)
      (_hzero : ∀ a : Completion.Ambient d, A (TotalSpace.mk' (Model 4) a 0) = a)
      (p : Completion.Surface d),
      normalMap G A (zeroSection (Model 2) (ActualNormalQuotient G) p) =
        Completion.surfaceMap d p := by
  letI := G.ambientCharts
  intro A hzero p
  change A (actualRepresentativeTotal G (zeroSection (Model 2) (ActualNormalQuotient G) p)) = _
  rw [actualRepresentativeTotal_zero]
  exact hzero (Completion.surfaceMap d p)

theorem normalMap_contMDiffOn (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (A : TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d)
      (U : Set (TangentBundle (𝓡 4) (Completion.Ambient d))),
      ContMDiffOn (𝓡 4).tangent (𝓡 4) ∞ A U →
        ContMDiffOn IN (𝓡 4) ∞ (normalMap G A) (normalDomain G U) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro A U hA
  exact hA.comp (actualRepresentativeTotal_contMDiff G).contMDiffOn (fun _ hq => hq)

/-- This supplies the ORIGINAL closed-image restriction input to the qualified
noncompact shrinking theorem once A has its original zero values. -/
theorem normalMap_zeroRestriction_isClosedEmbedding (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := actualNormalTotalTopology G
    ∀ (A : TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d),
      (∀ a : Completion.Ambient d, A (TotalSpace.mk' (Model 4) a 0) = a) →
      IsClosedEmbedding ((actualNormalZeroImage G).domRestrict (normalMap G A)) := by
  letI := G.ambientCharts
  letI := actualNormalTotalTopology G
  intro A hzero
  exact actualNormalZeroRestriction_isClosedEmbedding G (normalMap G A)
    (normalMap_zero G A hzero)

/-- Every fixed normal ray eventually lies in the actual domain. This uses
only its literal image in one original ambient tangent fiber and openness. -/
theorem normalDomain_ray_mem_eventually (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (U : Set (TangentBundle (𝓡 4) (Completion.Ambient d))) (_hU : IsOpen U)
      (_hzero : ∀ a : Completion.Ambient d, TotalSpace.mk' (Model 4) a 0 ∈ U)
      (p : Completion.Surface d) (v : ActualNormalQuotient G p),
      ∀ᶠ a in 𝓝 (0 : ℝ), TotalSpace.mk' (Model 2) p (a • v) ∈ normalDomain G U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU hzero p v
  let w := actualNormalQuotientRepresentative G p v
  have hc : Continuous (fun a : ℝ =>
      TotalSpace.mk' (Model 4) (Completion.surfaceMap d p) (a • w)) :=
    (FiberBundle.totalSpaceMk_isInducing (Model 4)
      (TangentSpace (𝓡 4) : Completion.Ambient d → Type _)
      (Completion.surfaceMap d p)).continuous.comp
        (continuous_id.smul continuous_const)
  have hmem : TotalSpace.mk' (Model 4) (Completion.surfaceMap d p) ((0 : ℝ) • w) ∈ U := by
    rw [zero_smul]
    exact hzero (Completion.surfaceMap d p)
  filter_upwards [hc.continuousAt (hU.mem_nhds hmem)] with a ha
  change actualRepresentativeTotal G (TotalSpace.mk' (Model 2) p (a • v)) ∈ U
  rw [actualRepresentativeTotal_smul]
  exact ha

/-- The flow's actual vertical-ray derivative transfers to the SAME normal
representative. No derivative of an unrelated normal lift is substituted. -/
theorem normalMap_ray_hasDerivAt (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d)
      (_hRay : ∀ (a : Completion.Ambient d) (w : TangentSpace (𝓡 4) a),
        HasDerivAt (fun t : ℝ => extChartAt (𝓡 4) a
          (A (TotalSpace.mk' (Model 4) a (t • w))))
          (tangentCoordChange (𝓡 4) a a a w) 0)
      (p : Completion.Surface d) (v : ActualNormalQuotient G p),
      HasDerivAt (fun t : ℝ => extChartAt (𝓡 4) (Completion.surfaceMap d p)
        (normalMap G A (TotalSpace.mk' (Model 2) p (t • v))))
        (tangentCoordChange (𝓡 4) (Completion.surfaceMap d p)
          (Completion.surfaceMap d p) (Completion.surfaceMap d p)
          (actualNormalQuotientRepresentative G p v)) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro A hRay p v
  have he : (fun t : ℝ => extChartAt (𝓡 4) (Completion.surfaceMap d p)
      (normalMap G A (TotalSpace.mk' (Model 2) p (t • v)))) =
      fun t : ℝ => extChartAt (𝓡 4) (Completion.surfaceMap d p)
        (A (TotalSpace.mk' (Model 4) (Completion.surfaceMap d p)
          (t • actualNormalQuotientRepresentative G p v))) := by
    funext t
    change extChartAt (𝓡 4) (Completion.surfaceMap d p)
        (A (actualRepresentativeTotal G (TotalSpace.mk' (Model 2) p (t • v)))) = _
    rw [actualRepresentativeTotal_smul]
  rw [he]
  exact hRay (Completion.surfaceMap d p) (actualNormalQuotientRepresentative G p v)

end KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition

end

end
