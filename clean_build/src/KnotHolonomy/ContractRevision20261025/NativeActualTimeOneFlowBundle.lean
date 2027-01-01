import KnotHolonomy.ContractRevision20261025.NativeActualGeometryPrerequisitesBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
Exact three-body research assembly: VF004 (22), TimeOne002 (7), VerticalRay005 (3).
Every original post-import body and public namespace is retained byte-for-byte,
inside its own anonymous outer section. The actual prerequisite is the qualified
GeometryPrerequisites69 physical owner; the three leaves have no separate
qualified owners. Historical unqualified-dependency prose inside retained leaves
describes their authoring state. Current receipt bindings are in PROVENANCE001.
This assembly itself has not been run or qualified. It does not assert a full
total-space derivative, tubular map, or original prescribed-end agreement.
-/

/- Exact body 1: KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField. -/
section

/-!
Actual parameter-linear vector fields using the explicit candidate construction
of diagonal tangent transport, on the same given completed ambient manifold.
There is no assumed K, F, local addition, desired flow or tubular map.

For a genuine tangent parameter q=(p,v), the field at x is K(p,x)v.  Smooth
pullback input and lift maps connect the Hom-section smoothness to the
original tangent-bundle topology.  The ordinary vector field on TM x M is
(0,K(p,x)v); thus its parameter component is literally zero, while its
spatial component is linear in v and equals v at x=p.  Constant zero-parameter
curves and the exact time-scaling integral-curve relation are supplied on
their actual stated domains.

This does not construct the time-one local addition yet.  Comparing maximal
flows, proving the open time-one domain contains the whole zero section,
and differentiating the scaling identity remain subsequent duties.  A
generic chosen K and the current metric-orthogonal normal representative
also do not imply the original prescribed-end agreement.  The relative
end-compatible metric/representative/motion supplier remains separate.

The imported K33 is an explicitly UNQUALIFIED research dependency.  No
native invocation is authorized by this file or its blocked dependency plan.
No tangent/quotient norm or alternative topology is introduced.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport

/- Reuse the existing canonical pullback aliases only in this outer
section. Importing their owner does not export its local attributes. -/
attribute [local instance]
  firstTangentPullbackAddCommGroup secondTangentPullbackAddCommGroup
  firstTangentPullbackIsTopologicalAddGroup secondTangentPullbackIsTopologicalAddGroup
  firstTangentPullbackContinuousSMul secondTangentPullbackContinuousSMul

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.parameterBase,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.parameterBase_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.firstTangentInput,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.firstTangentInput_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.secondTangentLift,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.secondTangentLift_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualParameterizedVectorField,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualParameterizedVectorField_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualParameterizedVectorField_diagonal,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualParameterizedVectorField_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualParameterizedVectorField_smul,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualParameterizedVectorField_add,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualLiftedVectorField,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualLiftedVectorField_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualLiftedVectorField_first,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualLiftedVectorField_second,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualLiftedVectorField_zero_parameter,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualIntegralCurve_scaled_parameter,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualIntegralCurve_zero_parameter,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualLiftedIntegralCurve_zero_parameter,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualInitialState,
    `KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField.actualInitialState_contMDiff
  ] do
    if env.contains name then
      throwError "Actual parameter-linear vector-field declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField

section ActualPullbackMaps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The parameter base and the spatial point, with their original order. -/
def parameterBase (y : TangentBundle (𝓡 4) M × M) : M × M :=
  (y.1.proj, y.2)

theorem parameterBase_contMDiff :
    ContMDiff ((𝓡 4).tangent.prod (𝓡 4)) ((𝓡 4).prod (𝓡 4)) ∞
      (parameterBase (M := M)) :=
  ((Bundle.contMDiff_proj (TangentSpace (𝓡 4) : M → Type _)).comp
    contMDiff_fst).prodMk contMDiff_snd

/-- Put the original parameter vector in the FIRST tangent pullback.
This is a map of actual total spaces, not a new normed tangent model. -/
def firstTangentInput (y : TangentBundle (𝓡 4) M × M) :
    TotalSpace (Model 4) (firstTangentPullback (M := M)) :=
  TotalSpace.mk' (Model 4) (parameterBase y) y.1.2

theorem firstTangentInput_contMDiff :
    ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4)) ∞
      (firstTangentInput (M := M)) := by
  intro y
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨parameterBase_contMDiff.contMDiffAt, ?_⟩
  have hfst : ContMDiffAt ((𝓡 4).tangent.prod (𝓡 4)) (𝓡 4).tangent ∞
      (Prod.fst : TangentBundle (𝓡 4) M × M → TangentBundle (𝓡 4) M) y :=
    contMDiffAt_fst
  have hc := (Bundle.contMDiffAt_totalSpace.mp hfst).2
  change ContMDiffAt ((𝓡 4).tangent.prod (𝓡 4)) 𝓘(ℝ, Model 4) ∞
    (fun z : TangentBundle (𝓡 4) M × M =>
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) : M → Type _) y.1.proj z.1).2) y
  exact hc

/-- Forget the first base component in the SECOND tangent pullback. -/
def secondTangentLift (y : TotalSpace (Model 4) (secondTangentPullback (M := M))) :
    TangentBundle (𝓡 4) M :=
  TotalSpace.mk' (Model 4) y.proj.2 y.2

theorem secondTangentLift_contMDiff :
    ContMDiff (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4))
      (𝓡 4).tangent ∞ (secondTangentLift (M := M)) := by
  intro y
  have hid : ContMDiffAt (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4)) ∞
      (id : TotalSpace (Model 4) (secondTangentPullback (M := M)) →
        TotalSpace (Model 4) (secondTangentPullback (M := M))) y := contMDiffAt_id
  obtain ⟨hb, hc⟩ := Bundle.contMDiffAt_totalSpace.mp hid
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd.comp y hb, ?_⟩
  change ContMDiffAt (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4))
    𝓘(ℝ, Model 4) ∞
    (fun z : TotalSpace (Model 4) (secondTangentPullback (M := M)) =>
      (trivializationAt (Model 4) (secondTangentPullback (M := M)) y.proj z).2) y
  exact hc

end ActualPullbackMaps

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual field K(p,x)v, using the explicit choice in the K construction. -/
def actualParameterizedVectorField (G : Completion.Geometry d) :
    letI := G.ambientCharts
    TangentBundle (𝓡 4) (Completion.Ambient d) →
      (x : Completion.Ambient d) → TangentSpace (𝓡 4) x := by
  letI := G.ambientCharts
  exact fun q x => actualTangentTransport G q.proj x q.2

/-- Joint smoothness in the original tangent parameter AND spatial point. -/
theorem actualParameterizedVectorField_contMDiff (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).tangent.prod (𝓡 4)) (𝓡 4).tangent ∞
      (fun y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d =>
        TotalSpace.mk' (Model 4) y.2 (actualParameterizedVectorField G y.1 y.2)) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hK : ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d =>
        TotalSpace.mk' (E := TangentTransportFiber (M := Completion.Ambient d))
          (Model 4 →L[ℝ] Model 4) (parameterBase y)
          (actualTangentTransport G y.1.proj y.2)) :=
    (actualTangentTransport_contMDiff G).comp parameterBase_contMDiff
  have hv : ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4)) ∞
      (fun y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d =>
        TotalSpace.mk' (E := secondTangentPullback (M := Completion.Ambient d))
          (Model 4) (parameterBase y) (actualParameterizedVectorField G y.1 y.2)) :=
    hK.clm_bundle_apply firstTangentInput_contMDiff
  exact secondTangentLift_contMDiff.comp hv

theorem actualParameterizedVectorField_diagonal (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ∀ q : TangentBundle (𝓡 4) (Completion.Ambient d),
      actualParameterizedVectorField G q q.proj = q.2 := by
  letI := G.ambientCharts
  intro q
  exact actualTangentTransport_diagonal_apply G q.proj q.2

theorem actualParameterizedVectorField_zero (G : Completion.Geometry d)
    (p x : Completion.Ambient d) :
    letI := G.ambientCharts
    actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p 0) x = 0 := by
  letI := G.ambientCharts
  exact actualTangentTransport_zero G p x

theorem actualParameterizedVectorField_smul (G : Completion.Geometry d)
    (p x : Completion.Ambient d) (a : ℝ) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) p,
      actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p (a • v)) x =
        a • actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p v) x := by
  letI := G.ambientCharts
  intro v
  exact actualTangentTransport_smul G p x a v

theorem actualParameterizedVectorField_add (G : Completion.Geometry d)
    (p x : Completion.Ambient d) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) p,
      actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p (u + v)) x =
        actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p u) x +
          actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p v) x := by
  letI := G.ambientCharts
  intro u v
  exact map_add (actualTangentTransport G p x) u v

/-- An ordinary autonomous vector field on the original TM x M state space.
The first component is zero in T_q(TM), not an asserted parameter flow law. -/
def actualLiftedVectorField (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    (y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d) →
      TangentSpace ((𝓡 4).tangent.prod (𝓡 4)) y := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun y => (0, actualParameterizedVectorField G y.1 y.2)

theorem actualLiftedVectorField_contMDiff (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      ((𝓡 4).tangent.prod (𝓡 4)).tangent ∞
      (fun y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d =>
        TotalSpace.mk' ((Model 4 × Model 4) × Model 4) y (actualLiftedVectorField G y)) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hz : ContMDiff ((𝓡 4).tangent.prod (𝓡 4)) (𝓡 4).tangent.tangent ∞
      (fun y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d =>
        TotalSpace.mk' (Model 4 × Model 4) y.1
          (0 : TangentSpace (𝓡 4).tangent y.1)) :=
    (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡 4).tangent :
        TangentBundle (𝓡 4) (Completion.Ambient d) → Type _)).comp contMDiff_fst
  exact (contMDiff_equivTangentBundleProd_symm
    (I := (𝓡 4).tangent) (I' := 𝓡 4) (n := ∞)).comp
      (hz.prodMk (actualParameterizedVectorField_contMDiff G))

theorem actualLiftedVectorField_first (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d,
      (actualLiftedVectorField G y).1 = 0 := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro y
  rfl

theorem actualLiftedVectorField_second (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d,
      (actualLiftedVectorField G y).2 = actualParameterizedVectorField G y.1 y.2 := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro y
  rfl

theorem actualLiftedVectorField_zero_parameter (G : Completion.Geometry d)
    (p x : Completion.Ambient d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualLiftedVectorField G (TotalSpace.mk' (Model 4) p 0, x) = 0 := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (0, actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p 0) x) = (0, 0)
  rw [actualParameterizedVectorField_zero G p x]

/-- Exact reparameterization on the actual scaled time domain.  This does
not yet identify two chosen maximal flows or evaluate either outside its domain. -/
theorem actualIntegralCurve_scaled_parameter (G : Completion.Geometry d)
    (p : Completion.Ambient d) (a : ℝ) :
    letI := G.ambientCharts
    ∀ (v : TangentSpace (𝓡 4) p) (γ : ℝ → Completion.Ambient d) (s : Set ℝ),
      IsMIntegralCurveOn (I := 𝓡 4) γ
        (actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p v)) s →
      IsMIntegralCurveOn (I := 𝓡 4) (γ ∘ (· * a))
        (actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p (a • v)))
        {t | t * a ∈ s} := by
  letI := G.ambientCharts
  intro v γ s hγ
  have hfield : actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p (a • v)) =
      a • actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p v) := by
    funext x
    exact actualParameterizedVectorField_smul G p x a v
  rw [hfield]
  exact hγ.comp_mul a

theorem actualIntegralCurve_zero_parameter (G : Completion.Geometry d)
    (p x : Completion.Ambient d) :
    letI := G.ambientCharts
    IsMIntegralCurve (I := 𝓡 4) (fun _ : ℝ => x)
      (actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p 0)) := by
  letI := G.ambientCharts
  exact isMIntegralCurve_const (actualParameterizedVectorField_zero G p x)

theorem actualLiftedIntegralCurve_zero_parameter (G : Completion.Geometry d)
    (p x : Completion.Ambient d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsMIntegralCurve (I := (𝓡 4).tangent.prod (𝓡 4))
      (fun _ : ℝ => (TotalSpace.mk' (Model 4) p 0, x)) (actualLiftedVectorField G) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact isMIntegralCurve_const (actualLiftedVectorField_zero_parameter G p x)

/-- The genuine initial state for a later time-one flow, defined for every
original tangent parameter q and starting at its actual base point. -/
def actualInitialState (G : Completion.Geometry d) :
    letI := G.ambientCharts
    TangentBundle (𝓡 4) (Completion.Ambient d) →
      TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d := by
  letI := G.ambientCharts
  exact fun q => (q, q.proj)

theorem actualInitialState_contMDiff (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4).tangent ((𝓡 4).tangent.prod (𝓡 4)) ∞
      (actualInitialState G) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact contMDiff_id.prodMk
    (Bundle.contMDiff_proj (TangentSpace (𝓡 4) : Completion.Ambient d → Type _))

end KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField
end

end

/- Exact body 2: KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap. -/
section

/-!
The time-one map is chosen from the actual maximal integral curve of the
previously constructed lifted vector field W(q,x)=(0,K(q.proj,x)q.2), on the
same given ambient manifold. No flow or desired ambient map is an input.

The natural time-one domain is open, contains every actual zero tangent,
and the resulting map is smooth on that domain and takes 0_p to p. The
Hausdorff property needed for maximal-flow uniqueness is proved for the
original tangent total space from the actual base and trivializations;
no new total-space topology or norm on individual tangent spaces is added.

This source stops before the vertical derivative, parameter/scaling maximal
flow comparison, or a normal tubular embedding. The current generic K does
not satisfy the original prescribed-end conditions by this theorem. A
relative K and the final same metric/cone/end/connection/Raw compatibility
are still separate original obligations. The VF22 import is currently an
unqualified research dependency; native execution is blocked until the
parent binds genuine prerequisite artifacts and an explicit diagnostic.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold TauCeti
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap.actualAmbientTangentBundle_t2,
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap.actualTimeOneDomain,
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap.actualTimeOneDomain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap.actualTimeOneMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap.actualTimeOneMap_contMDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap.actualTimeOneDomain_zero_mem,
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap.actualTimeOneMap_zero
  ] do
    if env.contains name then
      throwError "Actual time-one map declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap

variable {K : Representative} {d : ImmersedDisk K}

/-- Distinct base points are separated by the actual bundle projection.
Over one base point, one genuine trivialization separates the two vectors.
This proves a property of the existing topology, not a replacement topology. -/
theorem actualAmbientTangentBundle_t2 (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    T2Space (TangentBundle (𝓡 4) (Completion.Ambient d)) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  apply t2Space_iff_disjoint_nhds.mpr
  intro u v huv
  by_cases hb : u.proj = v.proj
  · let e := trivializationAt (Model 4)
      (TangentSpace (𝓡 4) : Completion.Ambient d → Type _) u.proj
    have hu : u ∈ e.source :=
      e.mem_source.mpr (mem_baseSet_trivializationAt (Model 4)
        (TangentSpace (𝓡 4) : Completion.Ambient d → Type _) u.proj)
    have hv : v ∈ e.source := by
      apply e.mem_source.mpr
      rw [← hb]
      exact mem_baseSet_trivializationAt (Model 4)
        (TangentSpace (𝓡 4) : Completion.Ambient d → Type _) u.proj
    have he : e u ≠ e v := fun h => huv (e.injOn hu hv h)
    apply Filter.disjoint_of_map (f := e)
    exact (disjoint_nhds_nhds.mpr he).mono
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hu))
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hv))
  · apply Filter.disjoint_of_map (f := fun q :
      TangentBundle (𝓡 4) (Completion.Ambient d) => q.proj)
    exact (disjoint_nhds_nhds.mpr hb).mono
      ((FiberBundle.continuous_proj (Model 4)
        (TangentSpace (𝓡 4) : Completion.Ambient d → Type _)).continuousAt)
      ((FiberBundle.continuous_proj (Model 4)
        (TangentSpace (𝓡 4) : Completion.Ambient d → Type _)).continuousAt)

/-- Exactly the parameters whose actual lifted maximal flow exists at time 1. -/
def actualTimeOneDomain (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    Set (TangentBundle (𝓡 4) (Completion.Ambient d)) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact {q | (1 : ℝ) ∈ maximalIntegralCurveInterval
    (I := (𝓡 4).tangent.prod (𝓡 4))
    (actualLiftedVectorField G) (actualInitialState G q)}

theorem actualTimeOneDomain_isOpen (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsOpen (actualTimeOneDomain G) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := actualAmbientTangentBundle_t2 G
  have hW : ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      ((𝓡 4).tangent.prod (𝓡 4)).tangent 1
      (fun y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d =>
        TotalSpace.mk' ((Model 4 × Model 4) × Model 4) y
          (actualLiftedVectorField G y)) :=
    (actualLiftedVectorField_contMDiff G).of_le (by simp)
  have hflow := isOpen_maximalIntegralCurveFlowDomain
    (I := (𝓡 4).tangent.prod (𝓡 4)) hW
  change IsOpen ((fun q : TangentBundle (𝓡 4) (Completion.Ambient d) =>
    (actualInitialState G q, (1 : ℝ))) ⁻¹'
      maximalIntegralCurveFlowDomain (actualLiftedVectorField G))
  exact hflow.preimage
    ((actualInitialState_contMDiff G).continuous.prodMk continuous_const)

/-- Spatial component of the same actual lifted maximal flow. Its totalized
values outside actualTimeOneDomain are not given any flow interpretation. -/
def actualTimeOneMap (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => (maximalIntegralCurve
    (I := (𝓡 4).tangent.prod (𝓡 4))
    (actualLiftedVectorField G) (actualInitialState G q) 1).2

theorem actualTimeOneMap_contMDiffOn (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4).tangent (𝓡 4) ∞
      (actualTimeOneMap G) (actualTimeOneDomain G) := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := actualAmbientTangentBundle_t2 G
  have hflow := contMDiffOn_maximalIntegralCurve
    (I := (𝓡 4).tangent.prod (𝓡 4)) (n := (⊤ : ℕ∞)) (by simp)
      (actualLiftedVectorField_contMDiff G)
  have hi : ContMDiff (𝓡 4).tangent
      (((𝓡 4).tangent.prod (𝓡 4)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : TangentBundle (𝓡 4) (Completion.Ambient d) =>
        (actualInitialState G q, (1 : ℝ))) :=
    (actualInitialState_contMDiff G).prodMk contMDiff_const
  have hcomp := hflow.comp hi.contMDiffOn
    (show MapsTo (fun q : TangentBundle (𝓡 4) (Completion.Ambient d) =>
      (actualInitialState G q, (1 : ℝ))) (actualTimeOneDomain G)
        (maximalIntegralCurveFlowDomain (actualLiftedVectorField G)) from fun _ hq => hq)
  exact contMDiff_snd.comp_contMDiffOn hcomp

/-- A zero parameter gives the actual constant lifted integral curve on
(-1,2). Its existence implies membership at 1 in the maximal interval;
completeness of the vector field or a uniform radius is not required. -/
theorem actualTimeOneDomain_zero_mem (G : Completion.Geometry d)
    (p : Completion.Ambient d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    (TotalSpace.mk' (Model 4) p 0) ∈ actualTimeOneDomain G := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := actualAmbientTangentBundle_t2 G
  have hγ := (actualLiftedIntegralCurve_zero_parameter G p p).isMIntegralCurveOn
    (Ioo (-1 : ℝ) 2)
  change (1 : ℝ) ∈ maximalIntegralCurveInterval
    (I := (𝓡 4).tangent.prod (𝓡 4)) (actualLiftedVectorField G)
    (actualInitialState G (TotalSpace.mk' (Model 4) p 0))
  exact hγ.subset_maximalIntegralCurveInterval
    (by constructor <;> norm_num) rfl (by constructor <;> norm_num)

/-- Maximal-flow uniqueness on the true interval identifies this value
with the actual constant curve, proving the same original base point. -/
theorem actualTimeOneMap_zero (G : Completion.Geometry d)
    (p : Completion.Ambient d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualTimeOneMap G (TotalSpace.mk' (Model 4) p 0) = p := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := actualAmbientTangentBundle_t2 G
  have hW : ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      ((𝓡 4).tangent.prod (𝓡 4)).tangent 1
      (fun y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d =>
        TotalSpace.mk' ((Model 4 × Model 4) × Model 4) y
          (actualLiftedVectorField G y)) :=
    (actualLiftedVectorField_contMDiff G).of_le (by simp)
  have hγ := (actualLiftedIntegralCurve_zero_parameter G p p).isMIntegralCurveOn
    (Ioo (-1 : ℝ) 2)
  have he := hγ.eqOn_maximalIntegralCurve hW
    (by constructor <;> norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2)
    (rfl : (fun _ : ℝ => (TotalSpace.mk' (Model 4) p 0, p)) 0 =
      actualInitialState G (TotalSpace.mk' (Model 4) p 0))
    (by constructor <;> norm_num : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2)
  exact congrArg Prod.snd he

end KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap
end

end

/- Exact body 3: KnotHolonomy.ContractRevision20261025.NativeActualTimeOneVerticalRay. -/
section

/-!
A local, actual scaling comparison for the already defined time-one map.
For every original tangent vector v at p, local existence supplies a genuine
curve gamma of V_(p,v). For small a, the curve ((p,a*v),gamma(t*a)) is a
curve of the SAME lifted vector field on the fixed ODE interval (-2,2).
Maximal-flow uniqueness therefore gives A(p,a*v)=gamma(a) near a=0.

The resulting chart derivative is the actual coordinate representation of
v at p. No complete vector field, uniform radius, global maximal-interval
scaling equality, parameter-preservation premise, desired map, or flow is
assumed. The ODE interval here is unrelated to the original geometric end
time. No norm or alternative topology is installed on a tangent fiber.

This source supplies the vertical ray comparison, not the full differential
of the total-space map, an inverse-function application, a tubular map, or
the original relative-end compatibility. VF22 and TimeOne7 remain research
dependencies awaiting native checks; no native run is authorized here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold TauCeti
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261025.NativeActualParameterLinearVectorField
open KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneVerticalRay.actualIntegralCurve_lifted_parameter,
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneVerticalRay.exists_actualTimeOneMap_ray_germ,
    `KnotHolonomy.ContractRevision20261025.NativeActualTimeOneVerticalRay.actualTimeOneMap_ray_hasDerivAt
  ] do
    if env.contains name then
      throwError "Actual time-one vertical-ray declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualTimeOneVerticalRay

variable {K : Representative} {d : ImmersedDisk K}

/-- Pair a genuine spatial integral curve with its fixed actual parameter.
The derivative is exactly (0,V_q), with the original product tangent space. -/
theorem actualIntegralCurve_lifted_parameter (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : TangentBundle (𝓡 4) (Completion.Ambient d))
      (γ : ℝ → Completion.Ambient d) (s : Set ℝ),
      IsMIntegralCurveOn (I := 𝓡 4) γ (actualParameterizedVectorField G q) s →
      IsMIntegralCurveOn (I := (𝓡 4).tangent.prod (𝓡 4))
        (fun t => (q, γ t)) (actualLiftedVectorField G) s := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q γ s hγ t ht
  have hc := hasMFDerivWithinAt_const
    (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 4).tangent) q s t
  have hp := hc.prodMk (hγ t ht)
  apply hp.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) t r) •
      actualParameterizedVectorField G q (γ t)) =
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t r) •
      (0 : TangentSpace (𝓡 4).tangent q),
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) t r) •
        actualParameterizedVectorField G q (γ t))
  rw [smul_zero]

/-- Local ODE existence and uniqueness identify the actual time-one value
along every tangent ray. Domain membership is proved at the same time, so
the totalized maximal curve is never interpreted at a junk value. -/
theorem exists_actualTimeOneMap_ray_germ (G : Completion.Geometry d)
    (p : Completion.Ambient d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) p,
      ∃ γ : ℝ → Completion.Ambient d,
        γ 0 = p ∧
        IsMIntegralCurveAt (I := 𝓡 4) γ
          (actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p v)) 0 ∧
        ∀ᶠ a in 𝓝 (0 : ℝ),
          TotalSpace.mk' (Model 4) p (a • v) ∈ actualTimeOneDomain G ∧
          actualTimeOneMap G (TotalSpace.mk' (Model 4) p (a • v)) = γ a := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := actualAmbientTangentBundle_t2 G
  intro v
  let q := TotalSpace.mk' (Model 4) p v
  have hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun x : Completion.Ambient d =>
        TotalSpace.mk' (Model 4) x (actualParameterizedVectorField G q x)) :=
    (actualParameterizedVectorField_contMDiff G).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hv1 : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      (fun x : Completion.Ambient d =>
        TotalSpace.mk' (Model 4) x (actualParameterizedVectorField G q x)) :=
    hv.of_le (by simp)
  obtain ⟨γ, hγ0, hγ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
      (I := 𝓡 4) (t₀ := (0 : ℝ)) (x₀ := p) hv1.contMDiffAt
  obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.mp hγ
  have hW : ContMDiff ((𝓡 4).tangent.prod (𝓡 4))
      ((𝓡 4).tangent.prod (𝓡 4)).tangent 1
      (fun y : TangentBundle (𝓡 4) (Completion.Ambient d) × Completion.Ambient d =>
        TotalSpace.mk' ((Model 4 × Model 4) × Model 4) y
          (actualLiftedVectorField G y)) :=
    (actualLiftedVectorField_contMDiff G).of_le (by simp)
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
  have hscaled : IsMIntegralCurveOn (I := 𝓡 4) (γ ∘ (· * a))
      (actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p (a • v)))
      (Ioo (-2 : ℝ) 2) :=
    (actualIntegralCurve_scaled_parameter G p a v γ (Metric.ball 0 ε) hγε).mono hs
  have hlift := actualIntegralCurve_lifted_parameter G
    (TotalSpace.mk' (Model 4) p (a • v)) (γ ∘ (· * a)) (Ioo (-2 : ℝ) 2) hscaled
  have h0 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have hstart :
      (fun t : ℝ => (TotalSpace.mk' (Model 4) p (a • v), (γ ∘ (· * a)) t)) 0 =
        actualInitialState G (TotalSpace.mk' (Model 4) p (a • v)) := by
    change (TotalSpace.mk' (Model 4) p (a • v), γ (0 * a)) =
      (TotalSpace.mk' (Model 4) p (a • v), p)
    rw [zero_mul, hγ0]
  constructor
  · exact hlift.subset_maximalIntegralCurveInterval h0 hstart h1
  · have he := hlift.eqOn_maximalIntegralCurve hW h0 hstart h1
    have he' := congrArg Prod.snd he
    change actualTimeOneMap G (TotalSpace.mk' (Model 4) p (a • v)) = γ (1 * a) at he'
    simpa only [one_mul] using he'

/-- The genuine ray derivative of A at 0_p, written in the fixed original
ambient chart at p. The displayed tangentCoordChange is the original
coordinate representation of the SAME v; no cross-point transport or
replacement norm is inserted. The full total-space differential remains
a separate subsequent conclusion. -/
theorem actualTimeOneMap_ray_hasDerivAt (G : Completion.Geometry d)
    (p : Completion.Ambient d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) p,
      HasDerivAt
        (fun a : ℝ => extChartAt (𝓡 4) p
          (actualTimeOneMap G (TotalSpace.mk' (Model 4) p (a • v))))
        (tangentCoordChange (𝓡 4) p p p v) 0 := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  obtain ⟨γ, hγ0, hγ, hsame⟩ := exists_actualTimeOneMap_ray_germ G p v
  have hd := Filter.Eventually.self_of_nhds (x := (0 : ℝ)) hγ.eventually_hasDerivAt
  rw [hγ0] at hd
  have hv : actualParameterizedVectorField G (TotalSpace.mk' (Model 4) p v) p = v :=
    actualParameterizedVectorField_diagonal G (TotalSpace.mk' (Model 4) p v)
  rw [hv] at hd
  apply hd.congr_of_eventuallyEq
  exact hsame.mono fun a ha => congrArg (extChartAt (𝓡 4) p) ha.2

end KnotHolonomy.ContractRevision20261025.NativeActualTimeOneVerticalRay
end

end
