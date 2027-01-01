import KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndPrerequisitesBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import KnotHolonomy.ContractRevision20261025.NativeActualGeometryPrerequisitesBundle
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
Exact assembly of three unchanged research bodies: actual source-product
transport8, its fixed-trivialization coefficient supplier2, and the actual
whole-seam tangent Hom transport10. All original statements, proof bodies,
absence guards, namespaces, options, and local attributes remain unchanged.
Only internal leaf imports are removed and outer anonymous scopes added.
The genuine70 and genuine69 physical owners supply all existing geometry;
the three new research leaves are not separate qualification owners.
This is a local prescribed transport supplier. No global relative K,
prescribed end flow, relative normal lift, cone identity or joint Raw follows
from this assembly. The entire twenty-root body is still unexecuted.
-/

/- Exact complete post-import component 1: 8 original roots. -/
section

/-!
The actual product transport on the original circle/normal/open-time source.
The circle and time factors are their actual geometric coordinate transports.
The normal factor uses only the canonical tangent conversion of the original
normal vector space. The product tangent-bundle maps below are the existing
canonical equivalences whose smoothness is already proved in mathlib.

This is a source-side supplier. No ambient end Hom-section, relative gluing,
flow end agreement, original cone metric, or joint Raw is asserted here.
The combined70 physical import is a research dependency until genuinely
qualified.  Its original circle8 and open-time15 namespaces are consumed
without redeclaring any of their public names.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport
open KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport

attribute [local instance] Complex.finrank_real_complex_fact
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport.normalSpaceTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport.normalSpaceTransport_evaluation_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport.tubeSourceTimeTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport.tubeSourceTimeTransport_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport.tubeSourceTimeTransport_self,
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport.tubeSourceTimeTransport_comp,
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport.tubeSourceTimeTransport_normal,
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport.tubeSourceTimeTransport_evaluation_contMDiff
  ] do
    if env.contains name then
      throwError "Actual original tube-source transport declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport

/-- Translation transport in the original normal vector space, with both
canonical vector-space tangent conversions explicit. -/
def normalSpaceTransport (v w : N2) :
    TangentSpace 𝓘(ℝ, N2) v ≃L[ℝ] TangentSpace 𝓘(ℝ, N2) w :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm

theorem normalSpaceTransport_evaluation_contMDiff :
    ContMDiff (𝓘(ℝ, N2).tangent.prod 𝓘(ℝ, N2)) 𝓘(ℝ, N2).tangent ∞
      (fun z : TangentBundle 𝓘(ℝ, N2) N2 × N2 =>
        TotalSpace.mk' N2 z.2 (normalSpaceTransport z.1.proj z.2 z.1.2)) := by
  have hs : ContMDiff (𝓘(ℝ, N2).tangent.prod 𝓘(ℝ, N2)) 𝓘(ℝ, N2) ∞
      (fun z : TangentBundle 𝓘(ℝ, N2) N2 × N2 =>
        NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.proj z.1.2) :=
    (contMDiff_snd_tangentBundle_modelSpace N2 𝓘(ℝ, N2) (n := ∞)).comp contMDiff_fst
  have hp : ContMDiff (𝓘(ℝ, N2).tangent.prod 𝓘(ℝ, N2))
      (𝓘(ℝ, N2).prod 𝓘(ℝ, N2)) ∞
      (fun z : TangentBundle 𝓘(ℝ, N2) N2 × N2 =>
        (z.2, NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.proj z.1.2)) :=
    contMDiff_snd.prodMk hs
  have hp' : ContMDiff (𝓘(ℝ, N2).tangent.prod 𝓘(ℝ, N2))
      𝓘(ℝ, N2).tangent ∞
      (fun z : TangentBundle 𝓘(ℝ, N2) N2 × N2 =>
        (show ModelProd N2 N2 from
          (z.2, NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.proj z.1.2))) := by
    simp_rw +instances [chartedSpaceSelf_prod] at hp
    exact hp
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
    (I := 𝓘(ℝ, N2)) (n := ∞)).comp hp'

/-- Product in the unchanged circle/normal/time order. -/
def tubeSourceTimeTransport (S : TopologicalSpace.Opens ℝ) (p q : Source × S) :
    TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) p ≃L[ℝ]
      TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) q :=
  ((circleTangentTransportEquiv p.1.1 q.1.1).prodCongr
    (normalSpaceTransport p.1.2 q.1.2)).prodCongr
      (openTimeTangentTransportEquiv S p.2 q.2)

theorem tubeSourceTimeTransport_apply (S : TopologicalSpace.Opens ℝ) (p q : Source × S)
    (u : TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) p) :
    tubeSourceTimeTransport S p q u =
      ((circleTangentTransport p.1.1 q.1.1 u.1.1,
        normalSpaceTransport p.1.2 q.1.2 u.1.2),
        openTimeTangentTransport S p.2 q.2 u.2) := rfl

theorem tubeSourceTimeTransport_self (S : TopologicalSpace.Opens ℝ) (p : Source × S) :
    tubeSourceTimeTransport S p p =
      ContinuousLinearEquiv.refl ℝ (TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) p) := by
  apply ContinuousLinearEquiv.ext
  funext u
  apply Prod.ext
  · apply Prod.ext
    · exact DFunLike.congr_fun (circleTangentTransport_self p.1.1) u.1.1
    · exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1.2).symm_apply_apply u.1.2
  · exact DFunLike.congr_fun (openTimeTangentTransport_self S p.2) u.2

theorem tubeSourceTimeTransport_comp (S : TopologicalSpace.Opens ℝ)
    (p q r : Source × S) :
    (tubeSourceTimeTransport S p q).trans (tubeSourceTimeTransport S q r) =
      tubeSourceTimeTransport S p r := by
  apply ContinuousLinearEquiv.ext
  funext u
  apply Prod.ext
  · apply Prod.ext
    · exact DFunLike.congr_fun
        (circleTangentTransport_comp p.1.1 q.1.1 r.1.1) u.1.1
    · change (NormedSpace.fromTangentSpace (𝕜 := ℝ) r.1.2).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.2
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.2).symm
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1.2 u.1.2))) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) r.1.2).symm
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1.2 u.1.2)
      rw [ContinuousLinearEquiv.apply_symm_apply]
  · exact DFunLike.congr_fun (openTimeTangentTransport_comp S p.2 q.2 r.2) u.2

/-- An original pure normal velocity retains its original normal-vector
value and its zero circle/time components at every target source point. -/
theorem tubeSourceTimeTransport_normal (S : TopologicalSpace.Opens ℝ)
    (p q : Source × S) (v : N2) :
    tubeSourceTimeTransport S p q
      ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1.2).symm v), 0) =
      ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.2).symm v), 0) := by
  rw [tubeSourceTimeTransport_apply]
  apply Prod.ext
  · apply Prod.ext
    · exact map_zero (circleTangentTransport p.1.1 q.1.1)
    · change (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.2).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1.2
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1.2).symm v)) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
  · exact map_zero (openTimeTangentTransport S p.2 q.2)

/-- Smooth actual tangent evaluation on the full original product source.
The standard tangent-of-product equivalences are composed with the three
actual factor evaluations; no product tangent topology is redefined. -/
theorem tubeSourceTimeTransport_evaluation_contMDiff (S : TopologicalSpace.Opens ℝ) :
    ContMDiff ((sourceModel.prod 𝓘(ℝ, ℝ)).tangent.prod
      (sourceModel.prod 𝓘(ℝ, ℝ))) (sourceModel.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun z : TangentBundle (sourceModel.prod 𝓘(ℝ, ℝ)) (Source × S) × (Source × S) =>
        TotalSpace.mk' ((EuclideanSpace ℝ (Fin 1) × N2) × ℝ) z.2
          (tubeSourceTimeTransport S z.1.proj z.2 z.1.2)) := by
  let I := sourceModel.prod 𝓘(ℝ, ℝ)
  let D := I.tangent.prod I
  have hsplit : ContMDiff D (sourceModel.tangent.prod 𝓘(ℝ, ℝ).tangent) ∞
      (fun z : TangentBundle I (Source × S) × (Source × S) =>
        equivTangentBundleProd sourceModel Source 𝓘(ℝ, ℝ) S z.1) :=
    (contMDiff_equivTangentBundleProd (I := sourceModel) (M := Source)
      (I' := 𝓘(ℝ, ℝ)) (M' := S) (n := ∞)).comp contMDiff_fst
  have hspatial : ContMDiff D ((𝓡 1).tangent.prod 𝓘(ℝ, N2).tangent) ∞
      (fun z : TangentBundle I (Source × S) × (Source × S) =>
        equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, N2) N2
          (equivTangentBundleProd sourceModel Source 𝓘(ℝ, ℝ) S z.1).1) :=
    (contMDiff_equivTangentBundleProd (I := 𝓡 1) (M := Circle)
      (I' := 𝓘(ℝ, N2)) (M' := N2) (n := ∞)).comp hsplit.fst
  have hc : ContMDiff D ((𝓡 1).tangent.prod (𝓡 1)) ∞
      (fun z : TangentBundle I (Source × S) × (Source × S) =>
        ((TotalSpace.mk' (E := (TangentSpace (𝓡 1) : Circle → Type _))
          (EuclideanSpace ℝ (Fin 1)) z.1.proj.1.1 z.1.2.1.1), z.2.1.1)) :=
    hspatial.fst.prodMk contMDiff_snd.fst.fst
  have hn : ContMDiff D (𝓘(ℝ, N2).tangent.prod 𝓘(ℝ, N2)) ∞
      (fun z : TangentBundle I (Source × S) × (Source × S) =>
        ((TotalSpace.mk' (E := (TangentSpace 𝓘(ℝ, N2) : N2 → Type _))
          N2 z.1.proj.1.2 z.1.2.1.2), z.2.1.2)) :=
    hspatial.snd.prodMk contMDiff_snd.fst.snd
  have ht : ContMDiff D (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : TangentBundle I (Source × S) × (Source × S) =>
        ((TotalSpace.mk' (E := (TangentSpace 𝓘(ℝ, ℝ) : S → Type _))
          ℝ z.1.proj.2 z.1.2.2), z.2.2)) :=
    hsplit.snd.prodMk contMDiff_snd.snd
  have hce := circleTangentTransport_evaluation_contMDiff.comp hc
  have hne := normalSpaceTransport_evaluation_contMDiff.comp hn
  have hte := (openTimeTangentTransport_evaluation_contMDiff S).comp ht
  have hspe := (contMDiff_equivTangentBundleProd_symm (I := 𝓡 1) (M := Circle)
    (I' := 𝓘(ℝ, N2)) (M' := N2) (n := ∞)).comp (hce.prodMk hne)
  exact (contMDiff_equivTangentBundleProd_symm (I := sourceModel) (M := Source)
    (I' := 𝓘(ℝ, ℝ)) (M' := S) (n := ∞)).comp (hspe.prodMk hte)

end KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport
end

end

/- Exact complete post-import component 2: 2 original roots. -/
section

/-!
The actual source-product transport has smooth coefficients in the ORIGINAL
tangent trivializations at any two source points.  The first lemma lifts the
existing finite-dimensional CLM evaluation criterion through an actual source
chart.  The second applies it to the already explicit circle/normal/time
transport: a fixed model vector is lifted by the actual source trivialization,
transported by the actual smooth evaluation, and read in the actual target
trivialization.

Only the fixed model space has a norm.  Neither an actual tangent fiber nor
an original quotient receives a norm or a replacement topology.  The final
statement is the coordinate part needed for the standard Hom-bundle
smoothness criterion; no ambient end transport or relative K is asserted.
Both source-product8 and physical70 remain pending genuine dependencies.
This candidate is outside the fixed Source020 selection.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport

attribute [local instance] Complex.finrank_real_complex_fact
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeTransportCoefficients.contMDiffAt_clm_of_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualTubeTransportCoefficients.tubeSourceTimeTransport_inCoordinates_contMDiffAt
  ] do
    if env.contains name then
      throwError "Actual tube-transport coefficient declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualTubeTransportCoefficients

/-- A finite-dimensional MODEL-valued CLM family is smooth at a manifold
point when all its fixed-model-vector evaluations are smooth there. -/
theorem contMDiffAt_clm_of_apply
    {E H M F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {n : WithTop ℕ∞} {A : M → F₁ →L[ℝ] F₂} {x : M}
    (h : ∀ v : F₁, ContMDiffAt I 𝓘(ℝ, F₂) n (fun y => A y v) x) :
    ContMDiffAt I 𝓘(ℝ, F₁ →L[ℝ] F₂) n A x := by
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  have hv := h v
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hv
  exact hv

/-- Smooth coefficients of the ACTUAL circle/normal/time transport in the
actual tangent trivializations.  This is a conclusion from the explicit
transport, with no smooth-coefficient or desired-compatibility input. -/
theorem tubeSourceTimeTransport_inCoordinates_contMDiffAt
    (S : TopologicalSpace.Opens ℝ) (z₀ : (Source × S) × (Source × S)) :
    ContMDiffAt ((sourceModel.prod 𝓘(ℝ, ℝ)).prod
      (sourceModel.prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, ((EuclideanSpace ℝ (Fin 1) × N2) × ℝ) →L[ℝ]
        ((EuclideanSpace ℝ (Fin 1) × N2) × ℝ)) ∞
      (fun z : (Source × S) × (Source × S) =>
        ContinuousLinearMap.inCoordinates
          ((EuclideanSpace ℝ (Fin 1) × N2) × ℝ)
          (TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) : Source × S → Type _)
          ((EuclideanSpace ℝ (Fin 1) × N2) × ℝ)
          (TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) : Source × S → Type _)
          z₀.1 z.1 z₀.2 z.2
          (tubeSourceTimeTransport S z.1 z.2).toContinuousLinearMap) z₀ := by
  let I := sourceModel.prod 𝓘(ℝ, ℝ)
  let F := (EuclideanSpace ℝ (Fin 1) × N2) × ℝ
  let M := Source × S
  let e₁ := trivializationAt F (TangentSpace I : M → Type _) z₀.1
  let e₂ := trivializationAt F (TangentSpace I : M → Type _) z₀.2
  have hp : z₀.1 ∈ e₁.baseSet := mem_baseSet_trivializationAt F (TangentSpace I) z₀.1
  have hq : z₀.2 ∈ e₂.baseSet := mem_baseSet_trivializationAt F (TangentSpace I) z₀.2
  have hpn : ∀ᶠ z : M × M in 𝓝 z₀, z.1 ∈ e₁.baseSet :=
    continuousAt_fst.preimage_mem_nhds (e₁.open_baseSet.mem_nhds hp)
  have hqn : ∀ᶠ z : M × M in 𝓝 z₀, z.2 ∈ e₂.baseSet :=
    continuousAt_snd.preimage_mem_nhds (e₂.open_baseSet.mem_nhds hq)
  apply contMDiffAt_clm_of_apply
  intro v
  have hpair : ContMDiffAt (I.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × M => (z.1, v)) z₀ :=
    contMDiffAt_fst.prodMk contMDiffAt_const
  have hi : ContMDiffAt (I.prod 𝓘(ℝ, F)) I.tangent ∞
      e₁.toOpenPartialHomeomorph.symm (z₀.1, v) :=
    (e₁.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt
      (e₁.open_target.mem_nhds (e₁.mem_target.mpr hp))
  have hseed : ContMDiffAt (I.prod I) I.tangent ∞
      (fun z : M × M => TotalSpace.mk' F z.1 (e₁.symmL ℝ z.1 v)) z₀ := by
    refine (hi.comp z₀ hpair).congr_of_eventuallyEq ?_
    filter_upwards [hpn] with z hz
    change TotalSpace.mk' F z.1 (e₁.symmL ℝ z.1 v) =
      e₁.toOpenPartialHomeomorph.symm (z.1, v)
    rw [e₁.symmL_apply hz]
    exact e₁.mk_symm hz v
  let output : M × M → TangentBundle I M := fun z =>
    TotalSpace.mk' F z.2 (tubeSourceTimeTransport S z.1 z.2 (e₁.symmL ℝ z.1 v))
  have hout : ContMDiffAt (I.prod I) I.tangent ∞ output z₀ := by
    exact (tubeSourceTimeTransport_evaluation_contMDiff S).contMDiffAt.comp z₀
      (hseed.prodMk contMDiffAt_snd)
  have hmem : output z₀ ∈ e₂.source := e₂.mem_source.mpr hq
  have he : ContMDiffAt I.tangent (I.prod 𝓘(ℝ, F)) ∞ e₂ (output z₀) :=
    (e₂.contMDiffOn (IB := I) (n := ∞)).contMDiffAt
      (e₂.open_source.mem_nhds hmem)
  have hread : ContMDiffAt (I.prod I) 𝓘(ℝ, F) ∞
      (fun z : M × M => (e₂ (output z)).2) z₀ := (he.comp z₀ hout).snd
  refine hread.congr_of_eventuallyEq ?_
  filter_upwards [hqn] with z hz
  change e₂.continuousLinearMapAt ℝ z.2
      (tubeSourceTimeTransport S z.1 z.2 (e₁.symmL ℝ z.1 v)) =
    (e₂ (TotalSpace.mk' F z.2
      (tubeSourceTimeTransport S z.1 z.2 (e₁.symmL ℝ z.1 v)))).2
  exact e₂.continuousLinearMapAt_apply_of_mem (R := ℝ) hz _

end KnotHolonomy.ContractRevision20261025.NativeActualTubeTransportCoefficients
end

end

/- Exact complete post-import component 3: 10 original roots. -/
section

/-!
The actual end transport on the whole ORIGINAL seam-tube target.  Write H
for the already constructed wholeSeamTubeHomeomorph and D_p=d(H.symm)_p.
The displayed totalized continuous-linear map is

             D_x.inverse o T(H.symm p,H.symm x) o D_p.

Only on H.target are the inverse derivatives asserted to be genuine
inverses.  There they come from the actual smooth partial diffeomorphism,
and this transport is diagonal identity and respects the original pure
normal source velocities.  Its Hom-section smoothness is proved through
the actual tangent trivializations: inverse(B_x) o T_coordinates o B_p.
All inversions used in smooth calculus occur between the fixed canonical
model spaces; no actual tangent or quotient norm/topology is introduced.

This constructs the local prescribed transport, not the global relative
transport.  Closed-end constraints and diagonal constraints must still be
glued, and compatibility of the actual normal lift with prescribed end
motion must still be supplied.  No desired K, flow, end equality or tube is
assumed.  This fresh research source is outside Source020 and is unexecuted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold ContinuousLinearMap
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.ContractRevision20261025.NativeActualDiagonalTangentTransport
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualTubeSourceTangentTransport
open KnotHolonomy.ContractRevision20261025.NativeActualTubeTransportCoefficients

attribute [local instance] Complex.finrank_real_complex_fact
attribute [local instance]
  firstTangentPullbackAddCommGroup secondTangentPullbackAddCommGroup
  firstTangentPullbackIsTopologicalAddGroup secondTangentPullbackIsTopologicalAddGroup
  firstTangentPullbackContinuousSMul secondTangentPullbackContinuousSMul
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "F4" => (EuclideanSpace ℝ (Fin 1) × N2) × ℝ

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamInverse_isLocalDiffeomorphAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamInverseDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamInverseDerivative_isInvertible,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamTransport_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamTransport_self,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamTransport_comp,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamTransport_normal,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamTransport_coefficients_contMDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport.wholeSeamTransport_contMDiffOn
  ] do
    if env.contains name then
      throwError "Actual whole-seam tangent-transport declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual inverse of the supplied partial diffeomorphism; no new IFT. -/
theorem wholeSeamInverse_isLocalDiffeomorphAt (G : Geometry d) (side : Bool)
    (p : Ambient d) (hp : p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsLocalDiffeomorphAt (𝓡 4) wholeSeamTubeModel ∞
      (wholeSeamTubeHomeomorph G side).symm p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := wholeSeamTubeHomeomorph G side
  let Φ : PartialDiffeomorph wholeSeamTubeModel (𝓡 4)
      (Source × SeamTime d) (Ambient d) ∞ :=
    { H.toPartialEquiv with
      open_source := H.open_source
      open_target := H.open_target
      contMDiffOn_toFun := (wholeSeamTubeMap_contMDiff G side).contMDiffOn
      contMDiffOn_invFun := wholeSeamTubeHomeomorph_symm_contMDiffOn G side }
  exact ⟨Φ.symm, hp, fun _ _ => rfl⟩

/-- Exact inverse-chart derivative into its exact original source tangent. -/
def wholeSeamInverseDerivative (G : Geometry d) (side : Bool) (p : Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) p →L[ℝ]
      TangentSpace wholeSeamTubeModel ((wholeSeamTubeHomeomorph G side).symm p) := by
  letI := G.ambientCharts
  exact mfderiv (𝓡 4) wholeSeamTubeModel (wholeSeamTubeHomeomorph G side).symm p

theorem wholeSeamInverseDerivative_isInvertible (G : Geometry d) (side : Bool)
    (p : Ambient d) (hp : p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (wholeSeamInverseDerivative G side p).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (wholeSeamInverse_isLocalDiffeomorphAt G side p hp).isInvertible_mfderiv
    (by simp)

/-- Actual totalized formula. The theorems using genuine inverse behavior
below always restrict the appropriate points to the true H.target. -/
def wholeSeamTransport (G : Geometry d) (side : Bool) (p x : Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) x := by
  letI := G.ambientCharts
  exact (wholeSeamInverseDerivative G side x).inverse.comp
    ((tubeSourceTimeTransport (seamTimeOpen d)
      ((wholeSeamTubeHomeomorph G side).symm p)
      ((wholeSeamTubeHomeomorph G side).symm x)).toContinuousLinearMap.comp
        (wholeSeamInverseDerivative G side p))

theorem wholeSeamTransport_apply (G : Geometry d) (side : Bool) (p x : Ambient d) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) p,
      wholeSeamTransport G side p x v =
        (wholeSeamInverseDerivative G side x).inverse
          (tubeSourceTimeTransport (seamTimeOpen d)
            ((wholeSeamTubeHomeomorph G side).symm p)
            ((wholeSeamTubeHomeomorph G side).symm x)
            (wholeSeamInverseDerivative G side p v)) := by
  letI := G.ambientCharts
  intro v
  rfl

theorem wholeSeamTransport_self (G : Geometry d) (side : Bool)
    (p : Ambient d) (hp : p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    wholeSeamTransport G side p p = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply ContinuousLinearMap.ext
  intro v
  rw [wholeSeamTransport_apply, tubeSourceTimeTransport_self]
  exact (wholeSeamInverseDerivative_isInvertible G side p hp).inverse_apply_self v

/-- The middle original inverse derivative cancels; no foreign point cast. -/
theorem wholeSeamTransport_comp (G : Geometry d) (side : Bool)
    (p x y : Ambient d) (hx : x ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (wholeSeamTransport G side x y).comp (wholeSeamTransport G side p x) =
      wholeSeamTransport G side p y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, wholeSeamTransport_apply]
  rw [(wholeSeamInverseDerivative_isInvertible G side x hx).self_apply_inverse]
  exact congrArg ((wholeSeamInverseDerivative G side y).inverse)
    (DFunLike.congr_fun (tubeSourceTimeTransport_comp (seamTimeOpen d)
      ((wholeSeamTubeHomeomorph G side).symm p)
      ((wholeSeamTubeHomeomorph G side).symm x)
      ((wholeSeamTubeHomeomorph G side).symm y))
      (wholeSeamInverseDerivative G side p v))

/-- Original pure normal source velocities retain their value.  The source
and target inverse derivatives keep the actual ambient tangent types. -/
theorem wholeSeamTransport_normal (G : Geometry d) (side : Bool)
    (p x : Ambient d) (hp : p ∈ (wholeSeamTubeHomeomorph G side).target) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    wholeSeamTransport G side p x
      ((wholeSeamInverseDerivative G side p).inverse
        ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          ((wholeSeamTubeHomeomorph G side).symm p).1.2).symm v), 0)) =
      (wholeSeamInverseDerivative G side x).inverse
        ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          ((wholeSeamTubeHomeomorph G side).symm x).1.2).symm v), 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [wholeSeamTransport_apply,
    (wholeSeamInverseDerivative_isInvertible G side p hp).self_apply_inverse,
    tubeSourceTimeTransport_normal]

/-- Actual fixed-model coefficients on the genuine pair of seam targets.
The only inverse-function calculus is on canonical normed MODEL spaces. -/
theorem wholeSeamTransport_coefficients_contMDiffAt (G : Geometry d) (side : Bool)
    (z₀ : Ambient d × Ambient d)
    (hp₀ : z₀.1 ∈ (wholeSeamTubeHomeomorph G side).target)
    (hx₀ : z₀.2 ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Model 4 →L[ℝ] Model 4) ∞
      (fun z : Ambient d × Ambient d =>
        ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
          (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
          z₀.1 z.1 z₀.2 z.2 (wholeSeamTransport G side z.1 z.2)) z₀ := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := wholeSeamTubeHomeomorph G side
  let f : Ambient d → Source × SeamTime d := H.symm
  let A : Ambient d → Model 4 →L[ℝ] F4 := fun p =>
    ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
      F4 (TangentSpace wholeSeamTubeModel : Source × SeamTime d → Type _)
      z₀.1 p (f z₀.1) (f p) (wholeSeamInverseDerivative G side p)
  let B : Ambient d → Model 4 →L[ℝ] F4 := fun x =>
    ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
      F4 (TangentSpace wholeSeamTubeModel : Source × SeamTime d → Type _)
      z₀.2 x (f z₀.2) (f x) (wholeSeamInverseDerivative G side x)
  let T : Ambient d × Ambient d → F4 →L[ℝ] F4 := fun z =>
    ContinuousLinearMap.inCoordinates F4
      (TangentSpace wholeSeamTubeModel : Source × SeamTime d → Type _)
      F4 (TangentSpace wholeSeamTubeModel : Source × SeamTime d → Type _)
      (f z₀.1) (f z.1) (f z₀.2) (f z.2)
      (tubeSourceTimeTransport (seamTimeOpen d) (f z.1) (f z.2)).toContinuousLinearMap
  have hp : ContMDiffAt (𝓡 4) wholeSeamTubeModel ∞ f z₀.1 :=
    (wholeSeamTubeHomeomorph_symm_contMDiffOn G side).contMDiffAt
      (H.open_target.mem_nhds hp₀)
  have hx : ContMDiffAt (𝓡 4) wholeSeamTubeModel ∞ f z₀.2 :=
    (wholeSeamTubeHomeomorph_symm_contMDiffOn G side).contMDiffAt
      (H.open_target.mem_nhds hx₀)
  have hA : ContMDiffAt ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Model 4 →L[ℝ] F4) ∞
      (fun z : Ambient d × Ambient d => A z.1) z₀ :=
    (hp.mfderiv_const (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).comp z₀ contMDiffAt_fst
  have hB : ContMDiffAt ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Model 4 →L[ℝ] F4) ∞
      (fun z : Ambient d × Ambient d => B z.2) z₀ :=
    (hx.mfderiv_const (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).comp z₀ contMDiffAt_snd
  have hBi : (B z₀.2).IsInvertible := by
    dsimp only [B]
    rw [ContinuousLinearMap.inCoordinates_eq
      (FiberBundle.mem_baseSet_trivializationAt' z₀.2)
      (FiberBundle.mem_baseSet_trivializationAt' (f z₀.2))]
    exact ContinuousLinearMap.isInvertible_equiv.comp
      ((wholeSeamInverseDerivative_isInvertible G side z₀.2 hx₀).comp
        ContinuousLinearMap.isInvertible_equiv)
  have hBinv : ContMDiffAt ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, F4 →L[ℝ] Model 4) ∞
      (fun z : Ambient d × Ambient d => (B z.2).inverse) z₀ :=
    hBi.contDiffAt_map_inverse.contMDiffAt.comp z₀ hB
  have hT : ContMDiffAt ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, F4 →L[ℝ] F4) ∞ T z₀ :=
    (tubeSourceTimeTransport_inCoordinates_contMDiffAt (seamTimeOpen d)
      (f z₀.1, f z₀.2)).comp z₀
        ((hp.comp z₀ contMDiffAt_fst).prodMk (hx.comp z₀ contMDiffAt_snd))
  have hcomb := hBinv.clm_comp (hT.clm_comp hA)
  refine hcomb.congr_of_eventuallyEq ?_
  let ep := trivializationAt (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _) z₀.1
  let ex := trivializationAt (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _) z₀.2
  let esp := trivializationAt F4
    (TangentSpace wholeSeamTubeModel : Source × SeamTime d → Type _) (f z₀.1)
  let esx := trivializationAt F4
    (TangentSpace wholeSeamTubeModel : Source × SeamTime d → Type _) (f z₀.2)
  have hpn : ∀ᶠ z : Ambient d × Ambient d in 𝓝 z₀, z.1 ∈ ep.baseSet :=
    continuousAt_fst.preimage_mem_nhds
      (ep.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀.1))
  have hxn : ∀ᶠ z : Ambient d × Ambient d in 𝓝 z₀, z.2 ∈ ex.baseSet :=
    continuousAt_snd.preimage_mem_nhds
      (ex.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀.2))
  have hspn : ∀ᶠ z : Ambient d × Ambient d in 𝓝 z₀, f z.1 ∈ esp.baseSet :=
    (hp.continuousAt.comp continuousAt_fst).preimage_mem_nhds
      (esp.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f z₀.1)))
  have hsxn : ∀ᶠ z : Ambient d × Ambient d in 𝓝 z₀, f z.2 ∈ esx.baseSet :=
    (hx.continuousAt.comp continuousAt_snd).preimage_mem_nhds
      (esx.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f z₀.2)))
  filter_upwards [hpn, hxn, hspn, hsxn] with z hpz hxz hspz hsxz
  change ContinuousLinearMap.inCoordinates
    (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
    (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
    z₀.1 z.1 z₀.2 z.2 (wholeSeamTransport G side z.1 z.2) =
      (B z.2).inverse.comp ((T z).comp (A z.1))
  dsimp only [A, B, T, wholeSeamTransport]
  rw [ContinuousLinearMap.inCoordinates_eq hpz hxz,
    ContinuousLinearMap.inCoordinates_eq hxz hsxz,
    ContinuousLinearMap.inCoordinates_eq hspz hsxz,
    ContinuousLinearMap.inCoordinates_eq hpz hspz,
    ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The ACTUAL local Hom-section is smooth on the pair of whole seam targets. -/
theorem wholeSeamTransport_contMDiffOn (G : Geometry d) (side : Bool) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn ((𝓡 4).prod (𝓡 4))
      (((𝓡 4).prod (𝓡 4)).prod 𝓘(ℝ, Model 4 →L[ℝ] Model 4)) ∞
      (fun z : Ambient d × Ambient d =>
        TotalSpace.mk' (E := TangentTransportFiber (M := Ambient d))
          (Model 4 →L[ℝ] Model 4) z (wholeSeamTransport G side z.1 z.2))
      ((wholeSeamTubeHomeomorph G side).target ×ˢ
        (wholeSeamTubeHomeomorph G side).target) := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {t : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  refine (wholeSeamTransport_coefficients_contMDiffAt G side z hz.1 hz.2).congr_of_eventuallyEq ?_
  let ep := trivializationAt (Model 4)
    (TangentSpace (𝓡 4) : Ambient d → Type _) z.1
  let ex := trivializationAt (Model 4)
    (TangentSpace (𝓡 4) : Ambient d → Type _) z.2
  have hpn : ∀ᶠ y : Ambient d × Ambient d in 𝓝 z, y.1 ∈ ep.baseSet :=
    continuousAt_fst.preimage_mem_nhds
      (ep.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z.1))
  have hxn : ∀ᶠ y : Ambient d × Ambient d in 𝓝 z, y.2 ∈ ex.baseSet :=
    continuousAt_snd.preimage_mem_nhds
      (ex.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z.2))
  filter_upwards [hpn, hxn] with y hp hx
  apply ContinuousLinearMap.ext
  intro v
  change
    (ex.pullback (secondProjection (M := Ambient d))).continuousLinearMapAt ℝ y
      (wholeSeamTransport G side y.1 y.2
        ((ep.pullback (firstProjection (M := Ambient d))).symmL ℝ y v)) =
    ex.continuousLinearMapAt ℝ y.2
      (wholeSeamTransport G side y.1 y.2 (ep.symmL ℝ y.1 v))
  rw [pullback_inverse_apply ep (firstProjection (M := Ambient d)) y hp,
    pullback_forward_apply ex (secondProjection (M := Ambient d)) y hx]
  rfl

end KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport
end

end
