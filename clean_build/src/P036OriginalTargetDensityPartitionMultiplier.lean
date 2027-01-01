import P036OriginalTargetDensityCutoffs
import P053E29RawOriginalNativePhysicalCore

/-! Multiplication by the actual ambient full-orbifold partition scalars,
on the unchanged full-native compact core. This works for an arbitrary
native linear transport, so the same scalar multiplier can be applied to
both ordered and genuine alternating tensor families. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
universe u v
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local notation "A" => originalNativeAtlas S

/-- Full normal-axis smoothness comes from the actual ambient orbifold
partition; regular smoothness uses the original smooth regular chart. -/
theorem originalAmbientScalarLift_smooth
    (rho : Completion.Ambient d → ℝ) (hrho : AmbientOrbifoldSmooth S.bundle S.atlas rho)
    (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (fun x => rho (originalNativeProjection S i x)) ((A).domain i) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hcomp : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement S.completion => rho q.val) :=
    hrho.1.comp (contMDiff_subtype_val (I := 𝓡 4) (n := ∞))
  cases i with
  | inl p => exact hrho.2 p
  | inr q =>
    intro x hx
    have hc := hcomp.contMDiffAt
      (x := originalRegularPoint S q x)
    have hp := (originalRegularPoint_smoothOn S q).contMDiffAt
      ((originalRegularDomain_open S q).mem_nhds hx)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp x hp)).contDiffWithinAt

variable (F : OriginalNativeChart S → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport (originalNativeAtlas S) F)

/-- Actual scalar multiplication, with I01's required zero values outside
native domains retained explicitly. -/
def originalAmbientScalarFamily (rho : Completion.Ambient d → ℝ) (s : NativeCompactCore.Core (originalNativeAtlas S) F R) :
    ∀ i : OriginalNativeChart S, Model 4 → F i := by
  classical
  exact fun i x => if x ∈ (A).domain i then rho ((A).projection i x) • s.val i x else 0

@[simp] theorem originalAmbientScalarFamily_on
    (rho : Completion.Ambient d → ℝ) (s : NativeCompactCore.Core (originalNativeAtlas S) F R)
    (i : OriginalNativeChart S) (x : Model 4) (hx : x ∈ (A).domain i) :
    originalAmbientScalarFamily S F R rho s i x = rho ((A).projection i x) • s.val i x := by
  simp only [originalAmbientScalarFamily, if_pos hx]

def originalAmbientScalarCore (rho : Completion.Ambient d → ℝ)
    (hrho : AmbientOrbifoldSmooth S.bundle S.atlas rho) (hcompact : HasCompactSupport rho)
    (s : NativeCompactCore.Core (originalNativeAtlas S) F R) : NativeCompactCore.Core (originalNativeAtlas S) F R := by
  classical
  refine NativeCompactCore.ofFamily (originalAmbientScalarFamily S F R rho s)
    ?_ ?_ (tsupport rho) hcompact ?_ ?_
  · intro i
    apply ((originalAmbientScalarLift_smooth S rho hrho i).smul
      (NativeCompactCore.core_smooth s i)).congr
    intro x hx
    exact originalAmbientScalarFamily_on S F R rho s i x hx
  · constructor
    · intro i k x hx
      rw [originalAmbientScalarFamily_on S F R rho s i _ ((A).deck_mem i k x hx),
        originalAmbientScalarFamily_on S F R rho s i x hx,
        map_smul, (A).deck_projection i k x hx,
        (NativeCompactCore.core_compatible s).1 i k x hx]
    · intro a x hx
      rw [originalAmbientScalarFamily_on S F R rho s _ _ ((A).arrow_mem a x hx),
        originalAmbientScalarFamily_on S F R rho s _ _ ((A).arrowDomain_subset a hx),
        map_smul, (A).arrow_projection a x hx,
        (NativeCompactCore.core_compatible s).2 a x hx]
  · intro i x hx hp
    rw [originalAmbientScalarFamily_on S F R rho s i x hx]
    have hz : rho ((A).projection i x) = 0 := by
      by_contra hn
      exact hp (subset_closure hn)
    rw [hz, zero_smul]
  · intro i x hx
    simp only [originalAmbientScalarFamily, if_neg hx]

@[simp] theorem originalAmbientScalarCore_on
    (rho : Completion.Ambient d → ℝ)
    (hrho : AmbientOrbifoldSmooth S.bundle S.atlas rho) (hcompact : HasCompactSupport rho)
    (s : NativeCompactCore.Core (originalNativeAtlas S) F R) (i : OriginalNativeChart S) (x : Model 4) (hx : x ∈ (A).domain i) :
    (originalAmbientScalarCore S F R rho hrho hcompact s).val i x =
      rho ((A).projection i x) • s.val i x :=
  originalAmbientScalarFamily_on S F R rho s i x hx

#print axioms originalAmbientScalarLift_smooth
#print axioms originalAmbientScalarCore
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
